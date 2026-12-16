/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.Krylov.Internal.Ch04d.Prod
public import ReactionDiffusionLib.ParabolicOblique.Internal.Assembly.Estimate.TransportFreezing
public import ReactionDiffusionLib.ParabolicOblique.Internal.Assembly.Estimate.PieceAssembly
public import ReactionDiffusionLib.ParabolicOblique.Internal.Assembly.InteriorEstimate
public import ReactionDiffusionLib.ParabolicOblique.Internal.Flatten.FiniteT

/-!
# Piece estimates with a margin

The interior pieces of the localisation, piece estimates with a margin around the support of
the cut-off (constants depending on the box radius, bounded mixed derivatives), and the
smallness of cut-offs supported in small boxes.

Sections, in dependency order (each keeps its own docstring, `open`s and
`variable`s):

* The interior pieces of the localisation
* Piece estimates with a margin around the support of the cut-off
* Piece estimates with a margin, constants depending on the box radius
* Piece estimates for cut-offs with a bounded mixed derivative
* Smallness of a cut-off supported in a small box

## References

* N. V. Krylov, *Lectures on Elliptic and Parabolic Equations in Sobolev Spaces*, Graduate
  Studies in Mathematics 96, AMS, 2008.
-/

/-!
## The interior pieces of the localisation

A box `S` of radius `r` around `(t₀, y₀)` is *interior* (`IsInteriorBox Ω r S`) if it lies
over a compact subset `K` of `Ω`. For such boxes the piece estimate of `PieceBoundOn` holds
(`pieceBoundOn_interior`) under the coefficient hypotheses of the target theorem: for a
`C²` cut-off `φ` with `|φ| ≤ c₀ 1_S` and `|∂_tφ|, |Dφ|, |D²φ| ≤ Λ 1_S`,
`‖φ u‖_{W,λ} ≤ N_b c₀ ‖1_S Lu‖ + C_b (‖1_S u‖ + ‖1_S |Du|‖ + √λ ‖1_S u‖)`
for `λ ≥ max(1, C_b)`, with `N_b` independent of `ε, r, Λ, T, λ` (the boundary condition is
not used). Proof: the interior estimate for the constant coefficient `A` frozen on the box
(`interior_estimate_wNormH`), freezing of `a` on the box (`exists_frozen_coeff`,
`eLpNorm_frozenOp_le_wNormH`, with the coefficient `a` replaced by `A` off the box, which does
not change `L(φu)`), the commutator `L(φu) − φ Lu` (`norm_opL_cut_sub_le`), and absorption of
`‖φ u‖_{W,λ}` for `λ` large.

### References

* N. V. Krylov, *Lectures on Elliptic and Parabolic Equations in Sobolev Spaces*, GSM 96,
  §§8.3–8.5 (localisation, freezing and absorption; elliptic case).
-/

@[expose] public section

namespace ReactionDiffusionLib.ParabolicOblique.Assembly

open MeasureTheory ReactionDiffusionLib.Krylov
open scoped ENNReal NNReal

variable {d : ℕ}

/-- A box of radius `r` over a compact subset of `Ω`. -/
def IsInteriorBox (Ω : Set (EuclideanSpace ℝ (Fin d))) (r : ℝ) (S : Set (ℝ × (Fin d → ℝ))) :
    Prop :=
  IsBoxOver Ω r S ∧ ∃ K : Set (EuclideanSpace ℝ (Fin d)), IsCompact K ∧ K ⊆ Ω ∧
    ∀ z ∈ S, WithLp.toLp 2 z.2 ∈ K

theorem IsInteriorBox.mono {Ω : Set (EuclideanSpace ℝ (Fin d))} {r r' : ℝ}
    {S : Set (ℝ × (Fin d → ℝ))} (h : IsInteriorBox Ω r' S) (hr : r' ≤ r) :
    IsInteriorBox Ω r S :=
  ⟨h.1.mono hr, h.2⟩

theorem eq_zero_of_abs_le_indicator {S : Set (ℝ × (Fin d → ℝ))} {M : ℝ}
    {f : ℝ × (Fin d → ℝ) → ℝ} {z : ℝ × (Fin d → ℝ)} (h : |f z| ≤ M * S.indicator 1 z)
    (hz : z ∉ S) : f z = 0 := by
  rw [Set.indicator_of_notMem hz, mul_zero] at h
  exact abs_nonpos_iff.1 h

/-- Points of a box of radius `r` around `(t₀, y₀)` have norm at most `|t₀| + ‖y₀‖ + r`. -/
theorem norm_le_of_mem_box {t₀ r : ℝ} {y₀ : Fin d → ℝ} {z : ℝ × (Fin d → ℝ)}
    (h1 : |z.1 - t₀| ≤ r) (h2 : dist z.2 y₀ ≤ r) : ‖z‖ ≤ |t₀| + ‖y₀‖ + r := by
  have hr : 0 ≤ r := (abs_nonneg _).trans h1
  rw [Prod.norm_def, max_le_iff]
  constructor
  · rw [Real.norm_eq_abs]
    calc |z.1| = |t₀ + (z.1 - t₀)| := by ring_nf
      _ ≤ |t₀| + |z.1 - t₀| := abs_add_le _ _
      _ ≤ _ := by linarith [norm_nonneg y₀]
  · calc ‖z.2‖ ≤ ‖y₀‖ + ‖z.2 - y₀‖ := norm_le_norm_add_norm_sub' _ _
      _ ≤ _ := by rw [← dist_eq_norm]; linarith [abs_nonneg t₀]

/-- A cut-off on a box is localised (`IsLoc`), together with its derivatives. -/
theorem isLoc_of_isCutOn {S : Set (ℝ × (Fin d → ℝ))} {c₀ Λ r t₀ : ℝ} {y₀ : Fin d → ℝ}
    {φ : ℝ × (Fin d → ℝ) → ℝ} (hφ : IsCutOn S c₀ Λ φ)
    (hS : ∀ z ∈ S, |z.1 - t₀| ≤ r ∧ dist z.2 y₀ ≤ r) :
    Ch04d.IsLoc (|t₀| + ‖y₀‖ + r) φ ∧ Ch04d.IsLoc (|t₀| + ‖y₀‖ + r) (dT φ) ∧
      (∀ i, Ch04d.IsLoc (|t₀| + ‖y₀‖ + r) (dX φ i)) ∧
      ∀ i j, Ch04d.IsLoc (|t₀| + ‖y₀‖ + r) (dXX φ i j) := by
  obtain ⟨hC, h⟩ := hφ
  have hout : ∀ z : ℝ × (Fin d → ℝ), |t₀| + ‖y₀‖ + r < ‖z‖ → z ∉ S := fun z hz hzS =>
    absurd (norm_le_of_mem_box (hS z hzS).1 (hS z hzS).2) (not_le.2 hz)
  have b0 := hC.2.1
  have bt := hC.2.2.1
  have bx := hC.2.2.2.1
  have bxx := hC.2.2.2.2
  refine ⟨⟨hC.1.continuous, b0, fun z hz => eq_zero_of_abs_le_indicator (h z).1 (hout z hz)⟩,
    ⟨hC.continuous_dT, bt, fun z hz => eq_zero_of_abs_le_indicator (h z).2.1 (hout z hz)⟩,
    fun i => ⟨(hC.differentiable_dX i).continuous, bx i,
      fun z hz => eq_zero_of_abs_le_indicator ((h z).2.2.1 i) (hout z hz)⟩,
    fun i j => ⟨hC.continuous_dXX i j, bxx i j,
      fun z hz => eq_zero_of_abs_le_indicator ((h z).2.2.2 i j) (hout z hz)⟩⟩

/-- `‖c |F|‖_p = c ‖F‖_p` for `c ≥ 0`. -/
theorem eLpNorm_const_mul_norm {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E]
    {μ : Measure α} {p : ℝ≥0∞} {c : ℝ} (hc : 0 ≤ c) (F : α → E) :
    eLpNorm (fun z => c * ‖F z‖) p μ ≤ ENNReal.ofReal c * eLpNorm F p μ := by
  have e : (fun z => c * ‖F z‖) = c • fun z => ‖F z‖ := rfl
  rw [e, eLpNorm_const_smul, Real.eNorm_eq_ofReal hc]
  by_cases hF : AEStronglyMeasurable F μ
  · rw [eLpNorm_norm F hF]
  · rw [eLpNorm_of_not_aestronglyMeasurable hF]
    rcases hc.eq_or_lt with h0 | h0
    · simp [← h0]
    · simp [ENNReal.mul_top (ENNReal.ofReal_pos.2 h0).ne']

/-- **The operator applied to a cut-off function**, in `L_p(Q)`:
`‖L(φu)‖ ≤ c₀ ‖1_S Lu‖ + Λ C₁ (‖1_S u‖ + ‖1_S |Du|‖ + √λ ‖1_S u‖)`,
`C₁ = 1 + 3 d² κ⁻¹ + d K`, when `|a^{ij}| ≤ κ⁻¹` and `|b^i| ≤ K` a.e. on `Q`. -/
theorem eLpNorm_opL_cut_le {p : ℝ≥0∞} (hp1 : 1 ≤ p) {Q : Set (ℝ × (Fin d → ℝ))}
    {a : ℝ × (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ} {b : Fin d → ℝ × (Fin d → ℝ) → ℝ}
    {c : ℝ × (Fin d → ℝ) → ℝ} {κ K Λ c₀ : ℝ} (hκ : 0 < κ) (hK : 0 ≤ K) (hΛ : 0 ≤ Λ)
    (hc₀ : 0 ≤ c₀) {S : Set (ℝ × (Fin d → ℝ))} {φ : ℝ × (Fin d → ℝ) → ℝ}
    (hφ : IsCutOn S c₀ Λ φ)
    (haQ : ∀ᵐ z ∂(volume.restrict Q), ∀ i j, |a z i j| ≤ κ⁻¹)
    (hbQ : ∀ᵐ z ∂(volume.restrict Q), ∀ i, |b i z| ≤ K) (lam : ℝ)
    {u ut : ℝ × (Fin d → ℝ) → ℂ} {ux : Fin d → ℝ × (Fin d → ℝ) → ℂ}
    {uxx : Fin d → Fin d → ℝ × (Fin d → ℝ) → ℂ}
    (hLv : AEStronglyMeasurable (fun z => (ut z * φ z + u z * dT φ z) +
      ∑ i, ∑ j, (a z i j : ℂ) * (uxx i j z * φ z + ux i z * dX φ j z +
        (ux j z * dX φ i z + u z * dXX φ i j z)) +
      ∑ i, (b i z : ℂ) * (ux i z * φ z + u z * dX φ i z) + (c z : ℂ) * (u z * φ z) -
      (lam : ℂ) * (u z * φ z)) (volume.restrict Q)) :
    eLpNorm (fun z => (ut z * φ z + u z * dT φ z) +
      ∑ i, ∑ j, (a z i j : ℂ) * (uxx i j z * φ z + ux i z * dX φ j z +
        (ux j z * dX φ i z + u z * dXX φ i j z)) +
      ∑ i, (b i z : ℂ) * (ux i z * φ z + u z * dX φ i z) + (c z : ℂ) * (u z * φ z) -
      (lam : ℂ) * (u z * φ z)) p (volume.restrict Q) ≤
      ENNReal.ofReal c₀ * opLoc p Q lam a b c (S.indicator 1) u ut ux uxx +
        ENNReal.ofReal (Λ * (1 + 3 * (d : ℝ) ^ 2 * κ⁻¹ + d * K)) *
          lowLoc p Q lam (S.indicator 1) u ux := by
  set C₁ : ℝ := 1 + 3 * (d : ℝ) ^ 2 * κ⁻¹ + d * K
  have hκi : 0 ≤ κ⁻¹ := inv_nonneg.2 hκ.le
  have hk : 0 ≤ Λ * C₁ := mul_nonneg hΛ (by positivity)
  set χ : ℝ × (Fin d → ℝ) → ℝ := S.indicator 1
  set Lu : ℝ × (Fin d → ℝ) → ℂ := fun z => ut z + ∑ i, ∑ j, (a z i j : ℂ) * uxx i j z +
    ∑ i, (b i z : ℂ) * ux i z + (c z : ℂ) * u z - (lam : ℂ) * u z
  have hχ0 : ∀ z, 0 ≤ χ z := fun z => Set.indicator_nonneg (fun _ _ => zero_le_one) z
  have hpt : ∀ᵐ z ∂(volume.restrict Q), ‖(ut z * φ z + u z * dT φ z) +
      ∑ i, ∑ j, (a z i j : ℂ) * (uxx i j z * φ z + ux i z * dX φ j z +
        (ux j z * dX φ i z + u z * dXX φ i j z)) +
      ∑ i, (b i z : ℂ) * (ux i z * φ z + u z * dX φ i z) + (c z : ℂ) * (u z * φ z) -
      (lam : ℂ) * (u z * φ z)‖ ≤
      c₀ * ‖χ z • Lu z‖ + (Λ * C₁) * ‖χ z • u z‖ + (Λ * C₁) * ‖χ z • gradNorm ux z‖ := by
    filter_upwards [haQ, hbQ] with z ha hb
    obtain ⟨h0, ht, hx, hxx⟩ := hφ.2 z
    have hD := norm_opL_cut_sub_le (a z) (fun i => b i z) (c z) lam (φ z) (dT φ z)
      (fun i => dX φ i z) (fun i k => dXX φ i k z) (u z) (ut z) (fun i => ux i z)
      (fun i k => uxx i k z) (G := gradNorm ux z) hκ hK ha hb ht hx hxx
      (fun i => norm_le_gradNorm ux z i)
    have hG0 : 0 ≤ gradNorm ux z := Real.sqrt_nonneg _
    have e1 : ‖φ z • Lu z‖ ≤ c₀ * ‖χ z • Lu z‖ := by
      rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (hχ0 z),
        ← mul_assoc]
      exact mul_le_mul_of_nonneg_right h0 (norm_nonneg _)
    have e2 : ‖χ z • u z‖ = χ z * ‖u z‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hχ0 z)]
    have e3 : ‖χ z • gradNorm ux z‖ = χ z * gradNorm ux z := by
      rw [norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (hχ0 z),
        abs_of_nonneg hG0]
    have hC' : 1 + (d : ℝ) ^ 2 * κ⁻¹ + d * K ≤ C₁ := by
      have : 0 ≤ (d : ℝ) ^ 2 * κ⁻¹ := by positivity
      linarith
    have hC'' : 2 * (d : ℝ) ^ 2 * κ⁻¹ ≤ C₁ := by
      have : 0 ≤ (d : ℝ) ^ 2 * κ⁻¹ := by positivity
      have : 0 ≤ (d : ℝ) * K := by positivity
      linarith
    have hD' : Λ * χ z * ((1 + (d : ℝ) ^ 2 * κ⁻¹ + d * K) * ‖u z‖ +
        2 * (d : ℝ) ^ 2 * κ⁻¹ * gradNorm ux z) ≤
        (Λ * C₁) * (χ z * ‖u z‖) + (Λ * C₁) * (χ z * gradNorm ux z) := by
      calc _ ≤ Λ * χ z * (C₁ * ‖u z‖ + C₁ * gradNorm ux z) := by
            gcongr
            · exact mul_nonneg hΛ (hχ0 z)
          _ = _ := by ring
    rw [e2, e3]
    refine (norm_le_norm_add_norm_sub' _ (φ z • Lu z)).trans ?_
    calc _ ≤ c₀ * ‖χ z • Lu z‖ + ((Λ * C₁) * (χ z * ‖u z‖) +
          (Λ * C₁) * (χ z * gradNorm ux z)) := add_le_add e1 (hD.trans hD')
      _ = _ := by ring
  refine (eLpNorm_mono_ae_real hLv hpt).trans ?_
  refine (eLpNorm_add_le hp1).trans ?_
  refine (add_le_add_left (eLpNorm_add_le hp1) _).trans ?_
  refine (add_le_add (add_le_add (eLpNorm_const_mul_norm hc₀ fun z => χ z • Lu z)
    (eLpNorm_const_mul_norm hk fun z => χ z • u z))
    (eLpNorm_const_mul_norm hk fun z => χ z • gradNorm ux z)).trans ?_
  unfold opLoc lowLoc
  rw [add_assoc, ← mul_add]
  gcongr ENNReal.ofReal c₀ * _ + ENNReal.ofReal (Λ * C₁) * ?_
  exact le_self_add

/-- The smallness of the freezing error for `λ ≥ max(1, (4 N₀ (d + 1) K)²)`. -/
theorem freeze_const_le {N₀ n K lam ε : ℝ} (hN : 0 ≤ N₀) (hK : 0 ≤ K)
    (hNε : N₀ * (n ^ 2 * ε) ≤ 1 / 4) (hlam : 1 ≤ lam) (hl : (4 * N₀ * (n + 1) * K) ^ 2 ≤ lam) :
    N₀ * (n ^ 2 * ε + n * K * (Real.sqrt lam)⁻¹ + K * lam⁻¹) ≤ 1 / 2 := by
  set s := Real.sqrt lam with hs
  have hs1 : 1 ≤ s := Real.one_le_sqrt.2 hlam
  have hs0 : 0 < s := one_pos.trans_le hs1
  have hss : lam = s ^ 2 := (Real.sq_sqrt (zero_le_one.trans hlam)).symm
  have h4 : 4 * N₀ * (n + 1) * K ≤ s :=
    (le_abs_self _).trans (Real.abs_le_sqrt hl)
  have hinv : lam⁻¹ ≤ s⁻¹ := by
    rw [hss]; exact inv_anti₀ hs0 (by nlinarith)
  have hkey : N₀ * K * (n + 1) * s⁻¹ ≤ 1 / 4 := by
    rw [← div_eq_mul_inv, div_le_iff₀ hs0]; linarith
  have hNK : 0 ≤ N₀ * K := mul_nonneg hN hK
  calc N₀ * (n ^ 2 * ε + n * K * s⁻¹ + K * lam⁻¹)
      = N₀ * (n ^ 2 * ε) + N₀ * K * (n * s⁻¹ + lam⁻¹) := by ring
    _ ≤ 1 / 4 + N₀ * K * (n * s⁻¹ + s⁻¹) := by gcongr
    _ = 1 / 4 + N₀ * K * (n + 1) * s⁻¹ := by ring
    _ ≤ 1 / 2 := by linarith

/-- **The piece estimate for interior boxes.** Under the coefficient hypotheses of the target
theorem (`Ω` open), the piece estimate `PieceBoundOn` holds for the boxes over compact subsets
of `Ω`. See the section docstring. -/
theorem pieceBoundOn_interior {p : ℝ≥0∞} (hp : 1 < p) (hp' : p < ∞)
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : IsOpen Ω) {κ K : ℝ} (hκ : 0 < κ ∧ κ < 1)
    (hK : 0 ≤ K) {a : ℝ × (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ}
    {b : Fin d → ℝ × (Fin d → ℝ) → ℝ} {c : ℝ × (Fin d → ℝ) → ℝ}
    (β : Fin d → ℝ × (Fin d → ℝ) → ℝ) (γ : ℝ × (Fin d → ℝ) → ℝ)
    (ha_symm : ∀ z ∈ parabolicCyl Ω ⊥, ∀ i j, a z i j = a z j i)
    (ha_ell : ∀ z ∈ parabolicCyl Ω ⊥, ∀ ξ : Fin d → ℝ,
      κ * ∑ i, ξ i ^ 2 ≤ ∑ i, ∑ j, a z i j * ξ i * ξ j ∧
        ∑ i, ∑ j, a z i j * ξ i * ξ j ≤ κ⁻¹ * ∑ i, ξ i ^ 2)
    (ha_uc : ∀ i j, UniformContinuousOn (fun z => a z i j) (parabolicCyl Ω ⊥))
    (hb_meas : ∀ i, AEMeasurable (b i) (volume.restrict (parabolicCyl Ω ⊥)))
    (hb_bdd : ∀ i, ∀ z ∈ parabolicCyl Ω ⊥, |b i z| ≤ K)
    (hc_meas : AEMeasurable c (volume.restrict (parabolicCyl Ω ⊥)))
    (hc_bdd : ∀ z ∈ parabolicCyl Ω ⊥, |c z| ≤ K) :
    PieceBoundOn p Ω a b c β γ fun r S => IsInteriorBox Ω r S := by
  classical
  obtain ⟨N₀, hN₀⟩ := interior_estimate_wNormH d hκ hp hp'
  set εi : ℝ := 1 / (4 * ((N₀ : ℝ) + 1) * ((d : ℝ) ^ 2 + 1)) with hεidef
  have hN0 : (0 : ℝ) ≤ N₀ := N₀.coe_nonneg
  have hεi : 0 < εi := by positivity
  have hNε : (N₀ : ℝ) * ((d : ℝ) ^ 2 * εi) ≤ 1 / 4 := by
    have hpos : 0 < 4 * ((N₀ : ℝ) + 1) * ((d : ℝ) ^ 2 + 1) := by positivity
    rw [hεidef, ← mul_assoc, mul_one_div, div_le_div_iff₀ hpos (by norm_num)]
    nlinarith [sq_nonneg (d : ℝ)]
  obtain ⟨r, hr, hfr⟩ := exists_frozen_coeff hκ ha_symm ha_ell ha_uc hεi
  set C₁ : ℝ := 1 + 3 * (d : ℝ) ^ 2 * κ⁻¹ + d * K with hC₁
  refine ⟨2 * N₀, fun ε _ => ⟨r, hr, fun Λ hΛ c₀ hc₀ =>
    ⟨Real.toNNReal (max ((4 * N₀ * ((d : ℝ) + 1) * K) ^ 2) (2 * N₀ * (Λ * C₁))),
      fun S hS φ hφ T lam hlam hCl u ut ux uxx hu g gt gx hg hB => ?_⟩⟩⟩
  obtain ⟨⟨t₀, y₀, hSm, hSb⟩, Kc, hKc, hKΩ, hSK⟩ := hS
  have hSb' : ∀ z ∈ S, |z.1 - t₀| ≤ r ∧ dist z.2 y₀ ≤ r := fun z hz =>
    ⟨(hSb z hz).1, (hSb z hz).2.1⟩
  obtain ⟨A, hA, hosc⟩ := hfr S t₀ y₀ hSb'
  obtain ⟨l0, l1, l2, l3⟩ := isLoc_of_isCutOn hφ hSb'
  have hlam0 : 0 < lam := one_pos.trans_le hlam
  rw [Real.coe_toNNReal', max_le_iff, max_le_iff] at hCl
  set Q := parabolicCyl Ω T with hQdef
  have hQm : MeasurableSet Q := Flatten.measurableSet_parabolicCyl hΩ.measurableSet T
  have hQb : Q ⊆ parabolicCyl Ω ⊥ := fun z hz => ⟨WithBot.bot_lt_coe _, hz.2⟩
  set U : Set (Fin d → ℝ) := {x | WithLp.toLp 2 x ∈ Ω}
  have hU : IsOpen U := hΩ.preimage (PiLp.continuous_toLp 2 _)
  set Kx : Set (Fin d → ℝ) := (fun y : EuclideanSpace ℝ (Fin d) => WithLp.ofLp y) '' Kc
  have hKx : IsCompact Kx := hKc.image (PiLp.continuous_ofLp 2 _)
  have hKxU : Kx ⊆ U := by
    rintro _ ⟨y, hy, rfl⟩
    exact hKΩ hy
  have hφK : ∀ z : ℝ × (Fin d → ℝ), z.2 ∉ Kx → φ z = 0 := fun z hz =>
    eq_zero_of_abs_le_indicator (hφ.2 z).1 fun hzS => hz ⟨_, hSK z hzS, rfl⟩
  have hu' := Ch04d.isW12pSobolev_mul_loc hp.le le_rfl hp'.ne hu hφ.1 l0 l1 l2 l3
  have hint := hN₀ A hA lam hlam0 T U Kx hU hKx hKxU u ut ux uxx hu φ _ hφ.1 l0 l1 l2 l3 hφK
  -- freezing, with the coefficient `A` off the box
  set ã : ℝ × (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ := fun z => if z ∈ S then a z else A
  have hoscQ : ∀ᵐ z ∂(volume.restrict Q), ∀ i j, |A i j - ã z i j| ≤ εi :=
    (ae_restrict_mem hQm).mono fun z hz i j => by
      by_cases hzS : z ∈ S
      · simp only [ã, hzS, ↓reduceIte]; exact hosc z ⟨hzS, hQb hz⟩ i j
      · simp only [ã, hzS, ↓reduceIte, sub_self, abs_zero]; exact hεi.le
  have hbQ : ∀ᵐ z ∂(volume.restrict Q), ∀ i, |b i z| ≤ K :=
    (ae_restrict_mem hQm).mono fun z hz i => hb_bdd i z (hQb hz)
  have hcQ : ∀ᵐ z ∂(volume.restrict Q), |c z| ≤ K :=
    (ae_restrict_mem hQm).mono fun z hz => hc_bdd z (hQb hz)
  have haQ : ∀ᵐ z ∂(volume.restrict Q), ∀ i j, |a z i j| ≤ κ⁻¹ :=
    (ae_restrict_mem hQm).mono fun z hz i j =>
      abs_entry_le_of_ell hκ.1 (ha_symm z (hQb hz)) (ha_ell z (hQb hz)) i j
  have hsame : (fun z => (ut z * φ z + u z * dT φ z) +
      ∑ i, ∑ j, (ã z i j : ℂ) * (uxx i j z * φ z + ux i z * dX φ j z +
        (ux j z * dX φ i z + u z * dXX φ i j z)) +
      ∑ i, (b i z : ℂ) * (ux i z * φ z + u z * dX φ i z) + (c z : ℂ) * (u z * φ z) -
      (lam : ℂ) * (u z * φ z)) = (fun z => (ut z * φ z + u z * dT φ z) +
      ∑ i, ∑ j, (a z i j : ℂ) * (uxx i j z * φ z + ux i z * dX φ j z +
        (ux j z * dX φ i z + u z * dXX φ i j z)) +
      ∑ i, (b i z : ℂ) * (ux i z * φ z + u z * dX φ i z) + (c z : ℂ) * (u z * φ z) -
      (lam : ℂ) * (u z * φ z)) := by
    funext z
    by_cases hzS : z ∈ S
    · simp only [ã, hzS, ↓reduceIte]
    · have h0 : φ z = 0 := eq_zero_of_abs_le_indicator (hφ.2 z).1 hzS
      have hx : ∀ i, dX φ i z = 0 := fun i =>
        eq_zero_of_abs_le_indicator ((hφ.2 z).2.2.1 i) hzS
      have hxx : ∀ i k, dXX φ i k z = 0 := fun i k =>
        eq_zero_of_abs_le_indicator ((hφ.2 z).2.2.2 i k) hzS
      simp [h0, hx, hxx]
  have hLv := aestronglyMeasurable_opL_of_frozen hΩ ha_uc hb_meas hc_meas hQb lam hu'
  have hfz := eLpNorm_frozenOp_le_wNormH hp.le A ã b c hεi.le hK hoscQ hbQ hcQ hlam0 hu'
    (by rw [hsame]; exact hLv)
  rw [hsame] at hfz
  have hcomm := eLpNorm_opL_cut_le hp.le hκ.1 hK hΛ hc₀ hφ haQ hbQ lam hLv
  -- absorption
  set X := wCut p Q lam φ u ut ux uxx with hXdef
  have hX : X ≠ ∞ := wNormH_ne_top hp.le lam hu'
  set δr : ℝ := (d : ℝ) ^ 2 * εi + d * K * (Real.sqrt lam)⁻¹ + K * lam⁻¹
  have hδ : (N₀ : ℝ≥0∞) * ENNReal.ofReal δr ≤ 2⁻¹ := by
    rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul hN0]
    calc ENNReal.ofReal ((N₀ : ℝ) * δr) ≤ ENNReal.ofReal (1 / 2) :=
          ENNReal.ofReal_le_ofReal (freeze_const_le hN0 hK hNε hlam hCl.1.1)
      _ = 2⁻¹ := by rw [one_div, ENNReal.ofReal_inv_of_pos two_pos]; simp
  set Lv := eLpNorm (fun z => (ut z * φ z + u z * dT φ z) +
      ∑ i, ∑ j, (a z i j : ℂ) * (uxx i j z * φ z + ux i z * dX φ j z +
        (ux j z * dX φ i z + u z * dXX φ i j z)) +
      ∑ i, (b i z : ℂ) * (ux i z * φ z + u z * dX φ i z) + (c z : ℂ) * (u z * φ z) -
      (lam : ℂ) * (u z * φ z)) p (volume.restrict Q)
  have hXle : X ≤ 2 * ((N₀ : ℝ≥0∞) * Lv) := by
    refine absorb_le hX hδ ?_
    have hint' : X ≤ (N₀ : ℝ≥0∞) * eLpNorm (fun z => (ut z * φ z + u z * dT φ z) +
        ∑ i, ∑ j, (A i j : ℂ) * (uxx i j z * φ z + ux i z * dX φ j z +
          (ux j z * dX φ i z + u z * dXX φ i j z)) - (lam : ℂ) * (u z * φ z)) p
          (volume.restrict Q) := hint
    calc X ≤ (N₀ : ℝ≥0∞) * (Lv + ENNReal.ofReal δr * X) :=
          hint'.trans (mul_le_mul_of_nonneg_left hfz zero_le)
      _ = (N₀ : ℝ≥0∞) * Lv + (N₀ : ℝ≥0∞) * ENNReal.ofReal δr * X := by ring
  -- the final form
  set Cb := Real.toNNReal (max ((4 * N₀ * ((d : ℝ) + 1) * K) ^ 2) (2 * N₀ * (Λ * C₁)))
  have hC₁0 : 0 ≤ C₁ := add_nonneg (add_nonneg zero_le_one
    (mul_nonneg (by positivity) (inv_nonneg.2 hκ.1.le))) (mul_nonneg (Nat.cast_nonneg _) hK)
  have hk : 0 ≤ Λ * C₁ := mul_nonneg hΛ hC₁0
  have hCb : 2 * (N₀ : ℝ≥0∞) * ENNReal.ofReal (Λ * C₁) ≤ (Cb : ℝ≥0∞) := by
    rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_coe_nnreal,
      ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by positivity)]
    exact ENNReal.ofReal_le_ofReal ((le_max_right _ _).trans (Real.le_coe_toNNReal _))
  set oL := opLoc p Q lam a b c (S.indicator 1) u ut ux uxx
  set lL := lowLoc p Q lam (S.indicator 1) u ux
  have e2 : ((2 * N₀ : ℝ≥0) : ℝ≥0∞) = 2 * (N₀ : ℝ≥0∞) := by push_cast; rfl
  calc X ≤ 2 * ((N₀ : ℝ≥0∞) * (ENNReal.ofReal c₀ * oL + ENNReal.ofReal (Λ * C₁) * lL)) :=
        hXle.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hcomm zero_le) zero_le)
    _ = ((2 * N₀ : ℝ≥0) : ℝ≥0∞) * ENNReal.ofReal c₀ * oL +
        2 * (N₀ : ℝ≥0∞) * ENNReal.ofReal (Λ * C₁) * lL := by rw [e2]; ring
    _ ≤ ((2 * N₀ : ℝ≥0) : ℝ≥0∞) * ENNReal.ofReal c₀ *
          (oL + gLoc p Q lam (S.indicator 1) g gt gx) + (Cb : ℝ≥0∞) * lL :=
        add_le_add (mul_le_mul_of_nonneg_left le_self_add zero_le)
          (mul_le_mul_of_nonneg_right hCb zero_le)
    _ ≤ _ := by gcongr; exact le_self_add

end ReactionDiffusionLib.ParabolicOblique.Assembly
end

/-!
## Piece estimates with a margin around the support of the cut-off

A variant of `PieceBoundOn` in which the cut-off `φ` and the set `S` on which the right-hand
side is localised are separated: `φ` satisfies `IsCutOn S₀ c₀ Λ φ` for an inner set `S₀`, and
the local quantities on the right are taken with the weight `1_S` of an outer set `S ⊇ S₀`.
For the boundary pieces (`IsMarginBoxOver W r S₀ S`) the inner set lies in the closed box of
radius `ρ` around `(t₀, y₀)` and `S` is the closed box of radius `2ρ` around the same point
(sup-distance in space), lying over `W`, for some `0 < ρ ≤ r`. The band between the two boxes
leaves room for a second cut-off equal to `1` on the support of `φ`.

`PieceBoundOnM p Ω a b c β γ Adm` has the quantifier order of `PieceBoundOn`:
`∃ N_b, ∀ ε > 0, ∃ r > 0, ∀ Λ ≥ 0, ∀ c₀ ≥ 0, ∃ C_b`, and then for all admissible `(S₀, S)`,
all `φ` with `IsCutOn S₀ c₀ Λ φ`, all `T`, all `λ ≥ max(1, C_b)` and all `u`, `g` as in the
target problem:
`‖φ u‖_{W,λ} ≤ N_b c₀ (opLoc 1_S u + gLoc 1_S g) + N_b c₀ (ε + C_b λ^{-1/2}) wLoc 1_S u
  + C_b lowLoc 1_S u`.

Enlarging a measurable localising set only enlarges the right-hand side
(`pieceRHS_mono_set`), so a
piece estimate of the committed form gives one of the margin form (`PieceBoundOn.toM`); in
particular the interior pieces (`pieceBoundOnM_interior`). Pieces with empty inner set are
trivial (`PieceBoundOnM.emptyInner`).

### References

* N. V. Krylov, *Lectures on Elliptic and Parabolic Equations in Sobolev Spaces*, GSM 96,
  §§8.3–8.5 (localisation, flattening, freezing and absorption; elliptic case).
-/

@[expose] public section

namespace ReactionDiffusionLib.ParabolicOblique.Assembly

open MeasureTheory ReactionDiffusionLib.Krylov
open scoped ENNReal NNReal

variable {d : ℕ}

/-- The closed box `{|t − t₀| ≤ ρ, |x − y₀|_∞ ≤ ρ}`. -/
def closedBox (t₀ : ℝ) (y₀ : Fin d → ℝ) (ρ : ℝ) : Set (ℝ × (Fin d → ℝ)) :=
  {z | |z.1 - t₀| ≤ ρ ∧ dist z.2 y₀ ≤ ρ}

theorem isClosed_closedBox (t₀ : ℝ) (y₀ : Fin d → ℝ) (ρ : ℝ) :
    IsClosed (closedBox t₀ y₀ ρ) := by
  rw [closedBox, Set.ofPred_and]
  exact (isClosed_le (continuous_fst.sub continuous_const).abs continuous_const).inter
    (isClosed_le (continuous_snd.dist continuous_const) continuous_const)

/-- **Margin boxes over `W`**: for some `0 < ρ ≤ r`, the inner set `S₀` lies in the closed box
of radius `ρ` around `(t₀, y₀)`, and `S` is the closed box of radius `2ρ` around `(t₀, y₀)`,
lying over `W`. -/
def IsMarginBoxOver (W : Set (EuclideanSpace ℝ (Fin d))) (r : ℝ)
    (S₀ S : Set (ℝ × (Fin d → ℝ))) : Prop :=
  ∃ (t₀ : ℝ) (y₀ : Fin d → ℝ) (ρ : ℝ), 0 < ρ ∧ ρ ≤ r ∧ S₀ ⊆ closedBox t₀ y₀ ρ ∧
    S = closedBox t₀ y₀ (2 * ρ) ∧ ∀ z ∈ S, WithLp.toLp 2 z.2 ∈ W

theorem IsMarginBoxOver.mono {W : Set (EuclideanSpace ℝ (Fin d))} {r r' : ℝ}
    {S₀ S : Set (ℝ × (Fin d → ℝ))} (h : IsMarginBoxOver W r' S₀ S) (hr : r' ≤ r) :
    IsMarginBoxOver W r S₀ S := by
  obtain ⟨t₀, y₀, ρ, hρ, hρr, h⟩ := h
  exact ⟨t₀, y₀, ρ, hρ, hρr.trans hr, h⟩

theorem IsMarginBoxOver.subset {W : Set (EuclideanSpace ℝ (Fin d))} {r : ℝ}
    {S₀ S : Set (ℝ × (Fin d → ℝ))} (h : IsMarginBoxOver W r S₀ S) : S₀ ⊆ S := by
  obtain ⟨t₀, y₀, ρ, hρ, -, h0, rfl, -⟩ := h
  exact fun z hz => ⟨(h0 hz).1.trans (by linarith), (h0 hz).2.trans (by linarith)⟩

theorem IsMarginBoxOver.measurableSet {W : Set (EuclideanSpace ℝ (Fin d))} {r : ℝ}
    {S₀ S : Set (ℝ × (Fin d → ℝ))} (h : IsMarginBoxOver W r S₀ S) : MeasurableSet S := by
  obtain ⟨t₀, y₀, ρ, -, -, -, rfl, -⟩ := h
  exact (isClosed_closedBox t₀ y₀ _).measurableSet

/-- **Piece estimate with a margin**: `φ` is a cut-off on the inner set `S₀`, the right-hand
side is localised on the outer set `S`. See the section docstring. -/
def PieceBoundOnM (p : ℝ≥0∞) (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (a : ℝ × (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ) (b : Fin d → ℝ × (Fin d → ℝ) → ℝ)
    (c : ℝ × (Fin d → ℝ) → ℝ) (β : Fin d → ℝ × (Fin d → ℝ) → ℝ)
    (γ : ℝ × (Fin d → ℝ) → ℝ)
    (Adm : ℝ → Set (ℝ × (Fin d → ℝ)) → Set (ℝ × (Fin d → ℝ)) → Prop) : Prop :=
  ∃ Nb : ℝ≥0, ∀ ε : ℝ, 0 < ε → ∃ r : ℝ, 0 < r ∧ ∀ Λ : ℝ, 0 ≤ Λ → ∀ c₀ : ℝ, 0 ≤ c₀ →
    ∃ Cb : ℝ≥0, ∀ (S₀ S : Set (ℝ × (Fin d → ℝ))), Adm r S₀ S →
      ∀ φ : ℝ × (Fin d → ℝ) → ℝ, IsCutOn S₀ c₀ Λ φ →
      ∀ (T : WithBot ℝ) (lam : ℝ), 1 ≤ lam → (Cb : ℝ) ≤ lam →
      ∀ u ut ux uxx, IsW12pSobolev p (parabolicCyl Ω T) u ut ux uxx →
      ∀ g gt gx, IsLiftClassG p (parabolicCyl Ω T) g gt gx →
      IsW01pZero p (parabolicCyl Ω T)
        (fun z => ∑ i, (β i z : ℂ) * ux i z + (γ z : ℂ) * u z - g z) →
      wCut p (parabolicCyl Ω T) lam φ u ut ux uxx ≤
        (Nb : ℝ≥0∞) * ENNReal.ofReal c₀ *
            (opLoc p (parabolicCyl Ω T) lam a b c (S.indicator 1) u ut ux uxx +
              gLoc p (parabolicCyl Ω T) lam (S.indicator 1) g gt gx) +
          (Nb : ℝ≥0∞) * ENNReal.ofReal c₀ * ENNReal.ofReal (ε + Cb * (Real.sqrt lam)⁻¹) *
            wLoc p (parabolicCyl Ω T) lam (S.indicator 1) u ut ux uxx +
          (Cb : ℝ≥0∞) * lowLoc p (parabolicCyl Ω T) lam (S.indicator 1) u ux

/-- **Interface of the boundary pieces, margin form**: the piece estimate for cut-offs on a box
of radius `ρ ≤ r` with the right-hand side localised on the doubled box, lying over a chart
neighbourhood `W`. -/
def BoundaryPieceBoundM (p : ℝ≥0∞) (Ω W : Set (EuclideanSpace ℝ (Fin d)))
    (a : ℝ × (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ) (b : Fin d → ℝ × (Fin d → ℝ) → ℝ)
    (c : ℝ × (Fin d → ℝ) → ℝ) (β : Fin d → ℝ × (Fin d → ℝ) → ℝ)
    (γ : ℝ × (Fin d → ℝ) → ℝ) : Prop :=
  PieceBoundOnM p Ω a b c β γ fun r S₀ S => IsMarginBoxOver W r S₀ S

/-! ### Monotonicity in the localising set -/

section MonoSet

variable {S₀ S : Set (ℝ × (Fin d → ℝ))}

theorem IsCutOn.mono_set {c₀ Λ : ℝ} {φ : ℝ × (Fin d → ℝ) → ℝ} (h : IsCutOn S₀ c₀ Λ φ)
    (hS : S₀ ⊆ S) (hc₀ : 0 ≤ c₀) (hΛ : 0 ≤ Λ) : IsCutOn S c₀ Λ φ := by
  have hi : ∀ z, S₀.indicator (1 : ℝ × (Fin d → ℝ) → ℝ) z ≤ S.indicator 1 z := fun z =>
    Set.indicator_le_indicator_of_subset hS (fun _ => zero_le_one) z
  refine ⟨h.1, fun z => ?_⟩
  obtain ⟨h0, h1, h2, h3⟩ := h.2 z
  exact ⟨h0.trans (mul_le_mul_of_nonneg_left (hi z) hc₀),
    h1.trans (mul_le_mul_of_nonneg_left (hi z) hΛ),
    fun i => (h2 i).trans (mul_le_mul_of_nonneg_left (hi z) hΛ),
    fun i k => (h3 i k).trans (mul_le_mul_of_nonneg_left (hi z) hΛ)⟩

theorem eLpNorm_indicator_smul_mono {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (hS₀ : MeasurableSet S₀) (hS : S₀ ⊆ S) (f : ℝ × (Fin d → ℝ) → E)
    (p : ℝ≥0∞) (μ : Measure (ℝ × (Fin d → ℝ))) :
    eLpNorm (fun z => S₀.indicator (1 : ℝ × (Fin d → ℝ) → ℝ) z • f z) p μ ≤
      eLpNorm (fun z => S.indicator (1 : ℝ × (Fin d → ℝ) → ℝ) z • f z) p μ := by
  have h : ∀ z, ‖S₀.indicator (1 : ℝ × (Fin d → ℝ) → ℝ) z • f z‖ ≤
      ‖S.indicator (1 : ℝ × (Fin d → ℝ) → ℝ) z • f z‖ := fun z => by
    by_cases h0 : z ∈ S₀
    · simp [h0, hS h0]
    · by_cases h1 : z ∈ S <;> simp [h0, h1]
  by_cases hg : AEStronglyMeasurable
      (fun z => S.indicator (1 : ℝ × (Fin d → ℝ) → ℝ) z • f z) μ
  · have he : (fun z => S₀.indicator (1 : ℝ × (Fin d → ℝ) → ℝ) z • f z) =
        fun z => S₀.indicator (1 : ℝ × (Fin d → ℝ) → ℝ) z •
          (S.indicator (1 : ℝ × (Fin d → ℝ) → ℝ) z • f z) := funext fun z => by
      by_cases h0 : z ∈ S₀
      · simp [h0, hS h0]
      · simp [h0]
    have hf : AEStronglyMeasurable
        (fun z => S₀.indicator (1 : ℝ × (Fin d → ℝ) → ℝ) z • f z) μ := by
      rw [he]
      exact (measurable_const.indicator hS₀).aestronglyMeasurable.smul hg
    exact eLpNorm_mono hf h
  · rw [eLpNorm_of_not_aestronglyMeasurable hg]
    exact le_top

variable (hS₀ : MeasurableSet S₀) (hS : S₀ ⊆ S) (p : ℝ≥0∞) (Q : Set (ℝ × (Fin d → ℝ)))
  (lam : ℝ)
include hS₀ hS

theorem opLoc_mono_set (a : ℝ × (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ)
    (b : Fin d → ℝ × (Fin d → ℝ) → ℝ) (c : ℝ × (Fin d → ℝ) → ℝ) (u ut : ℝ × (Fin d → ℝ) → ℂ)
    (ux : Fin d → ℝ × (Fin d → ℝ) → ℂ) (uxx : Fin d → Fin d → ℝ × (Fin d → ℝ) → ℂ) :
    opLoc p Q lam a b c (S₀.indicator 1) u ut ux uxx ≤
      opLoc p Q lam a b c (S.indicator 1) u ut ux uxx :=
  eLpNorm_indicator_smul_mono hS₀ hS _ _ _

theorem gLoc_mono_set (g gt : ℝ × (Fin d → ℝ) → ℂ) (gx : Fin d → ℝ × (Fin d → ℝ) → ℂ) :
    gLoc p Q lam (S₀.indicator 1) g gt gx ≤ gLoc p Q lam (S.indicator 1) g gt gx := by
  unfold gLoc
  gcongr <;> exact eLpNorm_indicator_smul_mono hS₀ hS _ _ _

theorem wLoc_mono_set (u ut : ℝ × (Fin d → ℝ) → ℂ) (ux : Fin d → ℝ × (Fin d → ℝ) → ℂ)
    (uxx : Fin d → Fin d → ℝ × (Fin d → ℝ) → ℂ) :
    wLoc p Q lam (S₀.indicator 1) u ut ux uxx ≤ wLoc p Q lam (S.indicator 1) u ut ux uxx := by
  unfold wLoc
  gcongr <;> exact eLpNorm_indicator_smul_mono hS₀ hS _ _ _

theorem lowLoc_mono_set (u : ℝ × (Fin d → ℝ) → ℂ) (ux : Fin d → ℝ × (Fin d → ℝ) → ℂ) :
    lowLoc p Q lam (S₀.indicator 1) u ux ≤ lowLoc p Q lam (S.indicator 1) u ux := by
  unfold lowLoc
  gcongr <;> exact eLpNorm_indicator_smul_mono hS₀ hS _ _ _

/-- The right-hand side of a piece estimate is monotone in the localising set. -/
theorem pieceRHS_mono_set (a : ℝ × (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ)
    (b : Fin d → ℝ × (Fin d → ℝ) → ℝ) (c : ℝ × (Fin d → ℝ) → ℝ) (N C : ℝ≥0) (c₀ δ : ℝ)
    (u ut : ℝ × (Fin d → ℝ) → ℂ) (ux : Fin d → ℝ × (Fin d → ℝ) → ℂ)
    (uxx : Fin d → Fin d → ℝ × (Fin d → ℝ) → ℂ) (g gt : ℝ × (Fin d → ℝ) → ℂ)
    (gx : Fin d → ℝ × (Fin d → ℝ) → ℂ) :
    (N : ℝ≥0∞) * ENNReal.ofReal c₀ *
          (opLoc p Q lam a b c (S₀.indicator 1) u ut ux uxx +
            gLoc p Q lam (S₀.indicator 1) g gt gx) +
        (N : ℝ≥0∞) * ENNReal.ofReal c₀ * ENNReal.ofReal δ *
          wLoc p Q lam (S₀.indicator 1) u ut ux uxx +
        (C : ℝ≥0∞) * lowLoc p Q lam (S₀.indicator 1) u ux ≤
      (N : ℝ≥0∞) * ENNReal.ofReal c₀ *
          (opLoc p Q lam a b c (S.indicator 1) u ut ux uxx +
            gLoc p Q lam (S.indicator 1) g gt gx) +
        (N : ℝ≥0∞) * ENNReal.ofReal c₀ * ENNReal.ofReal δ *
          wLoc p Q lam (S.indicator 1) u ut ux uxx +
        (C : ℝ≥0∞) * lowLoc p Q lam (S.indicator 1) u ux := by
  gcongr
  · exact opLoc_mono_set hS₀ hS p Q lam a b c u ut ux uxx
  · exact gLoc_mono_set hS₀ hS p Q lam g gt gx
  · exact wLoc_mono_set hS₀ hS p Q lam u ut ux uxx
  · exact lowLoc_mono_set hS₀ hS p Q lam u ux

end MonoSet

/-! ### Combining admissible classes -/

section Combine

variable {p : ℝ≥0∞} {Ω : Set (EuclideanSpace ℝ (Fin d))}
  {a : ℝ × (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ} {b : Fin d → ℝ × (Fin d → ℝ) → ℝ}
  {c : ℝ × (Fin d → ℝ) → ℝ} {β : Fin d → ℝ × (Fin d → ℝ) → ℝ} {γ : ℝ × (Fin d → ℝ) → ℝ}

theorem PieceBoundOnM.mono {A A' : ℝ → Set (ℝ × (Fin d → ℝ)) → Set (ℝ × (Fin d → ℝ)) → Prop}
    (h : PieceBoundOnM p Ω a b c β γ A) (hA : ∀ r S₀ S, A' r S₀ S → A r S₀ S) :
    PieceBoundOnM p Ω a b c β γ A' := by
  obtain ⟨N, hN⟩ := h
  refine ⟨N, fun ε hε => ?_⟩
  obtain ⟨r, hr, hC⟩ := hN ε hε
  exact ⟨r, hr, fun Λ hΛ c₀ hc₀ =>
    (hC Λ hΛ c₀ hc₀).imp fun Cb h S₀ S hS => h S₀ S (hA r S₀ S hS)⟩

theorem PieceBoundOnM.empty : PieceBoundOnM p Ω a b c β γ fun _ _ _ => False :=
  ⟨0, fun _ _ => ⟨1, one_pos, fun _ _ _ _ => ⟨0, fun _ _ h => h.elim⟩⟩⟩

/-- **Union of two admissible classes** (each monotone in the scale). -/
theorem PieceBoundOnM.or {A₁ A₂ : ℝ → Set (ℝ × (Fin d → ℝ)) → Set (ℝ × (Fin d → ℝ)) → Prop}
    (h₁ : PieceBoundOnM p Ω a b c β γ A₁) (h₂ : PieceBoundOnM p Ω a b c β γ A₂)
    (hm₁ : ∀ r r' S₀ S, r' ≤ r → A₁ r' S₀ S → A₁ r S₀ S)
    (hm₂ : ∀ r r' S₀ S, r' ≤ r → A₂ r' S₀ S → A₂ r S₀ S) :
    PieceBoundOnM p Ω a b c β γ fun r S₀ S => A₁ r S₀ S ∨ A₂ r S₀ S := by
  obtain ⟨N₁, H₁⟩ := h₁
  obtain ⟨N₂, H₂⟩ := h₂
  refine ⟨max N₁ N₂, fun ε hε => ?_⟩
  obtain ⟨r₁, hr₁, K₁⟩ := H₁ ε hε
  obtain ⟨r₂, hr₂, K₂⟩ := H₂ ε hε
  refine ⟨min r₁ r₂, lt_min hr₁ hr₂, fun Λ hΛ c₀ hc₀ => ?_⟩
  obtain ⟨C₁, L₁⟩ := K₁ Λ hΛ c₀ hc₀
  obtain ⟨C₂, L₂⟩ := K₂ Λ hΛ c₀ hc₀
  refine ⟨max C₁ C₂, fun S₀ S hS φ hφ T lam hlam hCl u ut ux uxx hu g gt gx hg hB => ?_⟩
  have hs : 0 ≤ (Real.sqrt lam)⁻¹ := inv_nonneg.2 (Real.sqrt_nonneg _)
  rcases hS with hS | hS
  · have hC : (C₁ : ℝ) ≤ lam := (NNReal.coe_le_coe.2 (le_max_left C₁ C₂)).trans hCl
    exact (L₁ S₀ S (hm₁ r₁ _ S₀ S (min_le_left _ _) hS) φ hφ T lam hlam hC u ut ux uxx hu g
      gt gx hg hB).trans (pieceRHS_mono (le_max_left _ _) (le_max_left _ _) c₀ ε _ hs _ _ _)
  · have hC : (C₂ : ℝ) ≤ lam := (NNReal.coe_le_coe.2 (le_max_right C₁ C₂)).trans hCl
    exact (L₂ S₀ S (hm₂ r₂ _ S₀ S (min_le_right _ _) hS) φ hφ T lam hlam hC u ut ux uxx hu g
      gt gx hg hB).trans (pieceRHS_mono (le_max_right _ _) (le_max_right _ _) c₀ ε _ hs _ _ _)

/-- **Finitely many chart neighbourhoods**, margin form. -/
theorem PieceBoundOnM.finset {ι : Type*} (s : Finset ι)
    (W : ι → Set (EuclideanSpace ℝ (Fin d)))
    (h : ∀ x ∈ s, BoundaryPieceBoundM p Ω (W x) a b c β γ) :
    PieceBoundOnM p Ω a b c β γ fun r S₀ S => ∃ x ∈ s, IsMarginBoxOver (W x) r S₀ S := by
  classical
  induction s using Finset.induction_on with
  | empty => exact PieceBoundOnM.empty.mono fun r S₀ S ⟨x, hx, _⟩ => by simp at hx
  | insert x s hx ih =>
    refine (PieceBoundOnM.or (h x (Finset.mem_insert_self x s))
      (ih fun y hy => h y (Finset.mem_insert_of_mem hy))
      (fun r r' S₀ S hr hS => hS.mono hr)
      (fun r r' S₀ S hr ⟨y, hy, hS⟩ => ⟨y, hy, hS.mono hr⟩)).mono
      fun r S₀ S ⟨y, hy, hS⟩ => ?_
    rcases Finset.mem_insert.1 hy with rfl | hy
    · exact Or.inl hS
    · exact Or.inr ⟨y, hy, hS⟩

/-- **From the committed form to the margin form**: enlarging the localising set weakens the
estimate. -/
theorem PieceBoundOn.toM {A : ℝ → Set (ℝ × (Fin d → ℝ)) → Prop}
    (h : PieceBoundOn p Ω a b c β γ A) :
    PieceBoundOnM p Ω a b c β γ fun r S₀ S => A r S₀ ∧ S₀ ⊆ S ∧ MeasurableSet S₀ := by
  obtain ⟨N, hN⟩ := h
  refine ⟨N, fun ε hε => ?_⟩
  obtain ⟨r, hr, hC⟩ := hN ε hε
  refine ⟨r, hr, fun Λ hΛ c₀ hc₀ => ?_⟩
  obtain ⟨Cb, hCb⟩ := hC Λ hΛ c₀ hc₀
  exact ⟨Cb, fun S₀ S hS φ hφ T lam hlam hCl u ut ux uxx hu g gt gx hg hB =>
    (hCb S₀ hS.1 φ hφ T lam hlam hCl u ut ux uxx hu g gt gx hg hB).trans
      (pieceRHS_mono_set hS.2.2 hS.2.1 p _ lam a b c N Cb c₀ _ u ut ux uxx g gt gx)⟩

/-- The norm of `φ u` vanishes for a cut-off on the empty set. -/
theorem wCut_eq_zero_of_isCutOn_empty {c₀ Λ : ℝ} {φ : ℝ × (Fin d → ℝ) → ℝ}
    (hφ : IsCutOn ∅ c₀ Λ φ) (Q : Set (ℝ × (Fin d → ℝ))) (lam : ℝ)
    (u ut : ℝ × (Fin d → ℝ) → ℂ) (ux : Fin d → ℝ × (Fin d → ℝ) → ℂ)
    (uxx : Fin d → Fin d → ℝ × (Fin d → ℝ) → ℂ) : wCut p Q lam φ u ut ux uxx = 0 := by
  have h0 : ∀ z, φ z = 0 := fun z => abs_nonpos_iff.1 (by simpa using (hφ.2 z).1)
  have h1 : ∀ z, dT φ z = 0 := fun z => abs_nonpos_iff.1 (by simpa using (hφ.2 z).2.1)
  have h2 : ∀ i z, dX φ i z = 0 := fun i z =>
    abs_nonpos_iff.1 (by simpa using (hφ.2 z).2.2.1 i)
  have h3 : ∀ i k z, dXX φ i k z = 0 := fun i k z =>
    abs_nonpos_iff.1 (by simpa using (hφ.2 z).2.2.2 i k)
  have hH : (hessNorm fun (_ _ : Fin d) (_ : ℝ × (Fin d → ℝ)) => (0 : ℂ)) = 0 := by
    funext z; simp [hessNorm]
  have hG : (gradNorm fun (_ : Fin d) (_ : ℝ × (Fin d → ℝ)) => (0 : ℂ)) = 0 := by
    funext z; simp [gradNorm]
  simp [wCut, wNormH, h0, h1, h2, h3, hH, hG]

/-- Pieces with empty inner set satisfy every piece estimate. -/
theorem PieceBoundOnM.emptyInner : PieceBoundOnM p Ω a b c β γ fun _ S₀ _ => S₀ = ∅ :=
  ⟨0, fun _ _ => ⟨1, one_pos, fun _ _ _ _ => ⟨0, fun S₀ _ hS φ hφ T lam _ _ u ut ux uxx _ _ _ _
    _ _ => by
      subst hS
      rw [wCut_eq_zero_of_isCutOn_empty hφ]
      exact zero_le⟩⟩⟩

end Combine

/-- **The interior pieces, margin form** (from `pieceBoundOn_interior`). -/
theorem pieceBoundOnM_interior {p : ℝ≥0∞} (hp : 1 < p) (hp' : p < ∞)
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : IsOpen Ω) {κ K : ℝ} (hκ : 0 < κ ∧ κ < 1)
    (hK : 0 ≤ K) {a : ℝ × (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ}
    {b : Fin d → ℝ × (Fin d → ℝ) → ℝ} {c : ℝ × (Fin d → ℝ) → ℝ}
    (β : Fin d → ℝ × (Fin d → ℝ) → ℝ) (γ : ℝ × (Fin d → ℝ) → ℝ)
    (ha_symm : ∀ z ∈ parabolicCyl Ω ⊥, ∀ i j, a z i j = a z j i)
    (ha_ell : ∀ z ∈ parabolicCyl Ω ⊥, ∀ ξ : Fin d → ℝ,
      κ * ∑ i, ξ i ^ 2 ≤ ∑ i, ∑ j, a z i j * ξ i * ξ j ∧
        ∑ i, ∑ j, a z i j * ξ i * ξ j ≤ κ⁻¹ * ∑ i, ξ i ^ 2)
    (ha_uc : ∀ i j, UniformContinuousOn (fun z => a z i j) (parabolicCyl Ω ⊥))
    (hb_meas : ∀ i, AEMeasurable (b i) (volume.restrict (parabolicCyl Ω ⊥)))
    (hb_bdd : ∀ i, ∀ z ∈ parabolicCyl Ω ⊥, |b i z| ≤ K)
    (hc_meas : AEMeasurable c (volume.restrict (parabolicCyl Ω ⊥)))
    (hc_bdd : ∀ z ∈ parabolicCyl Ω ⊥, |c z| ≤ K) :
    PieceBoundOnM p Ω a b c β γ fun r S₀ S => IsInteriorBox Ω r S₀ ∧ S₀ ⊆ S :=
  (pieceBoundOn_interior hp hp' hΩ hκ hK β γ ha_symm ha_ell ha_uc hb_meas hb_bdd hc_meas
    hc_bdd).toM.mono fun _ _ _ h => ⟨h.1, h.2, h.1.1.choose_spec.choose_spec.1⟩

end ReactionDiffusionLib.ParabolicOblique.Assembly
end

/-!
## Piece estimates with a margin, constants depending on the box radius

A variant of `PieceBoundOnM` in which the constant `C_b` may depend on the radius `ρ` of the
box carrying the cut-off. The admissible class `Adm ρ S₀ S` is indexed by the actual radius
`ρ`, and `PieceBoundOnMρ p Ω a b c β γ Adm` has the quantifier order
`∃ N_b, ∀ ε > 0, ∃ r > 0, ∀ ρ ∈ (0, r], ∀ Λ ≥ 0, ∀ c₀ ≥ 0, ∃ C_b`, and then for all
`(S₀, S)` with `Adm ρ S₀ S`, all `φ` with `IsCutOn S₀ c₀ Λ φ`, all `T`, all `λ ≥ max(1, C_b)`
and all `u`, `g` as in the target problem:
`‖φ u‖_{W,λ} ≤ N_b c₀ (opLoc 1_S u + gLoc 1_S g) + N_b c₀ (ε + C_b λ^{-1/2}) wLoc 1_S u
  + C_b lowLoc 1_S u`.
The constants `N_b` and `r` stay uniform; `C_b` may depend on `ρ`, `Λ` and `c₀`.

For the boundary pieces (`IsMarginBoxOverρ W ρ S₀ S`) the inner set lies in the closed box of
radius `ρ` around `(t₀, y₀)` and `S` is the closed box of radius `2ρ` around the same point,
lying over `W`.

A margin piece estimate with uniform constants gives one of this form
(`PieceBoundOnM.toMρ`, `BoundaryPieceBoundM.toMρ`); in particular the interior pieces
(`pieceBoundOnMρ_interior`). Pieces with empty inner set are trivial
(`PieceBoundOnMρ.emptyInner`). Since the class is indexed by the actual radius, the union of
two classes needs no monotonicity in the scale (`PieceBoundOnMρ.or`).

### References

* N. V. Krylov, *Lectures on Elliptic and Parabolic Equations in Sobolev Spaces*, GSM 96,
  §§8.3–8.5 (localisation, flattening, freezing and absorption; elliptic case).
-/

@[expose] public section

namespace ReactionDiffusionLib.ParabolicOblique.Assembly

open MeasureTheory ReactionDiffusionLib.Krylov
open scoped ENNReal NNReal

variable {d : ℕ}

/-- **Margin boxes of radius `ρ` over `W`**: the inner set `S₀` lies in the closed box of
radius `ρ` around `(t₀, y₀)`, and `S` is the closed box of radius `2ρ` around `(t₀, y₀)`,
lying over `W`. -/
def IsMarginBoxOverρ (W : Set (EuclideanSpace ℝ (Fin d))) (ρ : ℝ)
    (S₀ S : Set (ℝ × (Fin d → ℝ))) : Prop :=
  ∃ (t₀ : ℝ) (y₀ : Fin d → ℝ), S₀ ⊆ closedBox t₀ y₀ ρ ∧
    S = closedBox t₀ y₀ (2 * ρ) ∧ ∀ z ∈ S, WithLp.toLp 2 z.2 ∈ W

theorem IsMarginBoxOverρ.toIsMarginBoxOver {W : Set (EuclideanSpace ℝ (Fin d))} {r ρ : ℝ}
    {S₀ S : Set (ℝ × (Fin d → ℝ))} (h : IsMarginBoxOverρ W ρ S₀ S) (hρ : 0 < ρ)
    (hρr : ρ ≤ r) : IsMarginBoxOver W r S₀ S := by
  obtain ⟨t₀, y₀, h⟩ := h
  exact ⟨t₀, y₀, ρ, hρ, hρr, h⟩

/-- **Piece estimate with a margin, constant depending on the radius**: as `PieceBoundOnM`,
with the admissible class indexed by the radius `ρ ∈ (0, r]` and `C_b` chosen after `ρ`. See
the section docstring. -/
def PieceBoundOnMρ (p : ℝ≥0∞) (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (a : ℝ × (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ) (b : Fin d → ℝ × (Fin d → ℝ) → ℝ)
    (c : ℝ × (Fin d → ℝ) → ℝ) (β : Fin d → ℝ × (Fin d → ℝ) → ℝ)
    (γ : ℝ × (Fin d → ℝ) → ℝ)
    (Adm : ℝ → Set (ℝ × (Fin d → ℝ)) → Set (ℝ × (Fin d → ℝ)) → Prop) : Prop :=
  ∃ Nb : ℝ≥0, ∀ ε : ℝ, 0 < ε → ∃ r : ℝ, 0 < r ∧ ∀ ρ : ℝ, 0 < ρ → ρ ≤ r →
    ∀ Λ : ℝ, 0 ≤ Λ → ∀ c₀ : ℝ, 0 ≤ c₀ →
    ∃ Cb : ℝ≥0, ∀ (S₀ S : Set (ℝ × (Fin d → ℝ))), Adm ρ S₀ S →
      ∀ φ : ℝ × (Fin d → ℝ) → ℝ, IsCutOn S₀ c₀ Λ φ →
      ∀ (T : WithBot ℝ) (lam : ℝ), 1 ≤ lam → (Cb : ℝ) ≤ lam →
      ∀ u ut ux uxx, IsW12pSobolev p (parabolicCyl Ω T) u ut ux uxx →
      ∀ g gt gx, IsLiftClassG p (parabolicCyl Ω T) g gt gx →
      IsW01pZero p (parabolicCyl Ω T)
        (fun z => ∑ i, (β i z : ℂ) * ux i z + (γ z : ℂ) * u z - g z) →
      wCut p (parabolicCyl Ω T) lam φ u ut ux uxx ≤
        (Nb : ℝ≥0∞) * ENNReal.ofReal c₀ *
            (opLoc p (parabolicCyl Ω T) lam a b c (S.indicator 1) u ut ux uxx +
              gLoc p (parabolicCyl Ω T) lam (S.indicator 1) g gt gx) +
          (Nb : ℝ≥0∞) * ENNReal.ofReal c₀ * ENNReal.ofReal (ε + Cb * (Real.sqrt lam)⁻¹) *
            wLoc p (parabolicCyl Ω T) lam (S.indicator 1) u ut ux uxx +
          (Cb : ℝ≥0∞) * lowLoc p (parabolicCyl Ω T) lam (S.indicator 1) u ux

/-- **Interface of the boundary pieces, margin form with radius-dependent constants**: the
piece estimate for cut-offs on a box of radius `ρ ∈ (0, r]` with the right-hand side localised
on the doubled box, lying over a chart neighbourhood `W`; `C_b` may depend on `ρ`. -/
def BoundaryPieceBoundMρ (p : ℝ≥0∞) (Ω W : Set (EuclideanSpace ℝ (Fin d)))
    (a : ℝ × (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ) (b : Fin d → ℝ × (Fin d → ℝ) → ℝ)
    (c : ℝ × (Fin d → ℝ) → ℝ) (β : Fin d → ℝ × (Fin d → ℝ) → ℝ)
    (γ : ℝ × (Fin d → ℝ) → ℝ) : Prop :=
  PieceBoundOnMρ p Ω a b c β γ fun ρ S₀ S => IsMarginBoxOverρ W ρ S₀ S

section Combine

variable {p : ℝ≥0∞} {Ω : Set (EuclideanSpace ℝ (Fin d))}
  {a : ℝ × (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ} {b : Fin d → ℝ × (Fin d → ℝ) → ℝ}
  {c : ℝ × (Fin d → ℝ) → ℝ} {β : Fin d → ℝ × (Fin d → ℝ) → ℝ} {γ : ℝ × (Fin d → ℝ) → ℝ}

/-- **From uniform constants to radius-dependent constants**: a margin piece estimate for a
class `A` at scale `r` gives one for every class `A'` whose members of radius `ρ ∈ (0, r]` are
members of `A` at scale `r`. -/
theorem PieceBoundOnM.toMρ
    {A A' : ℝ → Set (ℝ × (Fin d → ℝ)) → Set (ℝ × (Fin d → ℝ)) → Prop}
    (h : PieceBoundOnM p Ω a b c β γ A)
    (hA : ∀ r ρ S₀ S, 0 < ρ → ρ ≤ r → A' ρ S₀ S → A r S₀ S) :
    PieceBoundOnMρ p Ω a b c β γ A' := by
  obtain ⟨N, hN⟩ := h
  refine ⟨N, fun ε hε => ?_⟩
  obtain ⟨r, hr, hC⟩ := hN ε hε
  exact ⟨r, hr, fun ρ hρ hρr Λ hΛ c₀ hc₀ =>
    (hC Λ hΛ c₀ hc₀).imp fun Cb h S₀ S hS => h S₀ S (hA r ρ S₀ S hρ hρr hS)⟩

/-- The committed margin interface of the boundary pieces implies the radius-dependent one. -/
theorem BoundaryPieceBoundM.toMρ {W : Set (EuclideanSpace ℝ (Fin d))}
    (h : BoundaryPieceBoundM p Ω W a b c β γ) : BoundaryPieceBoundMρ p Ω W a b c β γ :=
  PieceBoundOnM.toMρ h fun _ _ _ _ hρ hρr hS => hS.toIsMarginBoxOver hρ hρr

theorem PieceBoundOnMρ.mono
    {A A' : ℝ → Set (ℝ × (Fin d → ℝ)) → Set (ℝ × (Fin d → ℝ)) → Prop}
    (h : PieceBoundOnMρ p Ω a b c β γ A) (hA : ∀ ρ S₀ S, A' ρ S₀ S → A ρ S₀ S) :
    PieceBoundOnMρ p Ω a b c β γ A' := by
  obtain ⟨N, hN⟩ := h
  refine ⟨N, fun ε hε => ?_⟩
  obtain ⟨r, hr, hC⟩ := hN ε hε
  exact ⟨r, hr, fun ρ hρ hρr Λ hΛ c₀ hc₀ =>
    (hC ρ hρ hρr Λ hΛ c₀ hc₀).imp fun Cb h S₀ S hS => h S₀ S (hA ρ S₀ S hS)⟩

theorem PieceBoundOnMρ.empty : PieceBoundOnMρ p Ω a b c β γ fun _ _ _ => False :=
  ⟨0, fun _ _ => ⟨1, one_pos, fun _ _ _ _ _ _ _ => ⟨0, fun _ _ h => h.elim⟩⟩⟩

/-- **Union of two admissible classes** (no monotonicity in the scale needed). -/
theorem PieceBoundOnMρ.or
    {A₁ A₂ : ℝ → Set (ℝ × (Fin d → ℝ)) → Set (ℝ × (Fin d → ℝ)) → Prop}
    (h₁ : PieceBoundOnMρ p Ω a b c β γ A₁) (h₂ : PieceBoundOnMρ p Ω a b c β γ A₂) :
    PieceBoundOnMρ p Ω a b c β γ fun ρ S₀ S => A₁ ρ S₀ S ∨ A₂ ρ S₀ S := by
  obtain ⟨N₁, H₁⟩ := h₁
  obtain ⟨N₂, H₂⟩ := h₂
  refine ⟨max N₁ N₂, fun ε hε => ?_⟩
  obtain ⟨r₁, hr₁, K₁⟩ := H₁ ε hε
  obtain ⟨r₂, hr₂, K₂⟩ := H₂ ε hε
  refine ⟨min r₁ r₂, lt_min hr₁ hr₂, fun ρ hρ hρr Λ hΛ c₀ hc₀ => ?_⟩
  obtain ⟨C₁, L₁⟩ := K₁ ρ hρ (hρr.trans (min_le_left _ _)) Λ hΛ c₀ hc₀
  obtain ⟨C₂, L₂⟩ := K₂ ρ hρ (hρr.trans (min_le_right _ _)) Λ hΛ c₀ hc₀
  refine ⟨max C₁ C₂, fun S₀ S hS φ hφ T lam hlam hCl u ut ux uxx hu g gt gx hg hB => ?_⟩
  have hs : 0 ≤ (Real.sqrt lam)⁻¹ := inv_nonneg.2 (Real.sqrt_nonneg _)
  rcases hS with hS | hS
  · have hC : (C₁ : ℝ) ≤ lam := (NNReal.coe_le_coe.2 (le_max_left C₁ C₂)).trans hCl
    exact (L₁ S₀ S hS φ hφ T lam hlam hC u ut ux uxx hu g gt gx hg hB).trans
      (pieceRHS_mono (le_max_left _ _) (le_max_left _ _) c₀ ε _ hs _ _ _)
  · have hC : (C₂ : ℝ) ≤ lam := (NNReal.coe_le_coe.2 (le_max_right C₁ C₂)).trans hCl
    exact (L₂ S₀ S hS φ hφ T lam hlam hC u ut ux uxx hu g gt gx hg hB).trans
      (pieceRHS_mono (le_max_right _ _) (le_max_right _ _) c₀ ε _ hs _ _ _)

/-- **Finitely many chart neighbourhoods**, radius-dependent form. -/
theorem PieceBoundOnMρ.finset {ι : Type*} (s : Finset ι)
    (W : ι → Set (EuclideanSpace ℝ (Fin d)))
    (h : ∀ x ∈ s, BoundaryPieceBoundMρ p Ω (W x) a b c β γ) :
    PieceBoundOnMρ p Ω a b c β γ fun ρ S₀ S => ∃ x ∈ s, IsMarginBoxOverρ (W x) ρ S₀ S := by
  classical
  induction s using Finset.induction_on with
  | empty => exact PieceBoundOnMρ.empty.mono fun ρ S₀ S ⟨x, hx, _⟩ => by simp at hx
  | insert x s hx ih =>
    refine (PieceBoundOnMρ.or (h x (Finset.mem_insert_self x s))
      (ih fun y hy => h y (Finset.mem_insert_of_mem hy))).mono fun ρ S₀ S ⟨y, hy, hS⟩ => ?_
    rcases Finset.mem_insert.1 hy with rfl | hy
    · exact Or.inl hS
    · exact Or.inr ⟨y, hy, hS⟩

/-- Pieces with empty inner set satisfy every piece estimate. -/
theorem PieceBoundOnMρ.emptyInner : PieceBoundOnMρ p Ω a b c β γ fun _ S₀ _ => S₀ = ∅ :=
  PieceBoundOnM.emptyInner.toMρ fun _ _ _ _ _ _ h => h

end Combine

/-- **The interior pieces, radius-dependent form** (from `pieceBoundOnM_interior`). -/
theorem pieceBoundOnMρ_interior {p : ℝ≥0∞} (hp : 1 < p) (hp' : p < ∞)
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : IsOpen Ω) {κ K : ℝ} (hκ : 0 < κ ∧ κ < 1)
    (hK : 0 ≤ K) {a : ℝ × (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ}
    {b : Fin d → ℝ × (Fin d → ℝ) → ℝ} {c : ℝ × (Fin d → ℝ) → ℝ}
    (β : Fin d → ℝ × (Fin d → ℝ) → ℝ) (γ : ℝ × (Fin d → ℝ) → ℝ)
    (ha_symm : ∀ z ∈ parabolicCyl Ω ⊥, ∀ i j, a z i j = a z j i)
    (ha_ell : ∀ z ∈ parabolicCyl Ω ⊥, ∀ ξ : Fin d → ℝ,
      κ * ∑ i, ξ i ^ 2 ≤ ∑ i, ∑ j, a z i j * ξ i * ξ j ∧
        ∑ i, ∑ j, a z i j * ξ i * ξ j ≤ κ⁻¹ * ∑ i, ξ i ^ 2)
    (ha_uc : ∀ i j, UniformContinuousOn (fun z => a z i j) (parabolicCyl Ω ⊥))
    (hb_meas : ∀ i, AEMeasurable (b i) (volume.restrict (parabolicCyl Ω ⊥)))
    (hb_bdd : ∀ i, ∀ z ∈ parabolicCyl Ω ⊥, |b i z| ≤ K)
    (hc_meas : AEMeasurable c (volume.restrict (parabolicCyl Ω ⊥)))
    (hc_bdd : ∀ z ∈ parabolicCyl Ω ⊥, |c z| ≤ K) :
    PieceBoundOnMρ p Ω a b c β γ fun ρ S₀ S => IsInteriorBox Ω ρ S₀ ∧ S₀ ⊆ S :=
  (pieceBoundOnM_interior hp hp' hΩ hκ hK β γ ha_symm ha_ell ha_uc hb_meas hb_bdd hc_meas
    hc_bdd).toMρ fun _ _ _ _ _ hρr h => ⟨h.1.mono hρr, h.2⟩

end ReactionDiffusionLib.ParabolicOblique.Assembly
end

/-!
## Piece estimates for cut-offs with a bounded mixed derivative

A variant of `PieceBoundOnMρ` in which the cut-offs range over the smaller class `IsCutOnT`:
`IsCutOn S c₀ Λ φ` together with the bound `|∂_t D_i φ| ≤ Λ 1_S` of the mixed derivatives.
The quantifier order is that of `PieceBoundOnMρ`:
`∃ N_b, ∀ ε > 0, ∃ r > 0, ∀ ρ ∈ (0, r], ∀ Λ ≥ 0, ∀ c₀ ≥ 0, ∃ C_b`, and then for all
`(S₀, S)` with `Adm ρ S₀ S`, all `φ` with `IsCutOnT S₀ c₀ Λ φ`, all `T`, all
`λ ≥ max(1, C_b)` and all `u`, `g` as in the target problem:
`‖φ u‖_{W,λ} ≤ N_b c₀ (opLoc 1_S u + gLoc 1_S g) + N_b c₀ (ε + C_b λ^{-1/2}) wLoc 1_S u
  + C_b lowLoc 1_S u`.

With the mixed derivative bounded, the coefficient `Σ_i β^i D_i φ` of the commutator in the
boundary condition inherits the Hölder continuity in `t` of `β`, with constants depending only
on `Λ` and the data.

Since the class of cut-offs is smaller, an estimate `PieceBoundOnMρ` gives one of this form
(`PieceBoundOnMρ.toT`); in particular the interior pieces (`pieceBoundOnMρT_interior`) and the
pieces with empty inner set (`PieceBoundOnMρT.emptyInner`).

### References

* N. V. Krylov, *Lectures on Elliptic and Parabolic Equations in Sobolev Spaces*, GSM 96,
  §§8.3–8.5 (localisation, flattening, freezing and absorption; elliptic case).
-/

@[expose] public section

namespace ReactionDiffusionLib.ParabolicOblique.Assembly

open MeasureTheory ReactionDiffusionLib.Krylov
open scoped ENNReal NNReal

variable {d : ℕ}

/-- `φ` is a cut-off on `S` (`IsCutOn S c₀ Λ φ`) whose mixed derivatives satisfy
`|∂_t D_i φ| ≤ Λ 1_S`. -/
def IsCutOnT (S : Set (ℝ × (Fin d → ℝ))) (c₀ Λ : ℝ) (φ : ℝ × (Fin d → ℝ) → ℝ) : Prop :=
  IsCutOn S c₀ Λ φ ∧ ∀ i z, |dT (dX φ i) z| ≤ Λ * S.indicator 1 z

theorem IsCutOnT.toIsCutOn {S : Set (ℝ × (Fin d → ℝ))} {c₀ Λ : ℝ}
    {φ : ℝ × (Fin d → ℝ) → ℝ} (h : IsCutOnT S c₀ Λ φ) : IsCutOn S c₀ Λ φ :=
  h.1

/-- An `IsCutOnT` cut-off on `S₀ ⊆ S` is one on `S`. -/
theorem IsCutOnT.mono_set {S₀ S : Set (ℝ × (Fin d → ℝ))} {c₀ Λ : ℝ}
    {φ : ℝ × (Fin d → ℝ) → ℝ} (h : IsCutOnT S₀ c₀ Λ φ) (hS : S₀ ⊆ S) (hc₀ : 0 ≤ c₀)
    (hΛ : 0 ≤ Λ) : IsCutOnT S c₀ Λ φ :=
  ⟨h.1.mono_set hS hc₀ hΛ, fun i z => (h.2 i z).trans (mul_le_mul_of_nonneg_left
    (Set.indicator_le_indicator_of_subset hS (fun _ => zero_le_one) z) hΛ)⟩

/-- **Piece estimate for cut-offs with bounded mixed derivative**: as `PieceBoundOnMρ`, with
`φ` ranging over `IsCutOnT S₀ c₀ Λ`. See the section docstring. -/
def PieceBoundOnMρT (p : ℝ≥0∞) (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (a : ℝ × (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ) (b : Fin d → ℝ × (Fin d → ℝ) → ℝ)
    (c : ℝ × (Fin d → ℝ) → ℝ) (β : Fin d → ℝ × (Fin d → ℝ) → ℝ)
    (γ : ℝ × (Fin d → ℝ) → ℝ)
    (Adm : ℝ → Set (ℝ × (Fin d → ℝ)) → Set (ℝ × (Fin d → ℝ)) → Prop) : Prop :=
  ∃ Nb : ℝ≥0, ∀ ε : ℝ, 0 < ε → ∃ r : ℝ, 0 < r ∧ ∀ ρ : ℝ, 0 < ρ → ρ ≤ r →
    ∀ Λ : ℝ, 0 ≤ Λ → ∀ c₀ : ℝ, 0 ≤ c₀ →
    ∃ Cb : ℝ≥0, ∀ (S₀ S : Set (ℝ × (Fin d → ℝ))), Adm ρ S₀ S →
      ∀ φ : ℝ × (Fin d → ℝ) → ℝ, IsCutOnT S₀ c₀ Λ φ →
      ∀ (T : WithBot ℝ) (lam : ℝ), 1 ≤ lam → (Cb : ℝ) ≤ lam →
      ∀ u ut ux uxx, IsW12pSobolev p (parabolicCyl Ω T) u ut ux uxx →
      ∀ g gt gx, IsLiftClassG p (parabolicCyl Ω T) g gt gx →
      IsW01pZero p (parabolicCyl Ω T)
        (fun z => ∑ i, (β i z : ℂ) * ux i z + (γ z : ℂ) * u z - g z) →
      wCut p (parabolicCyl Ω T) lam φ u ut ux uxx ≤
        (Nb : ℝ≥0∞) * ENNReal.ofReal c₀ *
            (opLoc p (parabolicCyl Ω T) lam a b c (S.indicator 1) u ut ux uxx +
              gLoc p (parabolicCyl Ω T) lam (S.indicator 1) g gt gx) +
          (Nb : ℝ≥0∞) * ENNReal.ofReal c₀ * ENNReal.ofReal (ε + Cb * (Real.sqrt lam)⁻¹) *
            wLoc p (parabolicCyl Ω T) lam (S.indicator 1) u ut ux uxx +
          (Cb : ℝ≥0∞) * lowLoc p (parabolicCyl Ω T) lam (S.indicator 1) u ux

/-- **Interface of the boundary pieces, cut-offs with bounded mixed derivative**: the piece
estimate for `IsCutOnT` cut-offs on a box of radius `ρ ∈ (0, r]` with the right-hand side
localised on the doubled box, lying over a chart neighbourhood `W`. -/
def BoundaryPieceBoundMρT (p : ℝ≥0∞) (Ω W : Set (EuclideanSpace ℝ (Fin d)))
    (a : ℝ × (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ) (b : Fin d → ℝ × (Fin d → ℝ) → ℝ)
    (c : ℝ × (Fin d → ℝ) → ℝ) (β : Fin d → ℝ × (Fin d → ℝ) → ℝ)
    (γ : ℝ × (Fin d → ℝ) → ℝ) : Prop :=
  PieceBoundOnMρT p Ω a b c β γ fun ρ S₀ S => IsMarginBoxOverρ W ρ S₀ S

section Combine

variable {p : ℝ≥0∞} {Ω : Set (EuclideanSpace ℝ (Fin d))}
  {a : ℝ × (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ} {b : Fin d → ℝ × (Fin d → ℝ) → ℝ}
  {c : ℝ × (Fin d → ℝ) → ℝ} {β : Fin d → ℝ × (Fin d → ℝ) → ℝ} {γ : ℝ × (Fin d → ℝ) → ℝ}

/-- **Fewer cut-offs**: an estimate for all `IsCutOn` cut-offs gives one for the `IsCutOnT`
cut-offs. -/
theorem PieceBoundOnMρ.toT
    {A : ℝ → Set (ℝ × (Fin d → ℝ)) → Set (ℝ × (Fin d → ℝ)) → Prop}
    (h : PieceBoundOnMρ p Ω a b c β γ A) : PieceBoundOnMρT p Ω a b c β γ A := by
  obtain ⟨N, hN⟩ := h
  refine ⟨N, fun ε hε => ?_⟩
  obtain ⟨r, hr, hC⟩ := hN ε hε
  exact ⟨r, hr, fun ρ hρ hρr Λ hΛ c₀ hc₀ =>
    (hC ρ hρ hρr Λ hΛ c₀ hc₀).imp fun Cb h S₀ S hS φ hφ => h S₀ S hS φ hφ.1⟩

/-- The radius-dependent margin interface of the boundary pieces implies the one for cut-offs
with bounded mixed derivative. -/
theorem BoundaryPieceBoundMρ.toT {W : Set (EuclideanSpace ℝ (Fin d))}
    (h : BoundaryPieceBoundMρ p Ω W a b c β γ) : BoundaryPieceBoundMρT p Ω W a b c β γ :=
  PieceBoundOnMρ.toT h

theorem PieceBoundOnMρT.mono
    {A A' : ℝ → Set (ℝ × (Fin d → ℝ)) → Set (ℝ × (Fin d → ℝ)) → Prop}
    (h : PieceBoundOnMρT p Ω a b c β γ A) (hA : ∀ ρ S₀ S, A' ρ S₀ S → A ρ S₀ S) :
    PieceBoundOnMρT p Ω a b c β γ A' := by
  obtain ⟨N, hN⟩ := h
  refine ⟨N, fun ε hε => ?_⟩
  obtain ⟨r, hr, hC⟩ := hN ε hε
  exact ⟨r, hr, fun ρ hρ hρr Λ hΛ c₀ hc₀ =>
    (hC ρ hρ hρr Λ hΛ c₀ hc₀).imp fun Cb h S₀ S hS => h S₀ S (hA ρ S₀ S hS)⟩

theorem PieceBoundOnMρT.empty : PieceBoundOnMρT p Ω a b c β γ fun _ _ _ => False :=
  ⟨0, fun _ _ => ⟨1, one_pos, fun _ _ _ _ _ _ _ => ⟨0, fun _ _ h => h.elim⟩⟩⟩

/-- **Union of two admissible classes.** -/
theorem PieceBoundOnMρT.or
    {A₁ A₂ : ℝ → Set (ℝ × (Fin d → ℝ)) → Set (ℝ × (Fin d → ℝ)) → Prop}
    (h₁ : PieceBoundOnMρT p Ω a b c β γ A₁) (h₂ : PieceBoundOnMρT p Ω a b c β γ A₂) :
    PieceBoundOnMρT p Ω a b c β γ fun ρ S₀ S => A₁ ρ S₀ S ∨ A₂ ρ S₀ S := by
  obtain ⟨N₁, H₁⟩ := h₁
  obtain ⟨N₂, H₂⟩ := h₂
  refine ⟨max N₁ N₂, fun ε hε => ?_⟩
  obtain ⟨r₁, hr₁, K₁⟩ := H₁ ε hε
  obtain ⟨r₂, hr₂, K₂⟩ := H₂ ε hε
  refine ⟨min r₁ r₂, lt_min hr₁ hr₂, fun ρ hρ hρr Λ hΛ c₀ hc₀ => ?_⟩
  obtain ⟨C₁, L₁⟩ := K₁ ρ hρ (hρr.trans (min_le_left _ _)) Λ hΛ c₀ hc₀
  obtain ⟨C₂, L₂⟩ := K₂ ρ hρ (hρr.trans (min_le_right _ _)) Λ hΛ c₀ hc₀
  refine ⟨max C₁ C₂, fun S₀ S hS φ hφ T lam hlam hCl u ut ux uxx hu g gt gx hg hB => ?_⟩
  have hs : 0 ≤ (Real.sqrt lam)⁻¹ := inv_nonneg.2 (Real.sqrt_nonneg _)
  rcases hS with hS | hS
  · have hC : (C₁ : ℝ) ≤ lam := (NNReal.coe_le_coe.2 (le_max_left C₁ C₂)).trans hCl
    exact (L₁ S₀ S hS φ hφ T lam hlam hC u ut ux uxx hu g gt gx hg hB).trans
      (pieceRHS_mono (le_max_left _ _) (le_max_left _ _) c₀ ε _ hs _ _ _)
  · have hC : (C₂ : ℝ) ≤ lam := (NNReal.coe_le_coe.2 (le_max_right C₁ C₂)).trans hCl
    exact (L₂ S₀ S hS φ hφ T lam hlam hC u ut ux uxx hu g gt gx hg hB).trans
      (pieceRHS_mono (le_max_right _ _) (le_max_right _ _) c₀ ε _ hs _ _ _)

/-- **Finitely many chart neighbourhoods.** -/
theorem PieceBoundOnMρT.finset {ι : Type*} (s : Finset ι)
    (W : ι → Set (EuclideanSpace ℝ (Fin d)))
    (h : ∀ x ∈ s, BoundaryPieceBoundMρT p Ω (W x) a b c β γ) :
    PieceBoundOnMρT p Ω a b c β γ fun ρ S₀ S => ∃ x ∈ s, IsMarginBoxOverρ (W x) ρ S₀ S := by
  classical
  induction s using Finset.induction_on with
  | empty => exact PieceBoundOnMρT.empty.mono fun ρ S₀ S ⟨x, hx, _⟩ => by simp at hx
  | insert x s hx ih =>
    refine (PieceBoundOnMρT.or (h x (Finset.mem_insert_self x s))
      (ih fun y hy => h y (Finset.mem_insert_of_mem hy))).mono fun ρ S₀ S ⟨y, hy, hS⟩ => ?_
    rcases Finset.mem_insert.1 hy with rfl | hy
    · exact Or.inl hS
    · exact Or.inr ⟨y, hy, hS⟩

/-- Pieces with empty inner set satisfy every piece estimate. -/
theorem PieceBoundOnMρT.emptyInner : PieceBoundOnMρT p Ω a b c β γ fun _ S₀ _ => S₀ = ∅ :=
  PieceBoundOnMρ.emptyInner.toT

end Combine

/-- **The interior pieces, cut-offs with bounded mixed derivative** (from
`pieceBoundOnMρ_interior`). -/
theorem pieceBoundOnMρT_interior {p : ℝ≥0∞} (hp : 1 < p) (hp' : p < ∞)
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : IsOpen Ω) {κ K : ℝ} (hκ : 0 < κ ∧ κ < 1)
    (hK : 0 ≤ K) {a : ℝ × (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ}
    {b : Fin d → ℝ × (Fin d → ℝ) → ℝ} {c : ℝ × (Fin d → ℝ) → ℝ}
    (β : Fin d → ℝ × (Fin d → ℝ) → ℝ) (γ : ℝ × (Fin d → ℝ) → ℝ)
    (ha_symm : ∀ z ∈ parabolicCyl Ω ⊥, ∀ i j, a z i j = a z j i)
    (ha_ell : ∀ z ∈ parabolicCyl Ω ⊥, ∀ ξ : Fin d → ℝ,
      κ * ∑ i, ξ i ^ 2 ≤ ∑ i, ∑ j, a z i j * ξ i * ξ j ∧
        ∑ i, ∑ j, a z i j * ξ i * ξ j ≤ κ⁻¹ * ∑ i, ξ i ^ 2)
    (ha_uc : ∀ i j, UniformContinuousOn (fun z => a z i j) (parabolicCyl Ω ⊥))
    (hb_meas : ∀ i, AEMeasurable (b i) (volume.restrict (parabolicCyl Ω ⊥)))
    (hb_bdd : ∀ i, ∀ z ∈ parabolicCyl Ω ⊥, |b i z| ≤ K)
    (hc_meas : AEMeasurable c (volume.restrict (parabolicCyl Ω ⊥)))
    (hc_bdd : ∀ z ∈ parabolicCyl Ω ⊥, |c z| ≤ K) :
    PieceBoundOnMρT p Ω a b c β γ fun ρ S₀ S => IsInteriorBox Ω ρ S₀ ∧ S₀ ⊆ S :=
  (pieceBoundOnMρ_interior hp hp' hΩ hκ hK β γ ha_symm ha_ell ha_uc hb_meas hb_bdd hc_meas
    hc_bdd).toT

end ReactionDiffusionLib.ParabolicOblique.Assembly
end

/-!
## Smallness of a cut-off supported in a small box

A `C²` cut-off `φ` with `|D_iφ|, |D_jD_iφ| ≤ Λ 1_{S₀}` and `|φ| ≤ c₀ 1_{S₀}`, where `S₀` lies in
the closed box of radius `ρ` around `(t₀, y₀)`, satisfies `|D_iφ| ≤ 3ρΛ` and `|φ| ≤ 9ρ²Λ`
(`IsCutOn.abs_dX_le`, `IsCutOn.abs_le`): integrate along a coordinate line from a point outside
the box. Thus factors of size `ρ⁻¹` or `ρ⁻²` (derivatives of a second cut-off living on the
doubled box) are harmless when they multiply `D_iφ` or `φ`, uniformly in `ρ`.

### References

* N. V. Krylov, *Lectures on Elliptic and Parabolic Equations in Sobolev Spaces*, GSM 96,
  §8.3 (localisation).
-/

@[expose] public section

namespace ReactionDiffusionLib.ParabolicOblique.Assembly

open Set ReactionDiffusionLib.Krylov

variable {d : ℕ}

/-- Mean value bound along the `j`-th coordinate line, from a point where `f` vanishes. -/
theorem abs_le_of_dX_line {f : ℝ × (Fin d → ℝ) → ℝ} (hf : Differentiable ℝ f) (j : Fin d)
    (z : ℝ × (Fin d → ℝ)) (a : ℝ) {B : ℝ} (hfa : f (z.1, Function.update z.2 j a) = 0)
    (hB : ∀ s ∈ uIcc (z.2 j) a, |dX f j (z.1, Function.update z.2 j s)| ≤ B) :
    |f z| ≤ B * |a - z.2 j| := by
  set g : ℝ → ℝ := fun s => f (z.1, Function.update z.2 j s)
  have hg : ∀ s, HasDerivAt g (dX f j (z.1, Function.update z.2 j s)) s := fun s => by
    have h := hasDerivAt_spaceLine ((z.1, Function.update z.2 j s) : ℝ × (Fin d → ℝ)) j
    simp only [Function.update_self, Function.update_idem] at h
    exact (hf _).hasFDerivAt.comp_hasDerivAt_of_eq s h (by simp)
  have hmv := Convex.norm_image_sub_le_of_norm_deriv_le (f := g) (s := uIcc (z.2 j) a)
    (fun s _ => (hg s).differentiableAt)
    (fun s hs => by rw [(hg s).deriv, Real.norm_eq_abs]; exact hB s hs)
    (convex_uIcc _ _)
    left_mem_uIcc right_mem_uIcc
  have hz : g (z.2 j) = f z := by simp [g]
  rw [hz, show g a = 0 from hfa, zero_sub, norm_neg, Real.norm_eq_abs, Real.norm_eq_abs] at hmv
  exact hmv

/-- A point at sup-distance `2ρ` from `y₀` along the `j`-th axis is outside the `ρ`-box. -/
theorem not_mem_closedBox_update {t₀ ρ : ℝ} (hρ : 0 < ρ) (y₀ : Fin d → ℝ) (j : Fin d)
    (z : ℝ × (Fin d → ℝ)) :
    ((z.1, Function.update z.2 j (y₀ j + 2 * ρ)) : ℝ × (Fin d → ℝ)) ∉ closedBox t₀ y₀ ρ := by
  intro h
  have h1 := (dist_le_pi_dist (Function.update z.2 j (y₀ j + 2 * ρ)) y₀ j).trans h.2
  rw [Function.update_self, Real.dist_eq] at h1
  rw [show y₀ j + 2 * ρ - y₀ j = 2 * ρ by ring, abs_of_pos (by linarith)] at h1
  linarith

theorem abs_update_sub_le {ρ : ℝ} (y₀ : Fin d → ℝ) (j : Fin d) (z : ℝ × (Fin d → ℝ))
    (hz : dist z.2 y₀ ≤ ρ) : |y₀ j + 2 * ρ - z.2 j| ≤ 3 * ρ := by
  have h1 := (dist_le_pi_dist z.2 y₀ j).trans hz
  rw [Real.dist_eq] at h1
  rw [abs_le] at h1 ⊢
  constructor <;> linarith

variable {S₀ : Set (ℝ × (Fin d → ℝ))} {c₀ Λ : ℝ} {φ : ℝ × (Fin d → ℝ) → ℝ}

theorem IsCutOn.eq_zero_of_not_mem (h : IsCutOn S₀ c₀ Λ φ) {z : ℝ × (Fin d → ℝ)}
    (hz : z ∉ S₀) : φ z = 0 := by
  have := (h.2 z).1
  rw [indicator_of_notMem hz, mul_zero] at this
  exact abs_nonpos_iff.1 this

theorem IsCutOn.dX_eq_zero_of_not_mem (h : IsCutOn S₀ c₀ Λ φ) (i : Fin d)
    {z : ℝ × (Fin d → ℝ)} (hz : z ∉ S₀) : dX φ i z = 0 := by
  have := (h.2 z).2.2.1 i
  rw [indicator_of_notMem hz, mul_zero] at this
  exact abs_nonpos_iff.1 this

/-- **Gradient smallness**: `|D_iφ| ≤ 3ρΛ` when `S₀ ⊆` the `ρ`-box. -/
theorem IsCutOn.abs_dX_le (h : IsCutOn S₀ c₀ Λ φ) (hΛ : 0 ≤ Λ) {t₀ ρ : ℝ} (hρ : 0 < ρ)
    {y₀ : Fin d → ℝ} (hS : S₀ ⊆ closedBox t₀ y₀ ρ) (i : Fin d) (z : ℝ × (Fin d → ℝ)) :
    |dX φ i z| ≤ 3 * ρ * Λ := by
  by_cases hz : z ∈ closedBox t₀ y₀ ρ
  · have hf : Differentiable ℝ (dX φ i) :=
      (h.1.differentiable_dX i).differentiable (by norm_num)
    have := abs_le_of_dX_line hf i z (y₀ i + 2 * ρ) (B := Λ)
      (h.dX_eq_zero_of_not_mem i fun hm => not_mem_closedBox_update hρ y₀ i z (hS hm))
      (fun s _ => ((h.2 _).2.2.2 i i).trans
        (mul_le_of_le_one_right hΛ (indicator_le_self' (fun _ _ => zero_le_one) _)))
    refine this.trans ?_
    rw [mul_comm (3 * ρ)]
    exact mul_le_mul_of_nonneg_left (abs_update_sub_le y₀ i z hz.2) hΛ
  · rw [h.dX_eq_zero_of_not_mem i fun hm => hz (hS hm), abs_zero]
    positivity

/-- **Size smallness**: `|φ| ≤ 9ρ²Λ` when `S₀ ⊆` the `ρ`-box (`d ≥ 1`). -/
theorem IsCutOn.abs_le (h : IsCutOn S₀ c₀ Λ φ) (hΛ : 0 ≤ Λ) {t₀ ρ : ℝ} (hρ : 0 < ρ)
    {y₀ : Fin d → ℝ} (hS : S₀ ⊆ closedBox t₀ y₀ ρ) (j : Fin d) (z : ℝ × (Fin d → ℝ)) :
    |φ z| ≤ 9 * ρ ^ 2 * Λ := by
  by_cases hz : z ∈ closedBox t₀ y₀ ρ
  · have hf : Differentiable ℝ φ := h.1.1.differentiable (by norm_num)
    have := abs_le_of_dX_line hf j z (y₀ j + 2 * ρ) (B := 3 * ρ * Λ)
      (h.eq_zero_of_not_mem fun hm => not_mem_closedBox_update hρ y₀ j z (hS hm))
      (fun s _ => h.abs_dX_le hΛ hρ hS j _)
    refine this.trans ?_
    calc 3 * ρ * Λ * |y₀ j + 2 * ρ - z.2 j| ≤ 3 * ρ * Λ * (3 * ρ) :=
          mul_le_mul_of_nonneg_left (abs_update_sub_le y₀ j z hz.2) (by positivity)
      _ = 9 * ρ ^ 2 * Λ := by ring
  · rw [h.eq_zero_of_not_mem fun hm => hz (hS hm), abs_zero]
    positivity

end ReactionDiffusionLib.ParabolicOblique.Assembly

end
