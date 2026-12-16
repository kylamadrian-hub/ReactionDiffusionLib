/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.ParabolicOblique.Internal.Assembly.Estimate.TransportFreezing
public import ReactionDiffusionLib.ParabolicOblique.Internal.Assembly.Estimate.BoxGeometry
public import ReactionDiffusionLib.ParabolicOblique.Internal.Assembly.Estimate.ShallowBoxChain
public import ReactionDiffusionLib.ParabolicOblique.Internal.Assembly.TheoremAssembly
public import ReactionDiffusionLib.ParabolicOblique.Internal.Assembly.FiniteTime
public import ReactionDiffusionLib.ParabolicOblique.Internal.Assembly.Estimate.LatticeFamily
public import ReactionDiffusionLib.ParabolicOblique.Internal.Assembly.Estimate.MarginPieces
public import ReactionDiffusionLib.ParabolicOblique.Internal.HalfSpaceOblique.OddExt
public import ReactionDiffusionLib.ParabolicOblique.Internal.BoundaryStraightening.W01pZeroMul

/-!
# The a-priori estimate from shallow boxes

The per-box chain of a shallow box and the a-priori estimate from raw and corrected bounds on
shallow boxes near the boundary.

Sections, in dependency order (each keeps its own docstring, `open`s and
`variable`s):

* The datum input of the shallow-box chain
* The forward input of the shallow-box chain
* The per-box chain of a shallow box, given the corrected flat piece bound
* The a-priori estimate from raw bounds on shallow boxes near the boundary
* The raw shallow-box bound from the per-box chain
* Localisation of a boundary piece at the scale of a margin box
* The raw shallow-box bound from the corrected flat piece bounds
* The estimate input `hest` from the corrected flat piece bounds

## References

* N. V. Krylov, *Lectures on Elliptic and Parabolic Equations in Sobolev Spaces*, Graduate
  Studies in Mathematics 96, AMS, 2008.
-/

/-!
## The datum input of the shallow-box chain

Boundary piece of the bounded-domain assembly: the input `hG` of `wCut_le_raw_of_chain` as a
single lemma.

* `gNormLam_ofReal_mul_of_abs_eq_one`: the componentwise `G`-norm is unchanged by a constant
  factor `s` with `|s| = 1`.
* `gNormH_datum_straight_le`: the `G`-norm of the flattened and straightened datum
  `s (φ g) ∘ Ψ ∘ Φ̃` is at most `Q c₀ gLoc(1_S g)` for `λ ≥ (Λ / c₀)²`, with
  `Q = (L_Φ^d)^{1/p} (1 + d M_Φ + d H_Φ) (L_Ψ^d)^{1/p} (1 + d M_Ψ) (d + 1) (d + 2)`, which depends
  only on the chart and on the constants of the straightening family (not on `c₀`, `Λ`, `λ`).

### References

* N. V. Krylov, *Lectures on Elliptic and Parabolic Equations in Sobolev Spaces*, GSM 96,
  §§8.3–8.5 (localisation and flattening of the boundary).
-/

@[expose] public section

namespace ReactionDiffusionLib.ParabolicOblique.Assembly

open MeasureTheory Filter Topology Set Metric ReactionDiffusionLib.Krylov
  ReactionDiffusionLib.ParabolicOblique.ChangeOfVariables
  ReactionDiffusionLib.ParabolicOblique.HalfSpaceNeumann
open scoped ENNReal NNReal

variable {d : ℕ}

/-- The componentwise `G`-norm is unchanged by a constant factor of modulus one. -/
theorem gNormLam_ofReal_mul_of_abs_eq_one {p : ℝ≥0∞} {Q : Set (ℝ × (Fin d → ℝ))} {lam : ℝ}
    {s : ℝ} (hs : |s| = 1) (g gt : ℝ × (Fin d → ℝ) → ℂ) (gx : Fin d → ℝ × (Fin d → ℝ) → ℂ) :
    gNormLam p Q lam (fun z => (s : ℂ) * g z) (fun z => (s : ℂ) * gt z)
        (fun i z => (s : ℂ) * gx i z) = gNormLam p Q lam g gt gx := by
  have key : ∀ f : ℝ × (Fin d → ℝ) → ℂ,
      eLpNorm (fun z => (s : ℂ) * f z) p (volume.restrict Q) = eLpNorm f p (volume.restrict Q) := by
    intro f
    change eLpNorm ((s : ℂ) • f) p (volume.restrict Q) = _
    have h1 : ‖(s : ℂ)‖ₑ = 1 := by
      rw [← ofReal_norm, Complex.norm_real, Real.norm_eq_abs, hs, ENNReal.ofReal_one]
    rw [eLpNorm_const_smul, h1, one_mul]
  unfold gNormLam
  simp only [key]

/-- **The input `hG` of the shallow-box chain.** For `g ∈ G(Ω_T)`, a cut-off `φ` on `S₀ ⊆ S`
(`S` measurable, `S₀` over `W`), `|s| = 1`, the flattening chart `Ψ` and a sign-preserving
straightening family `Φ`: for `λ ≥ 1` and `λ ≥ (Λ / c₀)²`, the `G`-norm of the datum
`s (φ g) ∘ Ψ ∘ Φ` on the half-space cylinder is at most `Q c₀ gLoc(1_S g)`. -/
theorem gNormH_datum_straight_le {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp : p ≠ ∞) {k : Fin d}
    {Ω W : Set (EuclideanSpace ℝ (Fin d))} (hΩ : IsOpen Ω) {T : WithBot ℝ}
    {g gt : ℝ × (Fin d → ℝ) → ℂ} {gx : Fin d → ℝ × (Fin d → ℝ) → ℂ}
    (hg : IsLiftClassG p (parabolicCyl Ω T) g gt gx)
    {Ψ : (Fin d → ℝ) → Fin d → ℝ} {DΨ : (Fin d → ℝ) → (Fin d → ℝ) →L[ℝ] (Fin d → ℝ)}
    {KΨ LΨ : ℝ≥0} {MΨ : ℝ} (hΨ : ∀ y, HasFDerivAt Ψ (DΨ y) y) (hDΨ : LipschitzWith KΨ DΨ)
    (hM : ∀ y, ‖DΨ y‖ ≤ MΨ) (hanti : AntilipschitzWith LΨ Ψ) {y₀ : Fin d → ℝ} {r : ℝ}
    (hr : 0 < r) (hflat : ∀ y ∈ ball y₀ r, WithLp.toLp 2 (Ψ y) ∈ Ω ↔ 0 < y k)
    (hWsub : ∀ y, WithLp.toLp 2 (Ψ y) ∈ W → y ∈ ball y₀ (r / 4))
    {S₀ S : Set (ℝ × (Fin d → ℝ))} (hS : S₀ ⊆ S) (hSm : MeasurableSet S) {c₀ Λ : ℝ}
    (hc₀ : 0 < c₀) (hΛ : 0 ≤ Λ) {φ : ℝ × (Fin d → ℝ) → ℝ} (hφ : IsCutOn S₀ c₀ Λ φ)
    (hSW : ∀ z ∈ S₀, WithLp.toLp 2 z.2 ∈ W) {s : ℝ} (hs : s = 1 ∨ s = -1)
    {Φ Φt : ℝ → (Fin d → ℝ) → Fin d → ℝ}
    {DΦ : ℝ → (Fin d → ℝ) → (Fin d → ℝ) →L[ℝ] (Fin d → ℝ)} {K L : ℝ≥0} {M H : ℝ}
    (hfam : IsC11Family Φ DΦ Φt K L M H) (hΦk : ∀ t x, 0 < Φ t x k ↔ 0 < x k) {lam : ℝ}
    (hlam : 1 ≤ lam) (hlamΛ : (Λ / c₀) ^ 2 ≤ lam) :
    gNormH p (neumannCyl k T) lam
        (fun z => (fun z => (s : ℂ) * ((φ (spaceMap Ψ z) : ℂ) * g (spaceMap Ψ z)))
          (timeMap Φ z))
        (chainDTT (fun z => (s : ℂ) * ((dT φ (spaceMap Ψ z) : ℂ) * g (spaceMap Ψ z) +
            (φ (spaceMap Ψ z) : ℂ) * gt (spaceMap Ψ z)))
          (chainDX (fun i z => (s : ℂ) * ((dX φ i z : ℂ) * g z + (φ z : ℂ) * gx i z)) Ψ DΨ)
          Φ Φt)
        (chainDXT
          (chainDX (fun i z => (s : ℂ) * ((dX φ i z : ℂ) * g z + (φ z : ℂ) * gx i z)) Ψ DΨ)
          Φ DΦ) ≤
      ((((L ^ (d : ℝ)) ^ (1 / p).toReal * (1 + d * M.toNNReal + d * H.toNNReal)) *
          ((LΨ ^ (d : ℝ)) ^ (1 / p).toReal * (1 + d * MΨ.toNNReal)) * (d + 1) * (d + 2) :
          ℝ≥0) : ℝ≥0∞) * ENNReal.ofReal c₀ *
        gLoc p (parabolicCyl Ω T) lam (S.indicator 1) g gt gx := by
  set q := (1 / p).toReal with hq
  have hq0 : 0 ≤ q := ENNReal.toReal_nonneg
  have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  -- the flat datum and its straightening are in `G`
  have hF := isLiftClassG_datum_flat hp1 hp hΩ hg hΨ hDΨ hM hanti hr hflat hWsub hc₀.le hΛ hφ
    hSW s
  have hFS := IsLiftClassG.comp_timeMap_neumannCyl hp1 hp hF hfam hΦk
  -- the product `φ g` on `Ω_T`
  set B := max c₀ Λ
  have hI : ∀ z, S₀.indicator (1 : ℝ × (Fin d → ℝ) → ℝ) z ≤ 1 := fun z =>
    indicator_le_self' (fun _ _ => zero_le_one) z
  have hle : ∀ {a : ℝ}, 0 ≤ a → a ≤ B → ∀ z, a * S₀.indicator 1 z ≤ B := fun ha haB z =>
    (mul_le_of_le_one_right ha (hI z)).trans haB
  have hP := isLiftClassG_ofReal_mul hp1 hp hg (hφ.1.1.of_le (by norm_num)) (B := B)
    (fun z => ((hφ.2 z).1).trans (hle hc₀.le (le_max_left _ _) z))
    (fun z => ((hφ.2 z).2.1).trans (hle hΛ (le_max_right _ _) z))
    (fun i z => ((hφ.2 z).2.2.1 i).trans (hle hΛ (le_max_right _ _) z))
  -- (2) the straightening
  have h2 := gNormLam_chainT_le hp1 hp (measurableSet_neumannCyl k T)
    hF.1.aestronglyMeasurable hF.2.1.aestronglyMeasurable
    (fun i => (hF.2.2.1 i).aestronglyMeasurable) hfam hlam
  rw [preimage_timeMap_neumannCyl hΦk] at h2
  -- (3) the flattening
  have hsupp : ∀ t y, r / 4 ≤ dist y y₀ →
      (s : ℂ) * ((φ (t, Ψ y) : ℂ) * g (t, Ψ y)) = 0 ∧
        (s : ℂ) * ((dT φ (t, Ψ y) : ℂ) * g (t, Ψ y) + (φ (t, Ψ y) : ℂ) * gt (t, Ψ y)) = 0 ∧
        ∀ i, (s : ℂ) * ((dX φ i (t, Ψ y) : ℂ) * g (t, Ψ y) +
          (φ (t, Ψ y) : ℂ) * gx i (t, Ψ y)) = 0 := by
    intro t y hy
    have hyW : WithLp.toLp 2 (Ψ y) ∉ W := fun h => by
      have := mem_ball.1 (hWsub y h)
      linarith
    have hzS : ((t, Ψ y) : ℝ × (Fin d → ℝ)) ∉ S₀ := fun h => hyW (hSW _ h)
    obtain ⟨h0, ht, hx, -⟩ := hφ.2 (t, Ψ y)
    rw [eq_zero_of_abs_le_indicator h0 hzS, eq_zero_of_abs_le_indicator ht hzS]
    refine ⟨by simp, by simp, fun i => ?_⟩
    rw [eq_zero_of_abs_le_indicator (hx i) hzS]
    simp
  have h3 := gNormLam_datum_flat_le hp1 hp hΩ (T := T)
    (g := fun z => (s : ℂ) * ((φ z : ℂ) * g z))
    (gt := fun z => (s : ℂ) * ((dT φ z : ℂ) * g z + (φ z : ℂ) * gt z))
    (gx := fun i z => (s : ℂ) * ((dX φ i z : ℂ) * g z + (φ z : ℂ) * gx i z))
    (hP.1.aestronglyMeasurable.const_mul _) (hP.2.1.aestronglyMeasurable.const_mul _)
    (fun i => (hP.2.2.1 i).aestronglyMeasurable.const_mul _)
    hΨ hDΨ hM hanti hflat hsupp hlam
  -- (4) the sign
  have hs1 : |s| = 1 := by rcases hs with rfl | rfl <;> simp
  have h4 := gNormLam_ofReal_mul_of_abs_eq_one (p := p) (Q := parabolicCyl Ω T) (lam := lam) hs1
    (fun z => (φ z : ℂ) * g z) (fun z => (dT φ z : ℂ) * g z + (φ z : ℂ) * gt z)
    (fun i z => (dX φ i z : ℂ) * g z + (φ z : ℂ) * gx i z)
  -- (5) componentwise to `gNormH`, (6) localisation
  have h5 := gNormLam_le_gNormH (p := p) (Ω := parabolicCyl Ω T) (lam := lam)
    (fun z => (φ z : ℂ) * g z) (fun z => (dT φ z : ℂ) * g z + (φ z : ℂ) * gt z)
    (fun i => (hP.2.2.1 i).aestronglyMeasurable)
  have h6 := gNormH_cut_mul_le_gLoc hp1 (Q := parabolicCyl Ω T) (gt := gt) hSm hlam
    hg.1.aestronglyMeasurable
    (fun i => (hg.2.2.1 i).aestronglyMeasurable) hc₀.le hΛ (hφ.mono_set hS hc₀.le hΛ)
  -- (7) `λ ≥ (Λ / c₀)²`
  have h7 : ENNReal.ofReal (c₀ + (d + 1) * Λ * (Real.sqrt lam)⁻¹) ≤
      ENNReal.ofReal (d + 2) * ENNReal.ofReal c₀ := by
    rw [← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ((add_mul_inv_sqrt_le_of_sq_le hc₀ hΛ
      (by positivity) hlamΛ).trans (le_of_eq ?_))
    ring
  rw [h4] at h3
  -- (1) `gNormH ≤ gNormLam` on the half-space cylinder
  refine (gNormH_le_gNormLam hp1 _ _ fun i => (hFS.2.2.1 i).aestronglyMeasurable).trans
    (h2.trans ?_)
  calc _ ≤ ((L : ℝ≥0∞) ^ (d : ℝ)) ^ q * (1 + d * (M.toNNReal : ℝ≥0∞) + d * (H.toNNReal : ℝ≥0∞)) *
        (((LΨ : ℝ≥0∞) ^ (d : ℝ)) ^ q *
          (1 + d * (MΨ.toNNReal : ℝ≥0∞) + d * ((0 : ℝ).toNNReal : ℝ≥0∞)) *
          (((d : ℝ≥0∞) + 1) * (ENNReal.ofReal (d + 2) * ENNReal.ofReal c₀ *
            gLoc p (parabolicCyl Ω T) lam (S.indicator 1) g gt gx))) := by
        gcongr
        refine h3.trans ?_
        gcongr
        exact h5.trans (by gcongr; exact h6.trans (by gcongr))
    _ = _ := by
        rw [show ((d : ℝ) + 2) = ((d + 2 : ℕ) : ℝ) by push_cast; ring, ENNReal.ofReal_natCast]
        simp only [ENNReal.coe_mul, ENNReal.coe_add, ENNReal.coe_one, ENNReal.coe_natCast,
          ENNReal.coe_rpow_of_nonneg _ hq0, ENNReal.coe_rpow_of_nonneg _ hd0,
          Real.toNNReal_zero, ENNReal.coe_zero, mul_zero, add_zero]
        push_cast
        ring

end ReactionDiffusionLib.ParabolicOblique.Assembly

end

/-!
## The forward input of the shallow-box chain

Boundary piece of the bounded-domain assembly, step (b) of the shallow core: the input `hW` of
`wCut_le_raw_of_chain` as a single lemma.

* `wNormLam_forward_le` (input `hW`): for the margin cut-off `χ` on the doubled box `S`, the
  straightened flat transport `w̃ = (χ u)~ ∘ Φ̃` satisfies
  `‖w̃‖_{W,λ} ≤ C(Φ̃) C(Ψ) (d+1)² (c wLoc(1_S u) + 2Λ(d+1)² lowLoc(1_S u))`
  (straightening `wNormLam_comp_le_neumannCyl`, flattening `wNormLam_cut_flat_le`,
  `wNormLam_le_wNormH`, Leibniz `wCut_le_loc`);
* `le_coe_mul_add_of_le`: such a bound in the shape `W̃ ≤ R (wLoc + lowLoc)` with `R : ℝ≥0`.

### References

* N. V. Krylov, *Lectures on Elliptic and Parabolic Equations in Sobolev Spaces*, GSM 96,
  §§8.3–8.5 (localisation, flattening of the boundary).
-/

@[expose] public section

namespace ReactionDiffusionLib.ParabolicOblique.Assembly

open MeasureTheory Filter Topology Set Metric ReactionDiffusionLib.Krylov
  ReactionDiffusionLib.ParabolicOblique.ChangeOfVariables
  ReactionDiffusionLib.ParabolicOblique.BoundaryStraightening
  ReactionDiffusionLib.ParabolicOblique.HalfSpaceNeumann
open scoped ENNReal NNReal

variable {d : ℕ}

/-- **The forward bound of the margin function** (input `hW` of `wCut_le_raw_of_chain`).
`hF` is the `W^{1,2}_p(Q_T)` membership of the flat transport (a conjunct of the chart data,
`Flatten.IsFlatTransport`). -/
theorem wNormLam_forward_le {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp : p ≠ ∞)
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : IsOpen Ω) {k : Fin d}
    {Ψ : (Fin d → ℝ) → Fin d → ℝ} {DΨ : (Fin d → ℝ) → (Fin d → ℝ) →L[ℝ] (Fin d → ℝ)}
    {KΨ LΨ : ℝ≥0} {MΨ : ℝ} (hΨ : ∀ y, HasFDerivAt Ψ (DΨ y) y) (hDΨ : LipschitzWith KΨ DΨ)
    (hMΨ : ∀ y, ‖DΨ y‖ ≤ MΨ) (hanti : AntilipschitzWith LΨ Ψ) {y₀ : Fin d → ℝ} {r : ℝ}
    (hflat : ∀ y ∈ ball y₀ r, WithLp.toLp 2 (Ψ y) ∈ Ω ↔ 0 < y k) {T : WithBot ℝ}
    {u ut : ℝ × (Fin d → ℝ) → ℂ} {ux : Fin d → ℝ × (Fin d → ℝ) → ℂ}
    {uxx : Fin d → Fin d → ℝ × (Fin d → ℝ) → ℂ}
    (hu : IsW12pSobolev p (parabolicCyl Ω T) u ut ux uxx) {S : Set (ℝ × (Fin d → ℝ))}
    (hS : MeasurableSet S) {c Λ ρ t₀ : ℝ} {x₀ : Fin d → ℝ} {χ : ℝ × (Fin d → ℝ) → ℝ}
    (hΛ : 0 ≤ Λ) (hχ : IsCutOn S c Λ χ) (hSb : ∀ z ∈ S, |z.1 - t₀| ≤ ρ ∧ dist z.2 x₀ ≤ ρ)
    {Φ Φt : ℝ → (Fin d → ℝ) → Fin d → ℝ}
    {DΦ : ℝ → (Fin d → ℝ) → (Fin d → ℝ) →L[ℝ] (Fin d → ℝ)} {K L : ℝ≥0} {M H : ℝ}
    (hfam : IsC11Family Φ DΦ Φt K L M H) (hΦk : ∀ t x, 0 < Φ t x k ↔ 0 < x k)
    (hF : IsW12pSobolev p (neumannCyl k T)
        (Flatten.cut k y₀ r fun z => u (spaceMap Ψ z) * χ (spaceMap Ψ z))
        (Flatten.cut k y₀ r (chainDT (fun z => ut z * χ z + u z * dT χ z) Ψ))
        (fun i => Flatten.cut k y₀ r (chainDX (fun i z => ux i z * χ z + u z * dX χ i z) Ψ DΨ i))
        (fun i j => Flatten.cut k y₀ r (chainDXX (fun i z => ux i z * χ z + u z * dX χ i z)
          (fun i j z => uxx i j z * χ z + ux i z * dX χ j z + (ux j z * dX χ i z +
            u z * dXX χ i j z)) Ψ DΨ i j)))
    {lam : ℝ} (hlam : 1 ≤ lam) :
    wNormLam p (neumannCyl k T) lam
        (fun z => Flatten.cut k y₀ r (fun z => u (spaceMap Ψ z) * χ (spaceMap Ψ z))
          (timeMap Φ z))
        (chainDTT (Flatten.cut k y₀ r (chainDT (fun z => ut z * χ z + u z * dT χ z) Ψ))
          (fun i => Flatten.cut k y₀ r
            (chainDX (fun i z => ux i z * χ z + u z * dX χ i z) Ψ DΨ i)) Φ Φt)
        (chainDXT (fun i => Flatten.cut k y₀ r
            (chainDX (fun i z => ux i z * χ z + u z * dX χ i z) Ψ DΨ i)) Φ DΦ)
        (chainDXXT (fun i => Flatten.cut k y₀ r
            (chainDX (fun i z => ux i z * χ z + u z * dX χ i z) Ψ DΨ i))
          (fun i j => Flatten.cut k y₀ r (chainDXX (fun i z => ux i z * χ z + u z * dX χ i z)
            (fun i j z => uxx i j z * χ z + ux i z * dX χ j z + (ux j z * dX χ i z +
              u z * dXX χ i j z)) Ψ DΨ i j)) Φ DΦ) ≤
      wConst d p K L M H * (wConst d p KΨ LΨ MΨ 0 * (((d : ℝ≥0∞) + 1) ^ 2 *
        (ENNReal.ofReal c * wLoc p (parabolicCyl Ω T) lam (S.indicator 1) u ut ux uxx +
          ENNReal.ofReal (2 * Λ * ((d : ℝ) + 1) ^ 2) *
            lowLoc p (parabolicCyl Ω T) lam (S.indicator 1) u ux))) := by
  obtain ⟨l0, l1, l2, l3⟩ := isLoc_of_isCutOn hχ hSb
  have hχu := Ch04d.isW12pSobolev_mul_loc hp1 le_rfl hp hu hχ.1 l0 l1 l2 l3
  refine (wNormLam_comp_le_neumannCyl hp1 hp hF hfam hΦk hlam).trans ?_
  gcongr
  refine (wNormLam_cut_flat_le hp1 hp hΩ hΨ hDΨ hMΨ hanti hflat hχu hlam).trans ?_
  gcongr
  refine (wNormLam_le_wNormH _ _ (fun i => (hχu.2.2.1 i).aestronglyMeasurable)
    (fun i j => (hχu.2.2.2.1 i j).aestronglyMeasurable)).trans ?_
  gcongr
  exact wCut_le_loc hp1 lam hS hΛ hχ hu.1.aestronglyMeasurable
    hu.2.1.aestronglyMeasurable (fun i => (hu.2.2.1 i).aestronglyMeasurable)
    (fun i j => (hu.2.2.2.1 i j).aestronglyMeasurable)

/-- **The shape `W̃ ≤ R (wLoc + lowLoc)`** of the forward bound: for finite factors
`A₁, A₂, A₃`, `W̃ ≤ A₁ (A₂ (A₃ (c⁺ x + e⁺ y)))` gives `W̃ ≤ R (x + y)` with
`R = (A₁ A₂ A₃)^{ℝ≥0} max(c⁺, e⁺)`. -/
theorem le_coe_mul_add_of_le {Wn x y A₁ A₂ A₃ : ℝ≥0∞} {c e : ℝ} (h₁ : A₁ ≠ ∞) (h₂ : A₂ ≠ ∞)
    (h₃ : A₃ ≠ ∞)
    (h : Wn ≤ A₁ * (A₂ * (A₃ * (ENNReal.ofReal c * x + ENNReal.ofReal e * y)))) :
    Wn ≤ (((A₁ * A₂ * A₃).toNNReal * max c.toNNReal e.toNNReal : ℝ≥0) : ℝ≥0∞) * (x + y) := by
  refine h.trans ?_
  rw [ENNReal.coe_mul, ENNReal.coe_toNNReal (by finiteness), ← mul_assoc, ← mul_assoc,
    mul_assoc _ _ (x + y), mul_add]
  have hc : ENNReal.ofReal c ≤ ((max c.toNNReal e.toNNReal : ℝ≥0) : ℝ≥0∞) :=
    ENNReal.coe_le_coe.2 (le_max_left _ _)
  have he : ENNReal.ofReal e ≤ ((max c.toNNReal e.toNNReal : ℝ≥0) : ℝ≥0∞) :=
    ENNReal.coe_le_coe.2 (le_max_right _ _)
  rw [← mul_add]
  gcongr
  rw [mul_add]
  gcongr

end ReactionDiffusionLib.ParabolicOblique.Assembly

end

/-!
## The per-box chain of a shallow box, given the corrected flat piece bound

Boundary piece of the bounded-domain assembly. For one shallow box, the five inputs `h1`, `hY`,
`hG`, `hW`, `ha` of `wCut_le_raw_of_chain` (equivalently, the box-level conclusion of the
hypothesis of `shallowRawBound_of_chain`) are derived from the chart data, the cut-offs and the
coefficient hypotheses; the only remaining input is the corrected flat piece bound `h2`
(the conclusion of `flat_piece_corr_le_fam`, instantiated with `Cop = P`,
`Lu = c₀ opLoc + Λ₁ lowLoc`, `E' = 0`; its operator input `hop` is then
`eLpNorm_flat_straight_operator_le_coe`, so `hY` holds by definition).

* `shallowBox_chain_of_corr`.

### References

* N. V. Krylov, *Lectures on Elliptic and Parabolic Equations in Sobolev Spaces*, GSM 96,
  §§8.3–8.5 (localisation and flattening of the boundary).
-/

@[expose] public section

namespace ReactionDiffusionLib.ParabolicOblique.Assembly

open MeasureTheory Filter Topology Set Metric ReactionDiffusionLib.Krylov
  ReactionDiffusionLib.ParabolicOblique.ChangeOfVariables
  ReactionDiffusionLib.ParabolicOblique.BoundaryStraightening
  ReactionDiffusionLib.ParabolicOblique.HalfSpaceNeumann
  ReactionDiffusionLib.ParabolicOblique.Flatten
open scoped ENNReal NNReal

variable {d : ℕ}

/-- **The per-box chain from the corrected flat piece bound.** With the flattening data
`(Ψ, Φ)` of `Ω` over `W`, a sign-preserving straightening family `Φs`, a cut-off `φ` on
`S₀ ⊆ S` (`S₀` in the box of radius `ρ`, `S` in the box of radius `2ρ`, `S` over `W`), a
margin cut-off `χ` on `S`, the flat transports `hv` (of `φ u`) and `hF` (of `χ u`), and the
corrected flat piece bound `h2`, the box-level conclusion of the hypothesis of
`shallowRawBound_of_chain` holds with
`K₁ = C(Φ)`, `P = (L_s^d)^{1/p} (L_Ψ^d)^{1/p}`, `Λ₁ = Λ (1 + 3 d² κ⁻¹ + d K_b)`,
`Q` of `gNormH_datum_straight_le`, `a₁ = x⁺` and `R₁` of `le_coe_mul_add_of_le`. -/
theorem shallowBox_chain_of_corr {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp : p ≠ ∞)
    {Ω W : Set (EuclideanSpace ℝ (Fin d))} (hΩ : IsOpen Ω) (hWo : IsOpen W) {k : Fin d}
    {Ψ : (Fin d → ℝ) → Fin d → ℝ} {DΨ : (Fin d → ℝ) → (Fin d → ℝ) →L[ℝ] (Fin d → ℝ)}
    {KΨ LΨ : ℝ≥0} {MΨ : ℝ} (hΨ : ∀ y, HasFDerivAt Ψ (DΨ y) y) (hDΨ : LipschitzWith KΨ DΨ)
    (hMΨ : ∀ y, ‖DΨ y‖ ≤ MΨ) (hantiΨ : AntilipschitzWith LΨ Ψ)
    {Φ : (Fin d → ℝ) → Fin d → ℝ} {DΦ : (Fin d → ℝ) → (Fin d → ℝ) →L[ℝ] (Fin d → ℝ)}
    {KΦ LΦ : ℝ≥0} {MΦ : ℝ} (hΦ : ∀ x, HasFDerivAt Φ (DΦ x) x) (hDΦ : LipschitzWith KΦ DΦ)
    (hMΦ : ∀ x, ‖DΦ x‖ ≤ MΦ) (hantiΦ : AntilipschitzWith LΦ Φ) {y₀ : Fin d → ℝ} {r : ℝ}
    (hr : 0 < r) (hflat : ∀ y ∈ ball y₀ r, WithLp.toLp 2 (Ψ y) ∈ Ω ↔ 0 < y k)
    (hWsub : ∀ y, WithLp.toLp 2 (Ψ y) ∈ W → y ∈ ball y₀ (r / 4))
    (hΨΦ : ∀ x ∈ W, Ψ (Φ (WithLp.ofLp x)) = WithLp.ofLp x)
    {Φs Φst : ℝ → (Fin d → ℝ) → Fin d → ℝ}
    {DΦs : ℝ → (Fin d → ℝ) → (Fin d → ℝ) →L[ℝ] (Fin d → ℝ)} {Ks Ls : ℝ≥0} {Ms Hs : ℝ}
    (hfam : IsC11Family Φs DΦs Φst Ks Ls Ms Hs) (hΦk : ∀ t x, 0 < Φs t x k ↔ 0 < x k)
    {a : ℝ × (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ}
    {b : Fin d → ℝ × (Fin d → ℝ) → ℝ} {c : ℝ × (Fin d → ℝ) → ℝ} {κ Kb : ℝ}
    {ρ t₀ : ℝ} {x₀ : Fin d → ℝ} {S₀ S : Set (ℝ × (Fin d → ℝ))} (hS : S₀ ⊆ S)
    (hSm : MeasurableSet S) (hS₀b : ∀ z ∈ S₀, |z.1 - t₀| ≤ ρ ∧ dist z.2 x₀ ≤ ρ)
    (hSb : ∀ z ∈ S, |z.1 - t₀| ≤ 2 * ρ ∧ dist z.2 x₀ ≤ 2 * ρ)
    (hSW : ∀ z ∈ S, WithLp.toLp 2 z.2 ∈ W)
    {c₀ Λ : ℝ} (hc₀ : 0 < c₀) (hΛ : 0 ≤ Λ) {φ : ℝ × (Fin d → ℝ) → ℝ}
    (hφ : IsCutOnT S₀ c₀ Λ φ) {cχ Λχ : ℝ} (hΛχ : 0 ≤ Λχ) {χ : ℝ × (Fin d → ℝ) → ℝ}
    (hχ : IsCutOn S cχ Λχ χ) {T : WithBot ℝ} {lam : ℝ} (hlam : 1 ≤ lam)
    (hlamΛ : (Λ / c₀) ^ 2 ≤ lam)
    {u ut : ℝ × (Fin d → ℝ) → ℂ} {ux : Fin d → ℝ × (Fin d → ℝ) → ℂ}
    {uxx : Fin d → Fin d → ℝ × (Fin d → ℝ) → ℂ}
    (hu : IsW12pSobolev p (parabolicCyl Ω T) u ut ux uxx)
    {g gt : ℝ × (Fin d → ℝ) → ℂ} {gx : Fin d → ℝ × (Fin d → ℝ) → ℂ}
    (hg : IsLiftClassG p (parabolicCyl Ω T) g gt gx) {s : ℝ} (hs : s = 1 ∨ s = -1)
    (hv : IsW12pSobolev p (neumannCyl k T)
        (cut k y₀ r fun z => u (spaceMap Ψ z) * φ (spaceMap Ψ z))
        (cut k y₀ r (chainDT (fun z => ut z * φ z + u z * dT φ z) Ψ))
        (fun i => cut k y₀ r (chainDX (fun i z => ux i z * φ z + u z * dX φ i z) Ψ DΨ i))
        (fun i j => cut k y₀ r (chainDXX (fun i z => ux i z * φ z + u z * dX φ i z)
          (fun i j z => uxx i j z * φ z + ux i z * dX φ j z + (ux j z * dX φ i z +
            u z * dXX φ i j z)) Ψ DΨ i j)))
    (hF : IsW12pSobolev p (neumannCyl k T)
        (cut k y₀ r fun z => u (spaceMap Ψ z) * χ (spaceMap Ψ z))
        (cut k y₀ r (chainDT (fun z => ut z * χ z + u z * dT χ z) Ψ))
        (fun i => cut k y₀ r (chainDX (fun i z => ux i z * χ z + u z * dX χ i z) Ψ DΨ i))
        (fun i j => cut k y₀ r (chainDXX (fun i z => ux i z * χ z + u z * dX χ i z)
          (fun i j z => uxx i j z * χ z + ux i z * dX χ j z + (ux j z * dX χ i z +
            u z * dXX χ i j z)) Ψ DΨ i j)))
    {C N Cf b₁ k₁ m₁ : ℝ≥0} {x : ℝ} (hx : 0 ≤ x)
    (h2 : wNormLam p (neumannCyl k T) lam
        (cut k y₀ r fun z => u (spaceMap Ψ z) * φ (spaceMap Ψ z))
        (cut k y₀ r (chainDT (fun z => ut z * φ z + u z * dT φ z) Ψ))
        (fun i => cut k y₀ r (chainDX (fun i z => ux i z * φ z + u z * dX φ i z) Ψ DΨ i))
        (fun i j => cut k y₀ r (chainDXX (fun i z => ux i z * φ z + u z * dX φ i z)
          (fun i j z => uxx i j z * φ z + ux i z * dX φ j z + (ux j z * dX φ i z +
            u z * dXX φ i j z)) Ψ DΨ i j)) ≤
      2 * C * (Cf * N * Cf *
        ((((Ls ^ (d : ℝ)) ^ (1 / p).toReal * (LΨ ^ (d : ℝ)) ^ (1 / p).toReal : ℝ≥0) : ℝ≥0∞) *
            (ENNReal.ofReal c₀ *
                opLoc p (parabolicCyl Ω T) lam a b c (S.indicator 1) u ut ux uxx +
              ((Λ * (1 + 3 * (d : ℝ) ^ 2 * κ⁻¹ + d * Kb)).toNNReal : ℝ≥0∞) *
                lowLoc p (parabolicCyl Ω T) lam (S.indicator 1) u ux) + 0 +
          b₁ * gNormH p (neumannCyl k T) lam
            (fun z => (fun z => (s : ℂ) * ((φ (spaceMap Ψ z) : ℂ) * g (spaceMap Ψ z)))
              (timeMap Φs z))
            (chainDTT (fun z => (s : ℂ) * ((dT φ (spaceMap Ψ z) : ℂ) * g (spaceMap Ψ z) +
                (φ (spaceMap Ψ z) : ℂ) * gt (spaceMap Ψ z)))
              (chainDX (fun i z => (s : ℂ) * ((dX φ i z : ℂ) * g z + (φ z : ℂ) * gx i z))
                Ψ DΨ) Φs Φst)
            (chainDXT
              (chainDX (fun i z => (s : ℂ) * ((dX φ i z : ℂ) * g z + (φ z : ℂ) * gx i z))
                Ψ DΨ) Φs DΦs)) +
        Cf * ((N * k₁ + 1) * (ENNReal.ofReal (x / Real.sqrt lam) * (m₁ *
          wNormLam p (neumannCyl k T) lam
            (fun z => cut k y₀ r (fun z => u (spaceMap Ψ z) * χ (spaceMap Ψ z)) (timeMap Φs z))
            (chainDTT (cut k y₀ r (chainDT (fun z => ut z * χ z + u z * dT χ z) Ψ))
              (fun i => cut k y₀ r
                (chainDX (fun i z => ux i z * χ z + u z * dX χ i z) Ψ DΨ i)) Φs Φst)
            (chainDXT (fun i => cut k y₀ r
                (chainDX (fun i z => ux i z * χ z + u z * dX χ i z) Ψ DΨ i)) Φs DΦs)
            (chainDXXT (fun i => cut k y₀ r
                (chainDX (fun i z => ux i z * χ z + u z * dX χ i z) Ψ DΨ i))
              (fun i j => cut k y₀ r (chainDXX (fun i z => ux i z * χ z + u z * dX χ i z)
                (fun i j z => uxx i j z * χ z + ux i z * dX χ j z + (ux j z * dX χ i z +
                  u z * dXX χ i j z)) Ψ DΨ i j)) Φs DΦs)))))) :
    ∃ X Y G Wn a' : ℝ≥0∞,
      wCut p (parabolicCyl Ω T) lam φ u ut ux uxx ≤
          ((wConst d p KΦ LΦ MΦ 0).toNNReal : ℝ≥0∞) * X ∧
        X ≤ 2 * C * (Cf * N * Cf * (Y + b₁ * G) + Cf * ((N * k₁ + 1) * (a' * (m₁ * Wn)))) ∧
        a' ≤ (x.toNNReal : ℝ≥0∞) * ENNReal.ofReal (Real.sqrt lam)⁻¹ ∧
        Y ≤ (((Ls ^ (d : ℝ)) ^ (1 / p).toReal * (LΨ ^ (d : ℝ)) ^ (1 / p).toReal : ℝ≥0) :
              ℝ≥0∞) *
            (ENNReal.ofReal c₀ *
                opLoc p (parabolicCyl Ω T) lam a b c (S.indicator 1) u ut ux uxx +
              ((Λ * (1 + 3 * (d : ℝ) ^ 2 * κ⁻¹ + d * Kb)).toNNReal : ℝ≥0∞) *
                lowLoc p (parabolicCyl Ω T) lam (S.indicator 1) u ux) ∧
        G ≤ ((((Ls ^ (d : ℝ)) ^ (1 / p).toReal * (1 + d * Ms.toNNReal + d * Hs.toNNReal)) *
              ((LΨ ^ (d : ℝ)) ^ (1 / p).toReal * (1 + d * MΨ.toNNReal)) * (d + 1) * (d + 2) :
              ℝ≥0) : ℝ≥0∞) * ENNReal.ofReal c₀ *
            gLoc p (parabolicCyl Ω T) lam (S.indicator 1) g gt gx ∧
        Wn ≤ (((wConst d p Ks Ls Ms Hs * wConst d p KΨ LΨ MΨ 0 * ((d : ℝ≥0∞) + 1) ^ 2).toNNReal *
              max cχ.toNNReal (2 * Λχ * ((d : ℝ) + 1) ^ 2).toNNReal : ℝ≥0) : ℝ≥0∞) *
            (wLoc p (parabolicCyl Ω T) lam (S.indicator 1) u ut ux uxx +
              lowLoc p (parabolicCyl Ω T) lam (S.indicator 1) u ux) := by
  have hS₀W : ∀ z ∈ S₀, WithLp.toLp 2 z.2 ∈ W := fun z hz => hSW z (hS hz)
  refine ⟨_, _, _, _, _, ?_, h2, ofReal_div_sqrt_le hx lam, ?_, ?_, ?_⟩
  · rw [ENNReal.coe_toNNReal (wConst_ne_top _ _ _ _ _ _)]
    exact wCut_le_wNormLam_flat_of_cut hp1 hp hΩ hWo hΦ hDΦ hMΦ hantiΦ hflat hWsub hΨΦ hu
      hφ.toIsCutOn hS₀b hS₀W hv hlam
  · rw [add_zero]
  · exact gNormH_datum_straight_le hp1 hp hΩ hg hΨ hDΨ hMΨ hantiΨ hr hflat hWsub hS hSm hc₀ hΛ
      hφ.toIsCutOn hS₀W hs hfam hΦk hlam hlamΛ
  · exact le_coe_mul_add_of_le (wConst_ne_top _ _ _ _ _ _) (wConst_ne_top _ _ _ _ _ _)
      (by finiteness)
      (wNormLam_forward_le hp1 hp hΩ hΨ hDΨ hMΨ hantiΨ hflat hu hSm hΛχ hχ hSb hfam hΦk hF hlam)

end ReactionDiffusionLib.ParabolicOblique.Assembly

end

/-!
## The a-priori estimate from raw bounds on shallow boxes near the boundary

Boundary piece of the bounded-domain assembly, wiring. For every chart neighbourhood `W` and
flattening chart data, the shallow-box core asks for a chart threshold `δ₁ > 0`, a chart
constant `N₀` and a radius `r₀ > 0` such that every shallow box near the boundary
(`IsShallowBoxNear W Φ 0 M_Φ δ₁`) of radius `ρ ≤ r₀` satisfies the raw bound
`‖φ u‖_{W,λ} ≤ N₀ c₀ (opLoc 1_S u + gLoc 1_S g) + K λ^{-1/2} wLoc 1_S u + K lowLoc 1_S u`
(`ShallowRawBounds`). Then:
* `shallowPieceBounds_of_raw`: `ShallowPieceBounds` (`pieceBoundOnMρT_of_raw` and
  `pieceBoundOnMρT_shallow_of_near`);
* `obliqueEstimate_of_shallow_raw`: under the hypotheses of the target theorem, the input
  `hest` of `parabolic_obliqueRobin_W12p_of_inputs` (via `exists_estimate_of_shallow_pieces`).

### References

* N. V. Krylov, *Lectures on Elliptic and Parabolic Equations in Sobolev Spaces*, GSM 96,
  §§8.3–8.5 (localisation, flattening of the boundary, a-priori estimates).
-/

@[expose] public section

namespace ReactionDiffusionLib.ParabolicOblique.Assembly

open MeasureTheory Set Metric ReactionDiffusionLib.Krylov TauCeti.PDE
open scoped ENNReal NNReal

variable {d : ℕ}

/-- **Raw bound on the shallow boxes near the boundary** of one chart, with chart constant
`N₀` and radius `r₀` (the hypothesis `h` of `pieceBoundOnMρT_of_raw` for
`IsShallowBoxNear W Φ k M_Φ δ₁`). -/
def ShallowRawBound (p : ℝ≥0∞) (Ω W : Set (EuclideanSpace ℝ (Fin d)))
    (a : ℝ × (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ) (b : Fin d → ℝ × (Fin d → ℝ) → ℝ)
    (c : ℝ × (Fin d → ℝ) → ℝ) (β : Fin d → ℝ × (Fin d → ℝ) → ℝ)
    (γ : ℝ × (Fin d → ℝ) → ℝ) (Φ : (Fin d → ℝ) → Fin d → ℝ) (k : Fin d) (MΦ δ₁ : ℝ)
    (N₀ : ℝ≥0) (r₀ : ℝ) : Prop :=
  ∀ ρ : ℝ, 0 < ρ → ρ ≤ r₀ → ∀ Λ : ℝ, 0 ≤ Λ → ∀ c₀ : ℝ, 0 < c₀ →
    ∃ K lam₁ : ℝ≥0, ∀ (S₀ S : Set (ℝ × (Fin d → ℝ))), IsShallowBoxNear W Φ k MΦ δ₁ ρ S₀ S →
    ∀ φ : ℝ × (Fin d → ℝ) → ℝ, IsCutOnT S₀ c₀ Λ φ →
    ∀ (T : WithBot ℝ) (lam : ℝ), 1 ≤ lam → (lam₁ : ℝ) ≤ lam →
    ∀ u ut ux uxx, IsW12pSobolev p (parabolicCyl Ω T) u ut ux uxx →
    ∀ g gt gx, IsLiftClassG p (parabolicCyl Ω T) g gt gx →
    IsW01pZero p (parabolicCyl Ω T)
      (fun z => ∑ i, (β i z : ℂ) * ux i z + (γ z : ℂ) * u z - g z) →
    wCut p (parabolicCyl Ω T) lam φ u ut ux uxx ≤
      (N₀ : ℝ≥0∞) * ENNReal.ofReal c₀ *
          (opLoc p (parabolicCyl Ω T) lam a b c (S.indicator 1) u ut ux uxx +
            gLoc p (parabolicCyl Ω T) lam (S.indicator 1) g gt gx) +
        (K : ℝ≥0∞) * ENNReal.ofReal (Real.sqrt lam)⁻¹ *
          wLoc p (parabolicCyl Ω T) lam (S.indicator 1) u ut ux uxx +
        (K : ℝ≥0∞) * lowLoc p (parabolicCyl Ω T) lam (S.indicator 1) u ux

/-- **The shallow-box core, raw form**: for every chart neighbourhood `W` meeting `∂Ω` and
every flattening chart data, some `δ₁ > 0`, `N₀` and `r₀ > 0` with `ShallowRawBound`. -/
def ShallowRawBounds (p : ℝ≥0∞) (hd : 0 < d) (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (a : ℝ × (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ) (b : Fin d → ℝ × (Fin d → ℝ) → ℝ)
    (c : ℝ × (Fin d → ℝ) → ℝ) (β : Fin d → ℝ × (Fin d → ℝ) → ℝ)
    (γ : ℝ × (Fin d → ℝ) → ℝ) : Prop :=
  ∀ W : Set (EuclideanSpace ℝ (Fin d)), IsOpen W → Bornology.IsBounded W →
    (∃ x ∈ W, x ∈ frontier Ω) → ∀ Ψ DΨ KΨ LΨ MΨ Φ DΦ KΦ LΦ MΦ y₀ r,
    IsFlatChartData p hd Ω W Ψ DΨ KΨ LΨ MΨ Φ DΦ KΦ LΦ MΦ y₀ r →
    ∃ δ₁ : ℝ, 0 < δ₁ ∧ ∃ N₀ : ℝ≥0, ∃ r₀ : ℝ, 0 < r₀ ∧
      ShallowRawBound p Ω W a b c β γ Φ ⟨0, hd⟩ MΦ δ₁ N₀ r₀

/-- **Shallow piece bounds from raw bounds.** -/
theorem shallowPieceBounds_of_raw (hd : 0 < d) {p : ℝ≥0∞}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : MeasurableSet Ω)
    {a : ℝ × (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ} {b : Fin d → ℝ × (Fin d → ℝ) → ℝ}
    {c : ℝ × (Fin d → ℝ) → ℝ} {β : Fin d → ℝ × (Fin d → ℝ) → ℝ} {γ : ℝ × (Fin d → ℝ) → ℝ}
    (hraw : ShallowRawBounds p hd Ω a b c β γ) : ShallowPieceBounds p hd Ω a b c β γ := by
  intro W hWo hWb hx Ψ DΨ KΨ LΨ MΨ Φ DΦ KΦ LΦ MΦ y₀ r hdata
  obtain ⟨δ₁, hδ₁, N₀, r₀, hr₀, hR⟩ :=
    hraw W hWo hWb hx Ψ DΨ KΨ LΨ MΨ Φ DΦ KΦ LΦ MΦ y₀ r hdata
  obtain ⟨-, -, -, -, -, hΦ, -, hMΦ, -, hflat, -, -, hWsub, hΨΦ, -⟩ := hdata
  exact ⟨δ₁, hδ₁, pieceBoundOnMρT_shallow_of_near hd hΩ hΦ hMΦ hflat hWsub hΨΦ
    (pieceBoundOnMρT_of_raw N₀ hr₀ hR)⟩

/-- **The input `hest` of `parabolic_obliqueRobin_W12p_of_inputs` from the raw shallow-box
bounds.** The binders are those of
`ReactionDiffusionLib.ParabolicOblique.parabolic_obliqueRobin_W12p` (the hypotheses
on `β`, `γ`, `δ`, `θ` are not used by the estimate), followed by
`hraw : ShallowRawBounds p hd Ω a b c β γ`. -/
theorem obliqueEstimate_of_shallow_raw (d : ℕ) (hd : 0 < d) {p : ℝ≥0∞} (hp : 1 < p)
    (hp' : p < ∞)
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : IsC11Domain hd Ω)
    {κ K δ θ : ℝ} (hκ : 0 < κ ∧ κ < 1) (hK : 0 ≤ K) (_hδ : 0 < δ) (_hθ : 1 / 2 < θ ∧ θ ≤ 1)
    (a : ℝ × (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ) (b : Fin d → ℝ × (Fin d → ℝ) → ℝ)
    (c : ℝ × (Fin d → ℝ) → ℝ) (β : Fin d → ℝ × (Fin d → ℝ) → ℝ) (γ : ℝ × (Fin d → ℝ) → ℝ)
    (ha_symm : ∀ z ∈ parabolicCyl Ω ⊥, ∀ i j, a z i j = a z j i)
    (ha_ell : ∀ z ∈ parabolicCyl Ω ⊥, ∀ ξ : Fin d → ℝ,
      κ * ∑ i, ξ i ^ 2 ≤ ∑ i, ∑ j, a z i j * ξ i * ξ j ∧
        ∑ i, ∑ j, a z i j * ξ i * ξ j ≤ κ⁻¹ * ∑ i, ξ i ^ 2)
    (ha_uc : ∀ i j, UniformContinuousOn (fun z => a z i j) (parabolicCyl Ω ⊥))
    (hb_meas : ∀ i, AEMeasurable (b i) (volume.restrict (parabolicCyl Ω ⊥)))
    (hb_bdd : ∀ i, ∀ z ∈ parabolicCyl Ω ⊥, |b i z| ≤ K)
    (hc_meas : AEMeasurable c (volume.restrict (parabolicCyl Ω ⊥)))
    (hc_bdd : ∀ z ∈ parabolicCyl Ω ⊥, |c z| ≤ K)
    (_hβ_lipx : ∀ i, ∃ L : ℝ≥0, ∀ t : ℝ, ∀ x ∈ closure Ω, ∀ y ∈ closure Ω,
      |β i (t, WithLp.ofLp x) - β i (t, WithLp.ofLp y)| ≤ L * dist x y)
    (_hβ_holt : ∀ i, ∃ L : ℝ≥0, ∀ t s : ℝ, ∀ x ∈ closure Ω,
      |β i (t, WithLp.ofLp x) - β i (s, WithLp.ofLp x)| ≤ L * |t - s| ^ θ)
    (_hβ_bdd : ∀ i, ∀ z ∈ closure (parabolicCyl Ω ⊥), |β i z| ≤ K)
    (_hγ_lipx : ∃ L : ℝ≥0, ∀ t : ℝ, ∀ x ∈ closure Ω, ∀ y ∈ closure Ω,
      |γ (t, WithLp.ofLp x) - γ (t, WithLp.ofLp y)| ≤ L * dist x y)
    (_hγ_holt : ∃ L : ℝ≥0, ∀ t s : ℝ, ∀ x ∈ closure Ω,
      |γ (t, WithLp.ofLp x) - γ (s, WithLp.ofLp x)| ≤ L * |t - s| ^ θ)
    (_hγ_bdd : ∀ z ∈ closure (parabolicCyl Ω ⊥), |γ z| ≤ K)
    (_hobl : ∀ t : ℝ, ∀ x ∈ frontier Ω,
      δ ≤ |∑ i, β i (t, WithLp.ofLp x) * c1OutwardNormal hd Ω x i|)
    (hraw : ShallowRawBounds p hd Ω a b c β γ) :
    ∃ lam1 : ℝ, 0 < lam1 ∧ ∃ N : ℝ≥0, ∀ T : WithBot ℝ, ∀ lam : ℝ, lam1 ≤ lam →
      ObliqueEstimate p (parabolicCyl Ω T) a b c β γ lam N := by
  obtain ⟨lam0, hlam0, N, hN⟩ := exists_estimate_of_shallow_pieces hd hp hp' hΩ hκ hK ha_symm
    ha_ell ha_uc hb_meas hb_bdd hc_meas hc_bdd
    (shallowPieceBounds_of_raw hd hΩ.isOpen.measurableSet hraw)
  exact ⟨lam0, hlam0, N, fun T lam hlam => hN T lam hlam⟩

end ReactionDiffusionLib.ParabolicOblique.Assembly

end

/-!
## The raw shallow-box bound from the per-box chain

Boundary piece of the bounded-domain assembly, step (a) of the shallow core. The raw bound
`ShallowRawBound` of one chart follows from the per-box chain of `wCut_le_raw_of_chain`
once its constants are separated by their dependence:

* chart constants `K₁, C, N, C_f, P, Q, b, k` (no `ρ`, `Λ`, `c₀`, box, `λ`), which form
  `N₀ = K₁ 2 C C_f N C_f (P + b Q)`;
* constants `a, m, R, Λ₁, λ₁` chosen per `(ρ, Λ, c₀)`;
* per box, cut-off, `T`, `λ`, `u`, `g`: the quantities `X, Y, G, W̃, a'` with the six
  inequalities of `wCut_le_raw_of_chain` (`s = (√λ)⁻¹⁺`).

`shallowRawBound_of_chain` is this reduction; the per-box inequalities are discharged by the
transport lemmas (unflattening, `flat_piece_corr_le_fam`, operator, datum and forward
transports).

### References

* N. V. Krylov, *Lectures on Elliptic and Parabolic Equations in Sobolev Spaces*, GSM 96,
  §§8.3–8.5 (localisation, flattening, freezing and absorption).
-/

@[expose] public section

namespace ReactionDiffusionLib.ParabolicOblique.Assembly

open MeasureTheory Set Metric ReactionDiffusionLib.Krylov TauCeti.PDE
open scoped ENNReal NNReal

variable {d : ℕ}

/-- **The raw shallow-box bound from the per-box chain.** The chart constants
`K₁, C, N, C_f, P, Q, b₁, k₁` give `N₀ = K₁ 2 C C_f N C_f (P + b₁ Q)`; the constants
`a₁, m₁, R₁, Λ₁, λ₁` may depend on `(ρ, Λ, c₀)`; the quantities `X, Y, G, W̃, a'` on the box. -/
theorem shallowRawBound_of_chain {p : ℝ≥0∞} {Ω W : Set (EuclideanSpace ℝ (Fin d))}
    {a : ℝ × (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ} {b : Fin d → ℝ × (Fin d → ℝ) → ℝ}
    {c : ℝ × (Fin d → ℝ) → ℝ} {β : Fin d → ℝ × (Fin d → ℝ) → ℝ}
    {γ : ℝ × (Fin d → ℝ) → ℝ} {Φ : (Fin d → ℝ) → Fin d → ℝ} {k : Fin d} {MΦ δ₁ r₀ : ℝ}
    (K₁ C N Cf P Q b₁ k₁ : ℝ≥0)
    (h : ∀ ρ : ℝ, 0 < ρ → ρ ≤ r₀ → ∀ Λ : ℝ, 0 ≤ Λ → ∀ c₀ : ℝ, 0 < c₀ →
      ∃ a₁ m₁ R₁ Λ₁ lam₁ : ℝ≥0, ∀ (S₀ S : Set (ℝ × (Fin d → ℝ))),
      IsShallowBoxNear W Φ k MΦ δ₁ ρ S₀ S →
      ∀ φ : ℝ × (Fin d → ℝ) → ℝ, IsCutOnT S₀ c₀ Λ φ →
      ∀ (T : WithBot ℝ) (lam : ℝ), 1 ≤ lam → (lam₁ : ℝ) ≤ lam →
      ∀ u ut ux uxx, IsW12pSobolev p (parabolicCyl Ω T) u ut ux uxx →
      ∀ g gt gx, IsLiftClassG p (parabolicCyl Ω T) g gt gx →
      IsW01pZero p (parabolicCyl Ω T)
        (fun z => ∑ i, (β i z : ℂ) * ux i z + (γ z : ℂ) * u z - g z) →
      ∃ X Y G Wn a' : ℝ≥0∞,
        wCut p (parabolicCyl Ω T) lam φ u ut ux uxx ≤ K₁ * X ∧
        X ≤ 2 * C * (Cf * N * Cf * (Y + b₁ * G) +
          Cf * ((N * k₁ + 1) * (a' * (m₁ * Wn)))) ∧
        a' ≤ a₁ * ENNReal.ofReal (Real.sqrt lam)⁻¹ ∧
        Y ≤ P * (ENNReal.ofReal c₀ *
            opLoc p (parabolicCyl Ω T) lam a b c (S.indicator 1) u ut ux uxx +
          Λ₁ * lowLoc p (parabolicCyl Ω T) lam (S.indicator 1) u ux) ∧
        G ≤ Q * ENNReal.ofReal c₀ * gLoc p (parabolicCyl Ω T) lam (S.indicator 1) g gt gx ∧
        Wn ≤ R₁ * (wLoc p (parabolicCyl Ω T) lam (S.indicator 1) u ut ux uxx +
          lowLoc p (parabolicCyl Ω T) lam (S.indicator 1) u ux)) :
    ShallowRawBound p Ω W a b c β γ Φ k MΦ δ₁ (K₁ * 2 * C * Cf * N * Cf * (P + b₁ * Q)) r₀ := by
  intro ρ hρ hρr Λ hΛ c₀ hc₀
  obtain ⟨a₁, m₁, R₁, Λ₁, lam₁, hbox⟩ := h ρ hρ hρr Λ hΛ c₀ hc₀
  refine ⟨K₁ * 2 * C * Cf * N * Cf * P * Λ₁ + K₁ * 2 * C * Cf * (N * k₁ + 1) * a₁ * m₁ * R₁,
    lam₁, fun S₀ S hS φ hφ T lam hlam hlam₁ u ut ux uxx hu g gt gx hg hbd => ?_⟩
  obtain ⟨X, Y, G, Wn, a', h1, h2, ha, hY, hG, hW⟩ :=
    hbox S₀ S hS φ hφ T lam hlam hlam₁ u ut ux uxx hu g gt gx hg hbd
  exact wCut_le_raw_of_chain (ofReal_inv_sqrt_le_one hlam) h1 h2 ha hY hG hW

end ReactionDiffusionLib.ParabolicOblique.Assembly

end

/-!
## Localisation of a boundary piece at the scale of a margin box

For a margin box (inner box of radius `ρ`, outer box of radius `2ρ`, sup-distance in space)
this section provides

* a `C^∞` cut-off `χ` equal to `1` on the inner closed box and vanishing outside the outer
  closed box, with one bound `Λ_χ` for `χ` and its derivatives that depends on `ρ` only and not
  on the centre (`exists_marginCut`; a translated bump function, sup norm balls being boxes);
* the boundary condition of the localised function `w = φ u` (`isW01pZero_cut_bdry`): if
  `β·Du + γu − g ∈ W̊^{0,1}_p(Q)` and `φ` is a cut-off on `S₀`, then, with the Leibniz
  derivatives of `φ u`,
  `β·D(φu) + γ φu − (φ g + (β·Dφ) (χ u)) ∈ W̊^{0,1}_p(Q)`
  for every `χ` equal to `1` on `S₀`. The commutator datum `(β·Dφ) χ u` is the one removed by
  Lemma C in the boundary piece estimate; the factor `χ` localises it to the outer box.

### References

* N. V. Krylov, *Lectures on Elliptic and Parabolic Equations in Sobolev Spaces*, GSM 96,
  §8.3 (localisation).
-/

@[expose] public section

namespace ReactionDiffusionLib.ParabolicOblique.Assembly

open MeasureTheory Filter Topology Set Function Metric ReactionDiffusionLib.Krylov
open scoped ENNReal NNReal

variable {d : ℕ}

/-- The closed sup-norm ball of `ℝ × (Fin d → ℝ)` is the closed box. -/
theorem closedBox_eq_closedBall (t₀ : ℝ) (y₀ : Fin d → ℝ) (ρ : ℝ) :
    closedBox t₀ y₀ ρ = closedBall ((t₀, y₀) : ℝ × (Fin d → ℝ)) ρ := by
  ext z
  simp only [closedBox, mem_ofPred_eq, mem_closedBall, Prod.dist_eq, Real.dist_eq,
    max_le_iff]

theorem norm_le_of_mem_closedBox {t₀ : ℝ} {y₀ : Fin d → ℝ} {ρ : ℝ} {z : ℝ × (Fin d → ℝ)}
    (hz : z ∈ closedBox t₀ y₀ ρ) : ‖z‖ ≤ ‖((t₀, y₀) : ℝ × (Fin d → ℝ))‖ + ρ := by
  rw [closedBox_eq_closedBall, mem_closedBall, dist_eq_norm] at hz
  have := norm_le_norm_add_norm_sub' z ((t₀, y₀) : ℝ × (Fin d → ℝ))
  linarith

/-- A cut-off of `S₀ ⊆ closedBox t₀ y₀ ρ` vanishes outside a ball. -/
theorem IsCutOn.eq_zero_of_far {S₀ : Set (ℝ × (Fin d → ℝ))} {c₀ Λ : ℝ}
    {φ : ℝ × (Fin d → ℝ) → ℝ} (hφ : IsCutOn S₀ c₀ Λ φ) {t₀ : ℝ} {y₀ : Fin d → ℝ} {ρ : ℝ}
    (hS : S₀ ⊆ closedBox t₀ y₀ ρ) (z : ℝ × (Fin d → ℝ))
    (hz : ‖((t₀, y₀) : ℝ × (Fin d → ℝ))‖ + ρ < ‖z‖) : φ z = 0 := by
  have hn : z ∉ S₀ := fun h => absurd (norm_le_of_mem_closedBox (hS h)) (not_le.2 hz)
  have := (hφ.2 z).1
  rw [indicator_of_notMem hn, mul_zero] at this
  exact abs_nonpos_iff.1 this

/-! ### The margin cut-off -/

/-- **The margin cut-off.** For `ρ > 0` there is one bound `Λ_χ` such that every margin box
carries a `C^∞` cut-off `χ` with `χ = 1` on the inner closed box of radius `ρ`, which is a
cut-off (`IsCutOn`, `c₀ = 1`) of the outer closed box of radius `2ρ`, and `0 ≤ χ`. -/
theorem exists_marginCut {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ Λχ : ℝ, 0 ≤ Λχ ∧ ∀ (t₀ : ℝ) (y₀ : Fin d → ℝ), ∃ χ : ℝ × (Fin d → ℝ) → ℝ,
      ContDiff ℝ (⊤ : ℕ∞) χ ∧ IsCutOn (closedBox t₀ y₀ (2 * ρ)) 1 Λχ χ ∧
      (∀ z ∈ closedBox t₀ y₀ ρ, χ z = 1) ∧ (∀ z, 0 ≤ χ z) := by
  set f : ContDiffBump (0 : ℝ × (Fin d → ℝ)) := ⟨ρ, 2 * ρ, hρ, by linarith⟩
  have hfs : ContDiff ℝ (⊤ : ℕ∞) f := f.contDiff
  have hfc : HasCompactSupport f := f.hasCompactSupport
  obtain ⟨M, hM0, hM⟩ := IsC2Bdd.exists_bound
    (isC2Bdd_of_hasCompactSupport (hfs.of_le (by norm_cast)) hfc)
  refine ⟨M, hM0, fun t₀ y₀ => ?_⟩
  set w : ℝ × (Fin d → ℝ) := -((t₀, y₀) : ℝ × (Fin d → ℝ))
  set χ : ℝ × (Fin d → ℝ) → ℝ := fun z => f (z + w)
  have hχs : ContDiff ℝ (⊤ : ℕ∞) χ := hfs.comp (contDiff_id.add contDiff_const)
  -- outside the outer box everything vanishes
  have hout : ∀ z, z ∉ closedBox t₀ y₀ (2 * ρ) → z + w ∉ tsupport (f : _ → ℝ) := by
    intro z hz h
    rw [f.tsupport_eq, mem_closedBall, dist_zero_right] at h
    apply hz
    rw [closedBox_eq_closedBall, mem_closedBall, dist_eq_norm]
    simpa [w, sub_eq_add_neg] using h
  have hdT : ∀ z, dT χ z = dT f (z + w) := fun z => Flatten.dT_comp_add w z
  have hdX : ∀ i z, dX χ i z = dX f i (z + w) := fun i z => Flatten.dX_comp_add w i z
  have hdXX : ∀ i j z, dXX χ i j z = dXX f i j (z + w) := fun i j z =>
    Flatten.dXX_comp_add w i j z
  have hX : ∀ i z, z + w ∉ tsupport (f : _ → ℝ) → dX f i (z + w) = 0 := fun i z h => by
    simp [dX, fderiv_of_notMem_tsupport ℝ h]
  have hT : ∀ z, z + w ∉ tsupport (f : _ → ℝ) → dT f (z + w) = 0 := fun z h => by
    simp [dT, fderiv_of_notMem_tsupport ℝ h]
  have hXX : ∀ i j z, z + w ∉ tsupport (f : _ → ℝ) → dXX f i j (z + w) = 0 :=
    fun i j z h => by
      have h' : z + w ∉ tsupport (dX (f : _ → ℝ) i) := fun h2 =>
        h (tsupport_fderiv_apply_subset ℝ (dirX i) h2)
      simp [dXX, fderiv_of_notMem_tsupport ℝ h']
  have h0 : ∀ z, z + w ∉ tsupport (f : _ → ℝ) → f (z + w) = 0 := fun z h =>
    image_eq_zero_of_notMem_tsupport h
  -- the bound times the indicator
  have key : ∀ (q : ℝ) (B : ℝ), 0 ≤ B → ∀ z, (z + w ∉ tsupport (f : _ → ℝ) → q = 0) →
      |q| ≤ B → |q| ≤ B * (closedBox t₀ y₀ (2 * ρ)).indicator 1 z := by
    intro q B hB z hq hqB
    by_cases hz : z ∈ closedBox t₀ y₀ (2 * ρ)
    · rw [indicator_of_mem hz]; simpa using hqB
    · rw [indicator_of_notMem hz, hq (hout z hz)]; simp
  refine ⟨χ, hχs, ⟨isC2Bdd_of_hasCompactSupport (hχs.of_le (by norm_cast))
    (hfc.comp_homeomorph (Homeomorph.addRight w)), fun z => ⟨?_, ?_, fun i => ?_,
      fun i j => ?_⟩⟩, fun z hz => ?_, fun z => f.nonneg⟩
  · refine key _ 1 zero_le_one z (h0 z) ?_
    rw [abs_of_nonneg f.nonneg]; exact f.le_one
  · rw [hdT]; exact key _ M hM0 z (hT z) (hM _).2.1
  · rw [hdX]; exact key _ M hM0 z (hX i z) ((hM _).2.2.1 i)
  · rw [hdXX]; exact key _ M hM0 z (hXX i j z) ((hM _).2.2.2 i j)
  · refine f.one_of_mem_closedBall ?_
    rw [closedBox_eq_closedBall, mem_closedBall, dist_eq_norm] at hz
    rw [mem_closedBall, dist_zero_right]
    simpa [w, sub_eq_add_neg] using hz

/-! ### The boundary condition of the localised function -/

/-- **Boundary condition of `φ u`.** If `β·Du + γu − g ∈ W̊^{0,1}_p(Q)` and `φ` is a cut-off of
`S₀ ⊆ closedBox t₀ y₀ ρ`, then for every `χ` equal to `1` on `S₀`,
`β·D(φu) + γ φu − (φ g + (β·Dφ) χu) ∈ W̊^{0,1}_p(Q)`, with the Leibniz derivatives of `φu`. -/
theorem isW01pZero_cut_bdry {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp : p ≠ ∞)
    {Q : Set (ℝ × (Fin d → ℝ))} {β : Fin d → ℝ × (Fin d → ℝ) → ℝ}
    {γ : ℝ × (Fin d → ℝ) → ℝ} {u g : ℝ × (Fin d → ℝ) → ℂ}
    {ux : Fin d → ℝ × (Fin d → ℝ) → ℂ}
    (hB : IsW01pZero p Q fun z => ∑ i, (β i z : ℂ) * ux i z + (γ z : ℂ) * u z - g z)
    {S₀ : Set (ℝ × (Fin d → ℝ))} {c₀ Λ : ℝ} {φ : ℝ × (Fin d → ℝ) → ℝ}
    (hφ : IsCutOn S₀ c₀ Λ φ) {t₀ : ℝ} {y₀ : Fin d → ℝ} {ρ : ℝ}
    (hS : S₀ ⊆ closedBox t₀ y₀ ρ) {χ : ℝ × (Fin d → ℝ) → ℝ} (hχ : ∀ z ∈ S₀, χ z = 1) :
    IsW01pZero p Q fun z =>
      ∑ i, (β i z : ℂ) * (ux i z * (φ z : ℂ) + u z * (dX φ i z : ℂ)) +
        (γ z : ℂ) * (u z * (φ z : ℂ)) -
        ((φ z : ℂ) * g z + (∑ i, β i z * dX φ i z : ℝ) * ((χ z : ℂ) * u z)) := by
  have hφ1 : ContDiff ℝ 1 φ := hφ.1.1.of_le (by norm_num)
  have H := BoundaryStraightening.IsW01pZero.mul_C1 hp1 hp hB hφ1 (hφ.eq_zero_of_far hS)
  convert H using 1
  funext z
  -- off `S₀` the derivatives of `φ` vanish, on `S₀` the factor `χ` is one
  have hD : (∑ i, β i z * dX φ i z : ℝ) * (χ z : ℂ) = (∑ i, β i z * dX φ i z : ℝ) := by
    by_cases hz : z ∈ S₀
    · rw [hχ z hz]; simp
    · have h0 : ∀ i, dX φ i z = 0 := fun i => by
        have := (hφ.2 z).2.2.1 i
        rw [indicator_of_notMem hz, mul_zero] at this
        exact abs_nonpos_iff.1 this
      simp [h0]
  have hD' : ((∑ i, β i z * dX φ i z : ℝ) : ℂ) * ((χ z : ℂ) * u z) =
      ((∑ i, β i z * dX φ i z : ℝ) : ℂ) * u z := by
    rw [← mul_assoc, hD]
  rw [hD']
  push_cast
  have e1 : ∑ i, (β i z : ℂ) * (ux i z * (φ z : ℂ) + u z * (dX φ i z : ℂ)) =
      (φ z : ℂ) * ∑ i, (β i z : ℂ) * ux i z + (∑ i, (β i z : ℂ) * (dX φ i z : ℂ)) * u z := by
    rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [e1]
  ring

end ReactionDiffusionLib.ParabolicOblique.Assembly

end

/-!
## The raw shallow-box bound from the corrected flat piece bounds

Boundary piece of the bounded-domain assembly. `shallowRawBound_of_corr` gives
`ShallowRawBound` for one chart from

* the flattening data `(Ψ, Φ)` and the flat transports of the chart
  (`Flatten.IsFlatTransport` for every `T`),
* a family of sign-preserving straightenings indexed by the base point `(t₀, x₀)` of the box,
  with constants uniform in the base point,
* the coefficient bounds, and
* the corrected flat piece bound (`h2` of `shallowBox_chain_of_corr`) on every shallow box near
  the boundary, for every margin cut-off `χ` of the box; its constants `C, N, C_f, b₁, k₁, m₁`
  are chart constants and `x`, `λ₁` may depend on `(ρ, Λ_χ, Λ, c₀)`.

The margin cut-off is `exists_marginCut`; the transports of `φ u` and `χ u` come from the chart
(`T = ⊥` through `neumannCyl_bot`); `λ ≥ (Λ / c₀)²` is added to `λ₁`.

* `ShallowCorrBound`: the corrected flat piece bounds of one chart (the input `h`).
* `IsCutOn.tsupport_subset`: a cut-off on `S₀ ⊆ C`, `C` closed, has `tsupport ⊆ C`.

### References

* N. V. Krylov, *Lectures on Elliptic and Parabolic Equations in Sobolev Spaces*, GSM 96,
  §§8.3–8.5 (localisation and flattening of the boundary).
-/

@[expose] public section

namespace ReactionDiffusionLib.ParabolicOblique.Assembly

open MeasureTheory Filter Topology Set Metric ReactionDiffusionLib.Krylov
  ReactionDiffusionLib.ParabolicOblique.ChangeOfVariables
  ReactionDiffusionLib.ParabolicOblique.BoundaryStraightening
  ReactionDiffusionLib.ParabolicOblique.HalfSpaceNeumann
  ReactionDiffusionLib.ParabolicOblique.Flatten
open scoped ENNReal NNReal

variable {d : ℕ}

/-- A cut-off on `S₀` vanishes off `S₀`, so its topological support lies in every closed
`C ⊇ S₀`. -/
theorem IsCutOn.tsupport_subset {S₀ C : Set (ℝ × (Fin d → ℝ))} {c₀ Λ : ℝ}
    {φ : ℝ × (Fin d → ℝ) → ℝ} (hφ : IsCutOn S₀ c₀ Λ φ) (hS : S₀ ⊆ C) (hC : IsClosed C) :
    tsupport φ ⊆ C := by
  refine closure_minimal (fun z hz => ?_) hC
  by_contra h
  exact hz (eq_zero_of_abs_le_indicator (hφ.2 z).1 fun h' => h (hS h'))

/-- **The corrected flat piece bounds of one chart** (the input `h` of
`shallowRawBound_of_corr`): on every shallow box near the boundary and for every margin
cut-off `χ`, the conclusion of `flat_piece_corr_le_fam` in the shape of
`shallowBox_chain_of_corr`'s `h2`. -/
def ShallowCorrBound (p : ℝ≥0∞) (Ω W : Set (EuclideanSpace ℝ (Fin d)))
    (a : ℝ × (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ) (b : Fin d → ℝ × (Fin d → ℝ) → ℝ)
    (c : ℝ × (Fin d → ℝ) → ℝ) (β : Fin d → ℝ × (Fin d → ℝ) → ℝ)
    (γ : ℝ × (Fin d → ℝ) → ℝ) (Ψ : (Fin d → ℝ) → Fin d → ℝ)
    (DΨ : (Fin d → ℝ) → (Fin d → ℝ) →L[ℝ] (Fin d → ℝ)) (LΨ : ℝ≥0)
    (Φ : (Fin d → ℝ) → Fin d → ℝ) (MΦ : ℝ) (k : Fin d) (y₀ : Fin d → ℝ) (r : ℝ)
    (Fs Fst : ℝ → (Fin d → ℝ) → ℝ → (Fin d → ℝ) → Fin d → ℝ)
    (DFs : ℝ → (Fin d → ℝ) → ℝ → (Fin d → ℝ) → (Fin d → ℝ) →L[ℝ] (Fin d → ℝ)) (Ls : ℝ≥0)
    (κ Kb s δ₁ r₀ : ℝ) (C N Cf b₁ k₁ m₁ : ℝ≥0) : Prop :=
  ∀ ρ : ℝ, 0 < ρ → ρ ≤ r₀ → ∀ Λχ : ℝ, 0 ≤ Λχ → ∀ Λ : ℝ, 0 ≤ Λ → ∀ c₀ : ℝ, 0 < c₀ →
    ∃ x : ℝ, 0 ≤ x ∧ ∃ lam₁ : ℝ≥0, ∀ (t₀ : ℝ) (x₀ : Fin d → ℝ) (S₀ : Set (ℝ × (Fin d → ℝ))),
    S₀ ⊆ closedBox t₀ x₀ ρ → (∀ z ∈ closedBox t₀ x₀ (2 * ρ), WithLp.toLp 2 z.2 ∈ W) →
    |Φ x₀ k| ≤ δ₁ → -(MΦ * ρ) ≤ Φ x₀ k →
    ∀ φ : ℝ × (Fin d → ℝ) → ℝ, IsCutOnT S₀ c₀ Λ φ →
    ∀ χ : ℝ × (Fin d → ℝ) → ℝ, IsCutOn (closedBox t₀ x₀ (2 * ρ)) 1 Λχ χ →
    (∀ z ∈ closedBox t₀ x₀ ρ, χ z = 1) →
    ∀ (T : WithBot ℝ) (lam : ℝ), 1 ≤ lam → (lam₁ : ℝ) ≤ lam →
    ∀ u ut ux uxx, IsW12pSobolev p (parabolicCyl Ω T) u ut ux uxx →
    ∀ g gt gx, IsLiftClassG p (parabolicCyl Ω T) g gt gx →
    IsW01pZero p (parabolicCyl Ω T)
      (fun z => ∑ i, (β i z : ℂ) * ux i z + (γ z : ℂ) * u z - g z) →
    wNormLam p (neumannCyl k T) lam
      (cut k y₀ r fun z => u (spaceMap Ψ z) * φ (spaceMap Ψ z))
      (cut k y₀ r (chainDT (fun z => ut z * φ z + u z * dT φ z) Ψ))
      (fun i => cut k y₀ r (chainDX (fun i z => ux i z * φ z + u z * dX φ i z) Ψ DΨ i))
      (fun i j => cut k y₀ r (chainDXX (fun i z => ux i z * φ z + u z * dX φ i z)
        (fun i j z => uxx i j z * φ z + ux i z * dX φ j z + (ux j z * dX φ i z +
          u z * dXX φ i j z)) Ψ DΨ i j)) ≤
    2 * C * (Cf * N * Cf *
      ((((Ls ^ (d : ℝ)) ^ (1 / p).toReal * (LΨ ^ (d : ℝ)) ^ (1 / p).toReal : ℝ≥0) : ℝ≥0∞) *
          (ENNReal.ofReal c₀ *
              opLoc p (parabolicCyl Ω T) lam a b c ((closedBox t₀ x₀ (2 * ρ)).indicator 1)
                u ut ux uxx +
            ((Λ * (1 + 3 * (d : ℝ) ^ 2 * κ⁻¹ + d * Kb)).toNNReal : ℝ≥0∞) *
              lowLoc p (parabolicCyl Ω T) lam ((closedBox t₀ x₀ (2 * ρ)).indicator 1) u ux) +
          0 +
        b₁ * gNormH p (neumannCyl k T) lam
          (fun z => (fun z => (s : ℂ) * ((φ (spaceMap Ψ z) : ℂ) * g (spaceMap Ψ z)))
            (timeMap (Fs t₀ x₀) z))
          (chainDTT (fun z => (s : ℂ) * ((dT φ (spaceMap Ψ z) : ℂ) * g (spaceMap Ψ z) +
              (φ (spaceMap Ψ z) : ℂ) * gt (spaceMap Ψ z)))
            (chainDX (fun i z => (s : ℂ) * ((dX φ i z : ℂ) * g z + (φ z : ℂ) * gx i z))
              Ψ DΨ) (Fs t₀ x₀) (Fst t₀ x₀))
          (chainDXT
            (chainDX (fun i z => (s : ℂ) * ((dX φ i z : ℂ) * g z + (φ z : ℂ) * gx i z))
              Ψ DΨ) (Fs t₀ x₀) (DFs t₀ x₀))) +
      Cf * ((N * k₁ + 1) * (ENNReal.ofReal (x / Real.sqrt lam) * (m₁ *
        wNormLam p (neumannCyl k T) lam
          (fun z => cut k y₀ r (fun z => u (spaceMap Ψ z) * χ (spaceMap Ψ z))
            (timeMap (Fs t₀ x₀) z))
          (chainDTT (cut k y₀ r (chainDT (fun z => ut z * χ z + u z * dT χ z) Ψ))
            (fun i => cut k y₀ r
              (chainDX (fun i z => ux i z * χ z + u z * dX χ i z) Ψ DΨ i))
            (Fs t₀ x₀) (Fst t₀ x₀))
          (chainDXT (fun i => cut k y₀ r
              (chainDX (fun i z => ux i z * χ z + u z * dX χ i z) Ψ DΨ i))
            (Fs t₀ x₀) (DFs t₀ x₀))
          (chainDXXT (fun i => cut k y₀ r
              (chainDX (fun i z => ux i z * χ z + u z * dX χ i z) Ψ DΨ i))
            (fun i j => cut k y₀ r (chainDXX (fun i z => ux i z * χ z + u z * dX χ i z)
              (fun i j z => uxx i j z * χ z + ux i z * dX χ j z + (ux j z * dX χ i z +
                u z * dXX χ i j z)) Ψ DΨ i j)) (Fs t₀ x₀) (DFs t₀ x₀))))))

/-- **The raw shallow-box bound of one chart from the corrected flat piece bounds.** See the
module docstring. -/
theorem shallowRawBound_of_corr {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp : p ≠ ∞)
    {Ω W : Set (EuclideanSpace ℝ (Fin d))} (hΩ : IsOpen Ω) (hWo : IsOpen W) {k : Fin d}
    {β : Fin d → ℝ × (Fin d → ℝ) → ℝ} {γ : ℝ × (Fin d → ℝ) → ℝ}
    {Ψ : (Fin d → ℝ) → Fin d → ℝ} {DΨ : (Fin d → ℝ) → (Fin d → ℝ) →L[ℝ] (Fin d → ℝ)}
    {KΨ LΨ : ℝ≥0} {MΨ : ℝ} (hΨ : ∀ y, HasFDerivAt Ψ (DΨ y) y) (hDΨ : LipschitzWith KΨ DΨ)
    (hMΨ : ∀ y, ‖DΨ y‖ ≤ MΨ) (hantiΨ : AntilipschitzWith LΨ Ψ)
    {Φ : (Fin d → ℝ) → Fin d → ℝ} {DΦ : (Fin d → ℝ) → (Fin d → ℝ) →L[ℝ] (Fin d → ℝ)}
    {KΦ LΦ : ℝ≥0} {MΦ : ℝ} (hΦ : ∀ x, HasFDerivAt Φ (DΦ x) x) (hDΦ : LipschitzWith KΦ DΦ)
    (hMΦ : ∀ x, ‖DΦ x‖ ≤ MΦ) (hantiΦ : AntilipschitzWith LΦ Φ) {y₀ : Fin d → ℝ} {r : ℝ}
    (hr : 0 < r) (hflat : ∀ y ∈ ball y₀ r, WithLp.toLp 2 (Ψ y) ∈ Ω ↔ 0 < y k)
    (hWsub : ∀ y, WithLp.toLp 2 (Ψ y) ∈ W → y ∈ ball y₀ (r / 4))
    (hΨΦ : ∀ x ∈ W, Ψ (Φ (WithLp.ofLp x)) = WithLp.ofLp x)
    (hTrBot : IsFlatTransport p (parabolicCyl Ω ⊥) (halfCyl k) k y₀ r Ψ DΨ W)
    (hTr : ∀ T : ℝ, IsFlatTransport p (parabolicCyl Ω (T : WithBot ℝ))
      (neumannCyl k (T : WithBot ℝ)) k y₀ r Ψ DΨ W)
    {Fs Fst : ℝ → (Fin d → ℝ) → ℝ → (Fin d → ℝ) → Fin d → ℝ}
    {DFs : ℝ → (Fin d → ℝ) → ℝ → (Fin d → ℝ) → (Fin d → ℝ) →L[ℝ] (Fin d → ℝ)}
    {Ks Ls : ℝ≥0} {Ms Hs : ℝ}
    (hfam : ∀ t₀ x₀, IsC11Family (Fs t₀ x₀) (DFs t₀ x₀) (Fst t₀ x₀) Ks Ls Ms Hs)
    (hΦk : ∀ t₀ x₀ t x, 0 < Fs t₀ x₀ t x k ↔ 0 < x k)
    {a : ℝ × (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ}
    {b : Fin d → ℝ × (Fin d → ℝ) → ℝ} {c : ℝ × (Fin d → ℝ) → ℝ} {κ Kb : ℝ} {s : ℝ}
    (hs : s = 1 ∨ s = -1) {δ₁ r₀ : ℝ} (C N Cf b₁ k₁ m₁ : ℝ≥0)
    (h : ShallowCorrBound p Ω W a b c β γ Ψ DΨ LΨ Φ MΦ k y₀ r Fs Fst DFs Ls κ Kb s δ₁ r₀
      C N Cf b₁ k₁ m₁) :
    ShallowRawBound p Ω W a b c β γ Φ k MΦ δ₁
      ((wConst d p KΦ LΦ MΦ 0).toNNReal * 2 * C * Cf * N * Cf *
        ((Ls ^ (d : ℝ)) ^ (1 / p).toReal * (LΨ ^ (d : ℝ)) ^ (1 / p).toReal +
          b₁ * (((Ls ^ (d : ℝ)) ^ (1 / p).toReal * (1 + d * Ms.toNNReal + d * Hs.toNNReal)) *
            ((LΨ ^ (d : ℝ)) ^ (1 / p).toReal * (1 + d * MΨ.toNNReal)) * (d + 1) * (d + 2))))
      r₀ := by
  -- the flat transport for every `T`, including `T = ⊥`
  have hTr' : ∀ T : WithBot ℝ, IsFlatTransport p (parabolicCyl Ω T) (neumannCyl k T) k y₀ r Ψ
      DΨ W := by
    intro T
    induction T using WithBot.recBotCoe with
    | bot => rw [HalfSpaceOblique.neumannCyl_bot]; exact hTrBot
    | coe T => exact hTr T
  refine shallowRawBound_of_chain _ C N Cf _ _ b₁ k₁ fun ρ hρ hρr Λ hΛ c₀ hc₀ => ?_
  obtain ⟨Λχ, hΛχ, hχex⟩ := exists_marginCut (d := d) hρ
  obtain ⟨x, hx, lam₁, hbox⟩ := h ρ hρ hρr Λχ hΛχ Λ hΛ c₀ hc₀
  refine ⟨x.toNNReal, m₁,
    (wConst d p Ks Ls Ms Hs * wConst d p KΨ LΨ MΨ 0 * ((d : ℝ≥0∞) + 1) ^ 2).toNNReal *
      max (1 : ℝ).toNNReal (2 * Λχ * ((d : ℝ) + 1) ^ 2).toNNReal,
    (Λ * (1 + 3 * (d : ℝ) ^ 2 * κ⁻¹ + d * Kb)).toNNReal, max lam₁ ((Λ / c₀) ^ 2).toNNReal, ?_⟩
  rintro S₀ S ⟨t₀, x₀, hS₀, rfl, hSW, hδ, hMρ⟩ φ hφ T lam hlam hlam₁ u ut ux uxx hu g gt gx hg
    hbd
  obtain ⟨χ, -, hχ, hχ1, -⟩ := hχex t₀ x₀
  rw [NNReal.coe_max, max_le_iff] at hlam₁
  have hlamΛ : (Λ / c₀) ^ 2 ≤ lam := (Real.le_coe_toNNReal _).trans hlam₁.2
  have hρ2 : closedBox t₀ x₀ ρ ⊆ closedBox t₀ x₀ (2 * ρ) := fun z hz =>
    ⟨hz.1.trans (by linarith), hz.2.trans (by linarith)⟩
  have hS : S₀ ⊆ closedBox t₀ x₀ (2 * ρ) := hS₀.trans hρ2
  have hcl := isClosed_closedBox t₀ x₀ (2 * ρ)
  have hWset : closedBox t₀ x₀ (2 * ρ) ⊆ {z | WithLp.toLp 2 z.2 ∈ W} := fun z hz => hSW z hz
  have hv := hTr' T hu hφ.1.1 ((hφ.1.tsupport_subset hS hcl).trans hWset)
  have hF := hTr' T hu hχ.1 ((hχ.tsupport_subset subset_rfl hcl).trans hWset)
  exact shallowBox_chain_of_corr hp1 hp hΩ hWo hΨ hDΨ hMΨ hantiΨ hΦ hDΦ hMΦ hantiΦ hr hflat
    hWsub hΨΦ (hfam t₀ x₀) (hΦk t₀ x₀) hS hcl.measurableSet (fun z hz => hS₀ hz)
    (fun z hz => hz) hSW hc₀ hΛ hφ hΛχ hχ hlam hlamΛ hu hg hs hv hF hx
    (hbox t₀ x₀ S₀ hS₀ hSW hδ hMρ φ hφ χ hχ hχ1 T lam hlam hlam₁.1 u ut ux uxx hu g gt gx hg hbd)

end ReactionDiffusionLib.ParabolicOblique.Assembly

end

/-!
## The estimate input `hest` from the corrected flat piece bounds

Boundary piece of the bounded-domain assembly.

* `ShallowCorrBounds`: for every chart neighbourhood `W` meeting `∂Ω` and every flattening chart
  data, a depth `δ₁ > 0`, a radius `r₀ > 0`, a family of sign-preserving straightenings indexed
  by the base point (constants uniform in the base point), a sign `s = ±1` and chart constants
  with `ShallowCorrBound`.
* `shallowRawBounds_of_corr`: `ShallowCorrBounds ⇒ ShallowRawBounds`.
* `obliqueEstimate_of_shallow_corr`: the input `hest` of
  `parabolic_obliqueRobin_W12p_of_inputs` from the hypotheses of the target theorem and
  `ShallowCorrBounds` (with the ellipticity constant `κ` and the bound `K` of the target
  theorem).

### References

* N. V. Krylov, *Lectures on Elliptic and Parabolic Equations in Sobolev Spaces*, GSM 96,
  §§8.3–8.5 (localisation and flattening of the boundary).
-/

@[expose] public section

namespace ReactionDiffusionLib.ParabolicOblique.Assembly

open MeasureTheory Set Metric ReactionDiffusionLib.Krylov TauCeti.PDE
  ReactionDiffusionLib.ParabolicOblique.ChangeOfVariables
open scoped ENNReal NNReal

variable {d : ℕ}

/-- **The corrected flat piece bounds of all charts.** See the section docstring. -/
def ShallowCorrBounds (p : ℝ≥0∞) (hd : 0 < d) (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (a : ℝ × (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ) (b : Fin d → ℝ × (Fin d → ℝ) → ℝ)
    (c : ℝ × (Fin d → ℝ) → ℝ) (β : Fin d → ℝ × (Fin d → ℝ) → ℝ)
    (γ : ℝ × (Fin d → ℝ) → ℝ) (κ Kb : ℝ) : Prop :=
  ∀ W : Set (EuclideanSpace ℝ (Fin d)), IsOpen W → Bornology.IsBounded W →
    (∃ x ∈ W, x ∈ frontier Ω) → ∀ Ψ DΨ KΨ LΨ MΨ Φ DΦ KΦ LΦ MΦ y₀ r,
    IsFlatChartData p hd Ω W Ψ DΨ KΨ LΨ MΨ Φ DΦ KΦ LΦ MΦ y₀ r →
    ∃ δ₁ : ℝ, 0 < δ₁ ∧ ∃ r₀ : ℝ, 0 < r₀ ∧
    ∃ (Fs Fst : ℝ → (Fin d → ℝ) → ℝ → (Fin d → ℝ) → Fin d → ℝ)
      (DFs : ℝ → (Fin d → ℝ) → ℝ → (Fin d → ℝ) → (Fin d → ℝ) →L[ℝ] (Fin d → ℝ))
      (Ks Ls : ℝ≥0) (Ms Hs : ℝ),
      (∀ t₀ x₀, IsC11Family (Fs t₀ x₀) (DFs t₀ x₀) (Fst t₀ x₀) Ks Ls Ms Hs) ∧
      (∀ t₀ x₀ t x, 0 < Fs t₀ x₀ t x ⟨0, hd⟩ ↔ 0 < x ⟨0, hd⟩) ∧
      ∃ s : ℝ, (s = 1 ∨ s = -1) ∧ ∃ C N Cf b₁ k₁ m₁ : ℝ≥0,
        ShallowCorrBound p Ω W a b c β γ Ψ DΨ LΨ Φ MΦ ⟨0, hd⟩ y₀ r Fs Fst DFs Ls κ Kb s δ₁ r₀
          C N Cf b₁ k₁ m₁

/-- **Raw shallow-box bounds from the corrected flat piece bounds.** -/
theorem shallowRawBounds_of_corr (hd : 0 < d) {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp : p ≠ ∞)
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : IsOpen Ω)
    {a : ℝ × (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ} {b : Fin d → ℝ × (Fin d → ℝ) → ℝ}
    {c : ℝ × (Fin d → ℝ) → ℝ} {β : Fin d → ℝ × (Fin d → ℝ) → ℝ} {γ : ℝ × (Fin d → ℝ) → ℝ}
    {κ Kb : ℝ} (h : ShallowCorrBounds p hd Ω a b c β γ κ Kb) :
    ShallowRawBounds p hd Ω a b c β γ := by
  intro W hWo hWb hx Ψ DΨ KΨ LΨ MΨ Φ DΦ KΦ LΦ MΦ y₀ r hdata
  obtain ⟨δ₁, hδ₁, r₀, hr₀, Fs, Fst, DFs, Ks, Ls, Ms, Hs, hfam, hΦk, s, hs, C, N, Cf, b₁, k₁, m₁,
    hC⟩ := h W hWo hWb hx Ψ DΨ KΨ LΨ MΨ Φ DΦ KΦ LΦ MΦ y₀ r hdata
  obtain ⟨hr, hΨ, hDΨ, hMΨ, hantiΨ, hΦ, hDΦ, hMΦ, hantiΦ, hflat, -, -, hWsub, hΨΦ, hTrBot,
    hTr⟩ := hdata
  exact ⟨δ₁, hδ₁, _, r₀, hr₀, shallowRawBound_of_corr hp1 hp hΩ hWo hΨ hDΨ hMΨ hantiΨ hΦ hDΦ hMΦ
    hantiΦ hr hflat hWsub hΨΦ hTrBot hTr hfam hΦk hs C N Cf b₁ k₁ m₁ hC⟩

/-- **The input `hest` of `parabolic_obliqueRobin_W12p_of_inputs` from the corrected flat piece
bounds.** The binders are those of
`ReactionDiffusionLib.ParabolicOblique.parabolic_obliqueRobin_W12p` (the hypotheses on `β`,
`γ`, `δ`, `θ` are not used by the estimate), followed by
`hcorr : ShallowCorrBounds p hd Ω a b c β γ κ K`. -/
theorem obliqueEstimate_of_shallow_corr (d : ℕ) (hd : 0 < d) {p : ℝ≥0∞} (hp : 1 < p)
    (hp' : p < ∞)
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : IsC11Domain hd Ω)
    {κ K δ θ : ℝ} (hκ : 0 < κ ∧ κ < 1) (hK : 0 ≤ K) (hδ : 0 < δ) (hθ : 1 / 2 < θ ∧ θ ≤ 1)
    (a : ℝ × (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ) (b : Fin d → ℝ × (Fin d → ℝ) → ℝ)
    (c : ℝ × (Fin d → ℝ) → ℝ) (β : Fin d → ℝ × (Fin d → ℝ) → ℝ) (γ : ℝ × (Fin d → ℝ) → ℝ)
    (ha_symm : ∀ z ∈ parabolicCyl Ω ⊥, ∀ i j, a z i j = a z j i)
    (ha_ell : ∀ z ∈ parabolicCyl Ω ⊥, ∀ ξ : Fin d → ℝ,
      κ * ∑ i, ξ i ^ 2 ≤ ∑ i, ∑ j, a z i j * ξ i * ξ j ∧
        ∑ i, ∑ j, a z i j * ξ i * ξ j ≤ κ⁻¹ * ∑ i, ξ i ^ 2)
    (ha_uc : ∀ i j, UniformContinuousOn (fun z => a z i j) (parabolicCyl Ω ⊥))
    (hb_meas : ∀ i, AEMeasurable (b i) (volume.restrict (parabolicCyl Ω ⊥)))
    (hb_bdd : ∀ i, ∀ z ∈ parabolicCyl Ω ⊥, |b i z| ≤ K)
    (hc_meas : AEMeasurable c (volume.restrict (parabolicCyl Ω ⊥)))
    (hc_bdd : ∀ z ∈ parabolicCyl Ω ⊥, |c z| ≤ K)
    (hβ_lipx : ∀ i, ∃ L : ℝ≥0, ∀ t : ℝ, ∀ x ∈ closure Ω, ∀ y ∈ closure Ω,
      |β i (t, WithLp.ofLp x) - β i (t, WithLp.ofLp y)| ≤ L * dist x y)
    (hβ_holt : ∀ i, ∃ L : ℝ≥0, ∀ t s : ℝ, ∀ x ∈ closure Ω,
      |β i (t, WithLp.ofLp x) - β i (s, WithLp.ofLp x)| ≤ L * |t - s| ^ θ)
    (hβ_bdd : ∀ i, ∀ z ∈ closure (parabolicCyl Ω ⊥), |β i z| ≤ K)
    (hγ_lipx : ∃ L : ℝ≥0, ∀ t : ℝ, ∀ x ∈ closure Ω, ∀ y ∈ closure Ω,
      |γ (t, WithLp.ofLp x) - γ (t, WithLp.ofLp y)| ≤ L * dist x y)
    (hγ_holt : ∃ L : ℝ≥0, ∀ t s : ℝ, ∀ x ∈ closure Ω,
      |γ (t, WithLp.ofLp x) - γ (s, WithLp.ofLp x)| ≤ L * |t - s| ^ θ)
    (hγ_bdd : ∀ z ∈ closure (parabolicCyl Ω ⊥), |γ z| ≤ K)
    (hobl : ∀ t : ℝ, ∀ x ∈ frontier Ω,
      δ ≤ |∑ i, β i (t, WithLp.ofLp x) * c1OutwardNormal hd Ω x i|)
    (hcorr : ShallowCorrBounds p hd Ω a b c β γ κ K) :
    ∃ lam1 : ℝ, 0 < lam1 ∧ ∃ N : ℝ≥0, ∀ T : WithBot ℝ, ∀ lam : ℝ, lam1 ≤ lam →
      ObliqueEstimate p (parabolicCyl Ω T) a b c β γ lam N :=
  obliqueEstimate_of_shallow_raw d hd hp hp' hΩ hκ hK hδ hθ a b c β γ ha_symm ha_ell ha_uc
    hb_meas hb_bdd hc_meas hc_bdd hβ_lipx hβ_holt hβ_bdd hγ_lipx hγ_holt hγ_bdd hobl
    (shallowRawBounds_of_corr hd hp.le hp'.ne hΩ.isOpen hcorr)

end ReactionDiffusionLib.ParabolicOblique.Assembly

end
