/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.LamLou.Internal.Ch01KS.ContactPDE
import TauCeti.Analysis.InnerProductSpace.SquaredDistance

/-!
# The parabolic local maximum principle for classical subsolutions (internal)

The parabolic analogue of Gilbarg–Trudinger, Theorem 9.20, for `C²` functions, towards Lam–Lou,
Theorem 1.2.7: "`sup_{Q(X_0,rR)} u ≤ C [(R^{−N−2} ∫_{Q(X_0,R)} (u⁺)^p dX)^{1/p} +
R^{N/(N+1)} ‖f‖_{L^{N+1}(Q(X_0,R))}]`".

Let `u` be `C²` near `B̄_R(c) × [t₁, t₁ + R²]` with `u_t − aⁱʲ ∂ᵢ∂ⱼu − bⁱ ∂ᵢu − c' u ≤ g` on
`O = B_R(c) × (t₁, t₁ + R²]`, `λ‖ξ‖² ≤ aξ·ξ`, `|aᵢⱼ|, ‖b‖, |c'| ≤ Λ`, `R ≤ R₀`. Then for
`(x, t) ∈ B_{rR}(c) × (t₁ + R² − (rR)², t₁ + R²]` and `q = (n + 1)/(j + 1)`:

`u(x, t) ≤ C (R^{−(n+2)/q} (∫_O (u⁺)^q)^{1/q} + R^{n/(n+1)} (∫_O (g⁺)^{n+1})^{1/(n+1)})`

with `C = C(n, λ, Λ, R₀, j, r)`. The proof applies the parabolic Aleksandrov–Bakelman–Pucci–
Krylov–Tso estimate (`TauCeti.PDE.parabolic_abp_measure`) to the localized function
`v = cutoffV c R t₁ j u` at its maximum point, uses `contact_pde_le` on the contact set, and
absorbs the power `M^{j/(j+1)}` (`le_add_rpow_of_pow_le`). No continuity of the coefficients and
no sign of `c'` is used.

## Main statements

* `ReactionDiffusionLib.LamLou.Internal.Ch01KS.classical_lmp`

## References

* D. Gilbarg, N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*,
  2nd ed., Theorem 9.20, pp. 244–246.
* K.-Y. Lam, Y. Lou, *Introduction to Reaction-Diffusion Equations*, Springer 2022, Theorem
  1.2.7, p. 13.
-/

public section

noncomputable section

open InnerProductSpace Matrix Metric MeasureTheory Set TauCeti TauCeti.PDE Function
open scoped ENNReal RealInnerProductSpace

namespace ReactionDiffusionLib.LamLou.Internal.Ch01KS

variable {n : ℕ}

/-- `(a + b)^(k+1) ≤ 2^(k+1) (a^(k+1) + b^(k+1))` for `a, b ≥ 0`. -/
theorem add_pow_le_two_pow_mul {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (k : ℕ) :
    (a + b) ^ (k + 1) ≤ 2 ^ (k + 1) * (a ^ (k + 1) + b ^ (k + 1)) := by
  have h1 : a + b ≤ 2 * max a b := by
    linarith [le_max_left a b, le_max_right a b]
  have h2 : (max a b) ^ (k + 1) ≤ a ^ (k + 1) + b ^ (k + 1) := by
    rcases le_total a b with h | h
    · rw [max_eq_right h]; linarith [pow_nonneg ha (k + 1)]
    · rw [max_eq_left h]; linarith [pow_nonneg hb (k + 1)]
  calc (a + b) ^ (k + 1) ≤ (2 * max a b) ^ (k + 1) :=
        pow_le_pow_left₀ (by positivity) h1 _
    _ = 2 ^ (k + 1) * (max a b) ^ (k + 1) := by rw [mul_pow]
    _ ≤ 2 ^ (k + 1) * (a ^ (k + 1) + b ^ (k + 1)) := by gcongr

/-- The ABP constant `C(n, λ)` of `TauCeti.PDE.parabolic_abp_measure`. -/
def abpConst (n : ℕ) (lam : ℝ) : ℝ :=
  (4 : ℝ) ^ (n + 1) * (2 : ℝ) ^ n /
    ((volume (ball (0 : EuclideanSpace ℝ (Fin n)) 1)).toReal * ((n + 1 : ℕ) : ℝ) ^ (n + 1) *
      lam ^ n)

theorem abpConst_pos {lam : ℝ} (hlam : 0 < lam) : 0 < abpConst n lam := by
  have hω : 0 < (volume (ball (0 : EuclideanSpace ℝ (Fin n)) 1)).toReal :=
    ENNReal.toReal_pos (measure_ball_pos volume _ one_pos).ne' measure_ball_lt_top.ne
  unfold abpConst
  positivity

/-- The coefficient `A = 2 (2j + 2)(8j + 12 + n) Λ' + j + 1` of the cutoff error term. -/
def cutA (n j : ℕ) (Λ' : ℝ) : ℝ :=
  2 * (((2 * j : ℕ) : ℝ) + 2) * (4 * ((2 * j : ℕ) : ℝ) + 12 + n) * Λ' + (j + 1)

/-- **The ABP step.** With `v = cutoffV c R t₁ j u`, `M = max v > 0` attained at `z⋆`, and
`F = g⁺ + A R⁻² M^θ (u⁺)^{1/(j+1)}`:
`M^{n+1} ≤ C₀ Rⁿ 2^{n+1} (∫_O (g⁺)^{n+1} + (A R⁻² M^θ)^{n+1} ∫_O (u⁺)^q)`. -/
theorem abp_step (hn : 0 < n) {lam Λ β γ₀ Λ' R t₁ : ℝ} (hlam : 0 < lam) (hR : 0 < R) (j : ℕ)
    {c : EuclideanSpace ℝ (Fin n)} {u g cc : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    {a : EuclideanSpace ℝ (Fin n) → ℝ → Matrix (Fin n) (Fin n) ℝ}
    {b : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n)}
    (hΛ' : max lam (∑ _i : Fin n, ∑ _j : Fin n, Λ) + β * R + γ₀ * R ^ 2 ≤ Λ')
    (hu : ∀ z ∈ closedBall c R ×ˢ Icc t₁ (t₁ + R ^ 2), ContDiffAt ℝ 2 (uncurry u) z)
    (hell : ∀ z ∈ ball c R ×ˢ Ioc t₁ (t₁ + R ^ 2), ∀ ξ : EuclideanSpace ℝ (Fin n),
      lam * ‖ξ‖ ^ 2 ≤ ∑ i, ∑ k, a z.1 z.2 i k * ξ i * ξ k)
    (hbd : ∀ z ∈ ball c R ×ˢ Ioc t₁ (t₁ + R ^ 2),
      (∀ i k, |a z.1 z.2 i k| ≤ Λ) ∧ ‖b z.1 z.2‖ ≤ β ∧ |cc z.1 z.2| ≤ γ₀)
    (hpde : ∀ z ∈ ball c R ×ˢ Ioc t₁ (t₁ + R ^ 2), deriv (u z.1) z.2 -
        ∑ i, ∑ k, a z.1 z.2 i k * fderiv ℝ (fderiv ℝ (fun x => u x z.2)) z.1
          (EuclideanSpace.single i 1) (EuclideanSpace.single k 1) -
        ∑ i, b z.1 z.2 i * fderiv ℝ (fun x => u x z.2) z.1 (EuclideanSpace.single i 1) -
        cc z.1 z.2 * u z.1 z.2 ≤ g z.1 z.2)
    {zs : EuclideanSpace ℝ (Fin n) × ℝ} (hzs : zs ∈ closedBall c R ×ˢ Icc t₁ (t₁ + R ^ 2))
    (hmax : ∀ z ∈ closedBall c R ×ˢ Icc t₁ (t₁ + R ^ 2),
      cutoffV c R t₁ j u z.1 z.2 ≤ cutoffV c R t₁ j u zs.1 zs.2)
    (hMpos : 0 < cutoffV c R t₁ j u zs.1 zs.2) :
    ENNReal.ofReal (cutoffV c R t₁ j u zs.1 zs.2 ^ (n + 1)) ≤
      ENNReal.ofReal (abpConst n lam * R ^ n) * (2 ^ (n + 1) *
        ((∫⁻ z in ball c R ×ˢ Ioc t₁ (t₁ + R ^ 2),
            ENNReal.ofReal (max (g z.1 z.2) 0 ^ (n + 1))) +
          ENNReal.ofReal ((cutA n j Λ' / R ^ 2 *
            cutoffV c R t₁ j u zs.1 zs.2 ^ ((j : ℝ) / (j + 1))) ^ (n + 1)) *
          ∫⁻ z in ball c R ×ˢ Ioc t₁ (t₁ + R ^ 2),
            ENNReal.ofReal (max (u z.1 z.2) 0 ^ (((n : ℝ) + 1) / (j + 1))))) := by
  set v := cutoffV c R t₁ j u with hv
  set M := v zs.1 zs.2 with hMdef
  set O := ball c R ×ˢ Ioc t₁ (t₁ + R ^ 2) with hO
  set Cyl := closedBall c R ×ˢ Icc t₁ (t₁ + R ^ 2) with hCyl
  set A := cutA n j Λ' with hAdef
  set F : EuclideanSpace ℝ (Fin n) → ℝ → ℝ := fun x t => max (g x t) 0 +
    A / R ^ 2 * M ^ ((j : ℝ) / (j + 1)) * (max (u x t) 0) ^ ((1 : ℝ) / (j + 1)) with hF
  have hΛ'0 : 0 ≤ Λ' := by
    have h1 := le_max_left lam (∑ _i : Fin n, ∑ _j : Fin n, Λ)
    -- `β, γ₀ ≥ 0` is not assumed; use `O` nonempty
    have hz : (c, t₁ + R ^ 2) ∈ O :=
      ⟨mem_ball_self hR, by constructor <;> nlinarith [sq_pos_of_pos hR]⟩
    have hβ : 0 ≤ β := (norm_nonneg _).trans (hbd _ hz).2.1
    have hγ : 0 ≤ γ₀ := (abs_nonneg _).trans (hbd _ hz).2.2
    nlinarith
  have hA0 : 0 ≤ A := by simp only [hAdef, cutA]; positivity
  -- the zero set of `v` on the parabolic boundary
  have hzsO : zs ∈ O := by
    refine ⟨?_, ?_⟩
    · rcases (mem_closedBall.mp hzs.1).lt_or_eq with h | h
      · exact h
      · exfalso
        have := cutoffV_sphere hR j u (t₁ := t₁) (mem_sphere.mpr h) zs.2
        rw [← hv] at this
        linarith
    · refine ⟨lt_of_le_of_ne hzs.2.1 fun h => ?_, hzs.2.2⟩
      have h0 : v zs.1 zs.2 = 0 := by
        rw [hv, show zs.2 = t₁ from h.symm]
        exact cutoffV_bottom j u zs.1
      linarith
  have hABP := parabolic_abp_measure (v := v) (a := fun x t => symmPart (a x t))
    (b := fun _ _ => 0) (f := F) (x₀ := c) (x_star := zs.1) (t_star := zs.2) (B := 0)
    hn hR (by nlinarith [sq_pos_of_pos hR]) hlam le_rfl
    (fun z hz => contDiffAt_cutoffV j (hu z hz))
    (fun x _ => (cutoffV_bottom j u x).le) (fun x hx t _ => (cutoffV_sphere hR j u hx t).le)
    hzsO.1 hzsO.2 hMpos
    (fun z _ => symmPart_isSymm _)
    (fun z hz ξ => by
      rw [sum_symmPart_quad]
      obtain ⟨h1, h2, -⟩ := mem_parabolicUpperContactSet.mp hz.1
      exact hell z ⟨h1, h2⟩ ξ)
    (fun z _ => by simp)
    (fun z hz => contact_pde_le hn hlam j hΛ' hu hell hbd hpde hmax hz)
    (by simp)
  -- from the contact set to `O`, and the pointwise bound of `F^(n+1)`
  set q : ℝ := ((n : ℝ) + 1) / (j + 1) with hq
  set K1 : ℝ := (A / R ^ 2 * M ^ ((j : ℝ) / (j + 1))) ^ (n + 1) with hK1
  have hF0 : ∀ x t, 0 ≤ F x t := fun x t => by simp only [hF]; positivity
  have hpt : ∀ z : EuclideanSpace ℝ (Fin n) × ℝ,
      ENNReal.ofReal ((max (F z.1 z.2) 0) ^ (n + 1)) ≤
        2 ^ (n + 1) * (ENNReal.ofReal (max (g z.1 z.2) 0 ^ (n + 1)) +
          ENNReal.ofReal K1 * ENNReal.ofReal (max (u z.1 z.2) 0 ^ q)) := by
    intro z
    rw [max_eq_left (hF0 _ _)]
    have hu0 : 0 ≤ max (u z.1 z.2) 0 := le_max_right _ _
    have hsplit : (A / R ^ 2 * M ^ ((j : ℝ) / (j + 1)) *
        (max (u z.1 z.2) 0) ^ ((1 : ℝ) / (j + 1))) ^ (n + 1) =
        K1 * max (u z.1 z.2) 0 ^ q := by
      rw [mul_pow, hK1, ← Real.rpow_natCast ((max (u z.1 z.2) 0) ^ ((1 : ℝ) / (j + 1))),
        ← Real.rpow_mul hu0, hq]
      congr 2
      push_cast
      field_simp
    have hb := add_pow_le_two_pow_mul (le_max_right (g z.1 z.2) 0)
      (show 0 ≤ A / R ^ 2 * M ^ ((j : ℝ) / (j + 1)) * (max (u z.1 z.2) 0) ^ ((1 : ℝ) / (j + 1))
        by positivity) n
    rw [hsplit] at hb
    have hK10 : 0 ≤ K1 := by simp only [hK1]; positivity
    rw [← ENNReal.ofReal_mul hK10, ← ENNReal.ofReal_add (by positivity) (by positivity),
      show (2 : ℝ≥0∞) ^ (n + 1) = ENNReal.ofReal (2 ^ (n + 1)) by
        rw [ENNReal.ofReal_pow (by norm_num)]; simp,
      ← ENNReal.ofReal_mul (by positivity)]
    exact ENNReal.ofReal_le_ofReal hb
  have hsub : parabolicUpperContactSet v c R t₁ (t₁ + R ^ 2) ∩ {z | 0 < v z.1 z.2} ⊆ O :=
    fun z hz => by
      obtain ⟨h1, h2, -⟩ := mem_parabolicUpperContactSet.mp hz.1
      exact ⟨h1, h2⟩
  -- measurability of the `u`-part
  have huO : ContinuousOn (uncurry u) O := fun z hz =>
    (hu z ⟨ball_subset_closedBall hz.1, Ioc_subset_Icc_self hz.2⟩).continuousAt.continuousWithinAt
  have hOm : MeasurableSet O := measurableSet_ball.prod measurableSet_Ioc
  have hmeas : AEMeasurable (fun z : EuclideanSpace ℝ (Fin n) × ℝ =>
      ENNReal.ofReal K1 * ENNReal.ofReal (max (u z.1 z.2) 0 ^ q)) (volume.restrict O) := by
    have hq0 : 0 ≤ q := by positivity
    have h1 : ContinuousOn (fun z : EuclideanSpace ℝ (Fin n) × ℝ => max (u z.1 z.2) 0 ^ q) O :=
      ((continuous_id.max continuous_const).comp_continuousOn huO).rpow_const
        fun _ _ => Or.inr hq0
    exact ((h1.aemeasurable hOm).ennreal_ofReal).const_mul _
  calc ENNReal.ofReal (M ^ (n + 1))
      ≤ ENNReal.ofReal (abpConst n lam * R ^ n) *
          ∫⁻ z in parabolicUpperContactSet v c R t₁ (t₁ + R ^ 2) ∩ {z | 0 < v z.1 z.2},
            ENNReal.ofReal ((max (F z.1 z.2) 0) ^ (n + 1)) := by
        simpa [abpConst, mul_comm, mul_assoc, mul_left_comm] using hABP
    _ ≤ ENNReal.ofReal (abpConst n lam * R ^ n) *
          ∫⁻ z in O, ENNReal.ofReal ((max (F z.1 z.2) 0) ^ (n + 1)) := by
        gcongr
    _ ≤ ENNReal.ofReal (abpConst n lam * R ^ n) *
          ∫⁻ z in O, 2 ^ (n + 1) * (ENNReal.ofReal (max (g z.1 z.2) 0 ^ (n + 1)) +
            ENNReal.ofReal K1 * ENNReal.ofReal (max (u z.1 z.2) 0 ^ q)) := by
        gcongr with z
        exact hpt z
    _ = _ := by
        rw [lintegral_const_mul' _ _ (by simp), lintegral_add_right' _ hmeas,
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]

/-- **The parabolic local maximum principle for classical subsolutions.** For
`0 < n`, `λ > 0`, `R₀ > 0`, `j ∈ ℕ`, `0 < r < 1` and `q = (n + 1)/(j + 1)` there is `C > 0` such
that: if `0 < R ≤ R₀`, `u` is `C²` near `B̄_R(c) × [t₁, t₁ + R²]`,
`u_t − aⁱʲ ∂ᵢ∂ⱼu − bⁱ ∂ᵢu − c' u ≤ g` on `O = B_R(c) × (t₁, t₁ + R²]` with `λ‖ξ‖² ≤ aξ·ξ` and
`|aᵢⱼ|, ‖b‖, |c'| ≤ Λ` there, then for `x ∈ B_{rR}(c)`, `t ∈ (t₁ + R² − (rR)², t₁ + R²]`:
`u(x, t) ≤ C (R^{−(n+2)/q} (∫_O (u⁺)^q)^{1/q} + R^{n/(n+1)} (∫_O (g⁺)^{n+1})^{1/(n+1)})`. -/
theorem classical_lmp (hn : 0 < n) {lam Λ R₀ r : ℝ} (hlam : 0 < lam) (hR₀ : 0 < R₀) (j : ℕ)
    (hr0 : 0 < r) (hr1 : r < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ (R t₁ : ℝ) (c : EuclideanSpace ℝ (Fin n))
      (u g cc : EuclideanSpace ℝ (Fin n) → ℝ → ℝ)
      (a : EuclideanSpace ℝ (Fin n) → ℝ → Matrix (Fin n) (Fin n) ℝ)
      (b : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n)), 0 < R → R ≤ R₀ →
      (∀ z ∈ closedBall c R ×ˢ Icc t₁ (t₁ + R ^ 2), ContDiffAt ℝ 2 (uncurry u) z) →
      (∀ z ∈ ball c R ×ˢ Ioc t₁ (t₁ + R ^ 2), ∀ ξ : EuclideanSpace ℝ (Fin n),
        lam * ‖ξ‖ ^ 2 ≤ ∑ i, ∑ k, a z.1 z.2 i k * ξ i * ξ k) →
      (∀ z ∈ ball c R ×ˢ Ioc t₁ (t₁ + R ^ 2),
        (∀ i k, |a z.1 z.2 i k| ≤ Λ) ∧ ‖b z.1 z.2‖ ≤ Λ ∧ |cc z.1 z.2| ≤ Λ) →
      (∀ z ∈ ball c R ×ˢ Ioc t₁ (t₁ + R ^ 2), deriv (u z.1) z.2 -
        ∑ i, ∑ k, a z.1 z.2 i k * fderiv ℝ (fderiv ℝ (fun x => u x z.2)) z.1
          (EuclideanSpace.single i 1) (EuclideanSpace.single k 1) -
        ∑ i, b z.1 z.2 i * fderiv ℝ (fun x => u x z.2) z.1 (EuclideanSpace.single i 1) -
        cc z.1 z.2 * u z.1 z.2 ≤ g z.1 z.2) →
      ∀ x ∈ ball c (r * R), ∀ t ∈ Ioc (t₁ + R ^ 2 - (r * R) ^ 2) (t₁ + R ^ 2),
        ENNReal.ofReal (u x t) ≤ ENNReal.ofReal C *
          (ENNReal.ofReal (R ^ (-((n : ℝ) + 2) / (((n : ℝ) + 1) / (j + 1)))) *
              (∫⁻ z in ball c R ×ˢ Ioc t₁ (t₁ + R ^ 2),
                ENNReal.ofReal (max (u z.1 z.2) 0 ^ (((n : ℝ) + 1) / (j + 1)))) ^
                ((1 : ℝ) / (((n : ℝ) + 1) / (j + 1))) +
            ENNReal.ofReal (R ^ ((n : ℝ) / (n + 1))) *
              (∫⁻ z in ball c R ×ˢ Ioc t₁ (t₁ + R ^ 2),
                ENNReal.ofReal (max (g z.1 z.2) 0 ^ (n + 1))) ^ ((1 : ℝ) / (n + 1))) := by
  set q : ℝ := ((n : ℝ) + 1) / (j + 1) with hq
  have hq0 : 0 < q := by positivity
  set Λ' : ℝ := max lam (∑ _i : Fin n, ∑ _j : Fin n, Λ) + |Λ| * R₀ + |Λ| * R₀ ^ 2 with hΛ'
  set A := cutA n j Λ' with hA
  have hΛ'0 : 0 ≤ Λ' := by
    have := le_max_left lam (∑ _i : Fin n, ∑ _j : Fin n, Λ)
    have : 0 ≤ |Λ| := abs_nonneg _
    positivity
  have hA0 : 0 ≤ A := by simp only [hA, cutA]; positivity
  set C₀ := abpConst n lam with hC₀
  have hC₀0 : 0 < C₀ := abpConst_pos hlam
  set D₀ : ℝ := 2 * (2 ^ (n + 1) * C₀) with hD₀
  have hD₀0 : 0 < D₀ := by positivity
  have hr2 : 0 < 1 - r ^ 2 := by nlinarith
  set κ : ℝ := ((1 - r ^ 2) ^ (3 * j + 3))⁻¹ with hκ
  have hκ0 : 0 < κ := by positivity
  set C : ℝ := κ * (D₀ ^ ((1 : ℝ) / (n + 1)) + (D₀ * A ^ (n + 1)) ^ ((1 : ℝ) / q)) + 1 with hC
  have hC1 : 0 < D₀ ^ ((1 : ℝ) / (n + 1)) := Real.rpow_pos_of_pos hD₀0 _
  have hC2 : 0 ≤ (D₀ * A ^ (n + 1)) ^ ((1 : ℝ) / q) := Real.rpow_nonneg (by positivity) _
  refine ⟨C, by positivity, ?_⟩
  intro R t₁ c u g cc a b hR hRR₀ hu hell hbd hpde x hx t ht
  rcases le_or_gt (u x t) 0 with hux | hux
  · rw [ENNReal.ofReal_eq_zero.mpr hux]; exact zero_le
  set v := cutoffV c R t₁ j u with hv
  set O := ball c R ×ˢ Ioc t₁ (t₁ + R ^ 2) with hO
  set Cyl := closedBall c R ×ˢ Icc t₁ (t₁ + R ^ 2) with hCyl
  -- the maximum of `v` on the closed cylinder
  have hCc : IsCompact Cyl := (isCompact_closedBall c R).prod isCompact_Icc
  have hCne : Cyl.Nonempty :=
    ⟨(c, t₁), ⟨mem_closedBall_self hR.le, le_rfl, by nlinarith [sq_nonneg R]⟩⟩
  have hvc : ContinuousOn (uncurry v) Cyl := fun z hz =>
    (contDiffAt_cutoffV j (hu z hz)).continuousAt.continuousWithinAt
  obtain ⟨zs, hzs, hmaxOn⟩ := hCc.exists_isMaxOn hCne hvc
  have hmax : ∀ z ∈ Cyl, v z.1 z.2 ≤ v zs.1 zs.2 := fun z hz => hmaxOn hz
  set M := v zs.1 zs.2 with hM
  -- the lower bound of the cutoff on the small cylinder
  have hxR : ‖x - c‖ < r * R := mem_ball_iff_norm.mp hx
  have hs : 1 - r ^ 2 ≤ (t - t₁) / R ^ 2 := by
    rw [le_div_iff₀ (by positivity)]; nlinarith [ht.1]
  have hζ : 1 - r ^ 2 ≤ 1 - ‖x - c‖ ^ 2 / R ^ 2 := by
    have : ‖x - c‖ ^ 2 / R ^ 2 ≤ r ^ 2 := by
      rw [div_le_iff₀ (by positivity)]
      nlinarith [norm_nonneg (x - c)]
    linarith
  have hη : (1 - r ^ 2) ^ (3 * j + 3) ≤
      ((t - t₁) / R ^ 2 * (1 - ‖x - c‖ ^ 2 / R ^ 2) ^ 2) ^ (j + 1) := by
    have h3 : (1 - r ^ 2) ^ 3 ≤ (t - t₁) / R ^ 2 * (1 - ‖x - c‖ ^ 2 / R ^ 2) ^ 2 := by
      calc (1 - r ^ 2) ^ 3 = (1 - r ^ 2) * (1 - r ^ 2) ^ 2 := by ring
        _ ≤ _ := mul_le_mul hs (pow_le_pow_left₀ hr2.le hζ 2) (by positivity)
            (hr2.le.trans hs)
    calc (1 - r ^ 2) ^ (3 * j + 3) = ((1 - r ^ 2) ^ 3) ^ (j + 1) := by rw [← pow_mul]; ring_nf
      _ ≤ _ := pow_le_pow_left₀ (by positivity) h3 _
  have hxC : (x, t) ∈ Cyl := ⟨mem_closedBall.mpr (by
      rw [dist_eq_norm]; nlinarith [mul_lt_mul_of_pos_right hr1 hR]),
    ⟨by nlinarith [ht.1, sq_nonneg (r * R), mul_lt_mul_of_pos_right hr1 hR], ht.2⟩⟩
  have hvx : (1 - r ^ 2) ^ (3 * j + 3) * u x t ≤ M := by
    have h1 := hmax (x, t) hxC
    simp only at h1
    rw [show v x t = _ from cutoffV_eq j u x t] at h1
    exact (mul_le_mul_of_nonneg_right hη hux.le).trans h1
  have hMpos : 0 < M := lt_of_lt_of_le (by positivity) hvx
  have huM : u x t ≤ κ * M := by
    rw [hκ, inv_mul_eq_div, le_div_iff₀ (by positivity)]
    linarith
  -- the ABP step
  have hΛR : max lam (∑ _i : Fin n, ∑ _j : Fin n, Λ) + Λ * R + Λ * R ^ 2 ≤ Λ' := by
    have h1 : Λ * R ≤ |Λ| * R₀ :=
      (mul_le_mul_of_nonneg_right (le_abs_self Λ) hR.le).trans
        (mul_le_mul_of_nonneg_left hRR₀ (abs_nonneg _))
    have h2 : Λ * R ^ 2 ≤ |Λ| * R₀ ^ 2 :=
      (mul_le_mul_of_nonneg_right (le_abs_self Λ) (by positivity)).trans
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hR.le hRR₀ 2) (abs_nonneg _))
    simp only [hΛ']
    linarith
  have habp := abp_step hn hlam hR j hΛR hu hell hbd hpde hzs hmax hMpos
  set Ig := ∫⁻ z in O, ENNReal.ofReal (max (g z.1 z.2) 0 ^ (n + 1)) with hIg
  set Iu := ∫⁻ z in O, ENNReal.ofReal (max (u z.1 z.2) 0 ^ q) with hIu
  have hRa : 0 < R ^ (-((n : ℝ) + 2) / q) := Real.rpow_pos_of_pos hR _
  have hRb : 0 < R ^ ((n : ℝ) / (n + 1)) := Real.rpow_pos_of_pos hR _
  by_cases htop : Ig = ⊤ ∨ Iu = ⊤
  · have hCpos : ENNReal.ofReal C ≠ 0 := by
      rw [Ne, ENNReal.ofReal_eq_zero, not_le]; positivity
    rcases htop with h | h
    · rw [h, ENNReal.top_rpow_of_pos (by positivity),
        ENNReal.mul_top (by rw [Ne, ENNReal.ofReal_eq_zero, not_le]; exact hRb), add_top,
        ENNReal.mul_top hCpos]
      exact le_top
    · rw [h, ENNReal.top_rpow_of_pos (by positivity),
        ENNReal.mul_top (by rw [Ne, ENNReal.ofReal_eq_zero, not_le]; exact hRa), top_add,
        ENNReal.mul_top hCpos]
      exact le_top
  simp only [not_or] at htop
  obtain ⟨hIgt, hIut⟩ := htop
  set ig := Ig.toReal with hig
  set iu := Iu.toReal with hiu
  have hig0 : 0 ≤ ig := ENNReal.toReal_nonneg
  have hiu0 : 0 ≤ iu := ENNReal.toReal_nonneg
  have hIg' : Ig = ENNReal.ofReal ig := (ENNReal.ofReal_toReal hIgt).symm
  have hIu' : Iu = ENNReal.ofReal iu := (ENNReal.ofReal_toReal hIut).symm
  set E : ℝ := (A / R ^ 2) ^ (n + 1) with hE
  set P : ℝ := M ^ ((j : ℝ) / (j + 1) * (n + 1)) with hP
  have hK1 : (A / R ^ 2 * M ^ ((j : ℝ) / (j + 1))) ^ (n + 1) = E * P := by
    rw [mul_pow, hE, hP, ← Real.rpow_natCast (M ^ ((j : ℝ) / (j + 1))),
      ← Real.rpow_mul hMpos.le]
    push_cast; ring_nf
  have hE0 : 0 ≤ E := by positivity
  have hP0 : 0 ≤ P := Real.rpow_nonneg hMpos.le _
  set D : ℝ := C₀ * R ^ n * 2 ^ (n + 1) with hD
  have hD0 : 0 ≤ D := by positivity
  have hreal : M ^ (n + 1) ≤ D * (ig + E * P * iu) := by
    rw [hIg', hIu', hK1] at habp
    have h2 : (2 : ℝ≥0∞) ^ (n + 1) = ENNReal.ofReal (2 ^ (n + 1)) := by
      rw [ENNReal.ofReal_pow (by norm_num)]; simp
    rw [h2, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add hig0 (by positivity),
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)] at habp
    have := (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp habp
    calc M ^ (n + 1) ≤ C₀ * R ^ n * (2 ^ (n + 1) * (ig + E * P * iu)) := by
          simpa [mul_assoc] using this
      _ = D * (ig + E * P * iu) := by rw [hD]; ring
  have habs := le_add_rpow_of_pow_le hMpos.le hD0 hE0 hig0 hiu0 hreal
  -- the powers of `R`
  have e1 : (2 * D * ig) ^ ((1 : ℝ) / (n + 1)) =
      D₀ ^ ((1 : ℝ) / (n + 1)) * R ^ ((n : ℝ) / (n + 1)) * ig ^ ((1 : ℝ) / (n + 1)) := by
    have : 2 * D * ig = D₀ * R ^ n * ig := by rw [hD, hD₀]; ring
    rw [this, Real.mul_rpow (by positivity) hig0, Real.mul_rpow hD₀0.le (by positivity),
      ← Real.rpow_natCast R n, ← Real.rpow_mul hR.le]
    congr 3
    field_simp
  have e2 : (2 * D * E * iu) ^ ((1 : ℝ) / q) =
      (D₀ * A ^ (n + 1)) ^ ((1 : ℝ) / q) * R ^ (-((n : ℝ) + 2) / q) *
        iu ^ ((1 : ℝ) / q) := by
    have hRpow : R ^ n * (1 / (R ^ 2) ^ (n + 1)) = R ^ (-((n : ℝ) + 2)) := by
      have h1 : R ^ (-((n : ℝ) + 2)) = 1 / R ^ (n + 2) := by
        rw [Real.rpow_neg hR.le, show ((n : ℝ) + 2) = ((n + 2 : ℕ) : ℝ) by push_cast; ring,
          Real.rpow_natCast, one_div]
      rw [h1]
      field_simp
      ring
    have : 2 * D * E * iu = D₀ * A ^ (n + 1) * R ^ (-((n : ℝ) + 2)) * iu := by
      rw [← hRpow, hD, hD₀, hE, div_pow]
      ring
    rw [this, Real.mul_rpow (by positivity) hiu0,
      Real.mul_rpow (by positivity) (Real.rpow_nonneg hR.le _), ← Real.rpow_mul hR.le]
    congr 3
    ring
  rw [e1, e2, mul_assoc, mul_assoc] at habs
  -- conclusion
  have hfin : u x t ≤ C * (R ^ (-((n : ℝ) + 2) / q) * iu ^ ((1 : ℝ) / q) +
      R ^ ((n : ℝ) / (n + 1)) * ig ^ ((1 : ℝ) / (n + 1))) := by
    set X := R ^ (-((n : ℝ) + 2) / q) * iu ^ ((1 : ℝ) / q) with hXdef
    set Y := R ^ ((n : ℝ) / (n + 1)) * ig ^ ((1 : ℝ) / (n + 1)) with hYdef
    set d₀ := D₀ ^ ((1 : ℝ) / (n + 1))
    set d₁ := (D₀ * A ^ (n + 1)) ^ ((1 : ℝ) / q)
    have hX : 0 ≤ X := mul_nonneg hRa.le (Real.rpow_nonneg hiu0 _)
    have hY : 0 ≤ Y := mul_nonneg hRb.le (Real.rpow_nonneg hig0 _)
    have hk0 : 0 ≤ κ * d₀ := mul_nonneg hκ0.le hC1.le
    have hk1 : 0 ≤ κ * d₁ := mul_nonneg hκ0.le hC2
    have hCe : C = κ * d₀ + κ * d₁ + 1 := by rw [hC]; ring
    calc u x t ≤ κ * M := huM
      _ ≤ κ * (d₀ * Y + d₁ * X) := mul_le_mul_of_nonneg_left habs hκ0.le
      _ = (κ * d₀) * Y + (κ * d₁) * X := by ring
      _ ≤ C * Y + C * X := by
          rw [hCe]
          exact add_le_add (mul_le_mul_of_nonneg_right (by linarith) hY)
            (mul_le_mul_of_nonneg_right (by linarith) hX)
      _ = C * (X + Y) := by ring
  rw [hIu', hIg', ENNReal.ofReal_rpow_of_nonneg hiu0 (by positivity),
    ENNReal.ofReal_rpow_of_nonneg hig0 (by positivity),
    ← ENNReal.ofReal_mul hRa.le, ← ENNReal.ofReal_mul hRb.le,
    ← ENNReal.ofReal_add (mul_nonneg hRa.le (Real.rpow_nonneg hiu0 _))
      (mul_nonneg hRb.le (Real.rpow_nonneg hig0 _)),
    ← ENNReal.ofReal_mul (by positivity)]
  exact ENNReal.ofReal_le_ofReal hfin

end ReactionDiffusionLib.LamLou.Internal.Ch01KS

end
