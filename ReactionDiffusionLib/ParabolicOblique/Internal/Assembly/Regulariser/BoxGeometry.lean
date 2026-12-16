/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.ParabolicOblique.Internal.Assembly.Estimate.BoxGeometry
public import ReactionDiffusionLib.ParabolicOblique.Internal.Assembly.Estimate.ChartNormalisation
public import ReactionDiffusionLib.ParabolicOblique.Internal.Assembly.Regulariser.BackOperator
public import ReactionDiffusionLib.ParabolicOblique.Internal.Assembly.Regulariser.ChartCover
public import ReactionDiffusionLib.ParabolicOblique.Internal.Assembly.Regulariser.ChartGeometry
public import ReactionDiffusionLib.ParabolicOblique.Internal.BoundaryStraightening.ScaleMollifierC1
public import ReactionDiffusionLib.ParabolicOblique.Internal.GlobalStraightening.StraightenGlobInv
public import ReactionDiffusionLib.ParabolicOblique.Internal.GlobalStraightening.StraightenGlobal
public import ReactionDiffusionLib.ParabolicOblique.Internal.GlobalStraightening.StraightenWitness

/-!
# Per-box geometry of a flattening chart pair

Elementary facts on the flat set of a boundary box, its geometric conditions, and the
per-box geometry of every flattening chart pair.

Sections, in dependency order (each keeps its own docstring, `open`s and
`variable`s):

* Elementary facts on the flat set of a boundary box
* The geometric conditions of `ChartBoxGeom` for one box
* The chart interface of a flattening chart pair from the coefficient hypotheses
* The per-box geometry of every flattening chart pair

## References

* N. V. Krylov, *Lectures on Elliptic and Parabolic Equations in Sobolev Spaces*, Graduate
  Studies in Mathematics 96, AMS, 2008.
-/

/-!
## Elementary facts on the flat set of a boundary box

Helpers for the per-box geometry `ChartBoxGeom` of a flattening chart pair `(Ψ, Φ)` on `W`
and a straightening family `Φ̃`:

* `mul_abs_le_abs_straightenGlob_zero`: `c |x_0| ≤ |Φ̃(t, x)_0|` when `1 + V¹ ≥ c` (the normal
  component of `Φ̃` is `x_0` times a convex combination of values `≥ c`); in particular `Φ̃`
  maps `{x_0 = 0}` into itself, and a point of the flat set is as deep as its image;
* `dist_apply_le_of_isC11Family`: `|Φ(t, x) − Φ(s, y)| ≤ (M + H) |(t, x) − (s, y)|`;
* `fderiv_comp_apply_eq_of_leftInvOn`: `DΦ(Ψ y) (DΨ(y) v) = v` where `Φ ∘ Ψ = id` near `y`;
* `dist_reflZ_self_le`: `|z − ρ_k z| ≤ 2 |z^k|`;
* `chartFlatSet_facts`: a point `e` of the flat set `E` of the box lies in `{e_0 > 0}`, at
  time distance `≤ r` from the box time `q_0 r`, and `x_e = Ψ(Φ̃ e)` is a box point with
  `Φ(x_e) = Φ̃(e)`;
* `flat_near_facts`: a point `v` within `δ_m / (M_Ψ + 1)` of `Φ(x)`, `x` deep in `W`, lies in
  `B_{r_c/4}(y₀)`, is mapped into `Ω` by `Ψ` if `v_0 > 0`, and every `y` with `Φ y = v` lies
  within `δ_m` of `x`.

### References

* N. V. Krylov, *Lectures on Elliptic and Parabolic Equations in Sobolev Spaces*, GSM 96,
  §§8.4–8.5 (flattening the boundary and the regularizer).
-/

@[expose] public section

namespace ReactionDiffusionLib.ParabolicOblique.Assembly

open MeasureTheory Filter Topology Set Metric ReactionDiffusionLib.Krylov
  ReactionDiffusionLib.ParabolicOblique.BoundaryStraightening
  ReactionDiffusionLib.ParabolicOblique.ChangeOfVariables
  ReactionDiffusionLib.ParabolicOblique.HalfSpaceNeumann
  ReactionDiffusionLib.ParabolicOblique.Flatten
open scoped ENNReal NNReal

variable {n : ℕ}

/-- **Depth is preserved by the straightening up to the factor `c`.** -/
theorem mul_abs_le_abs_straightenGlob_zero {ψ V1 : ℝ × EuclideanSpace ℝ (Fin n) → ℝ}
    {V' : Fin n → ℝ × EuclideanSpace ℝ (Fin n) → ℝ} (hψ1 : ∫ q, ψ q = 1)
    (hψ0 : ∀ q, 0 ≤ ψ q) {θ K L H : ℝ} (hV : IsBoundaryCoeff θ K L H V1)
    (hV' : ∀ j, IsBoundaryCoeff θ K L H (V' j)) (hθ : 0 < θ) (hψ : ContDiff ℝ 1 ψ)
    (hψc : HasCompactSupport ψ) {c : ℝ} (hc : ∀ q, c ≤ 1 + V1 q) (r τ t₀ : ℝ)
    (y₀ : EuclideanSpace ℝ (Fin n)) (t : ℝ) (x : Fin (n + 1) → ℝ) :
    c * |x 0| ≤ |straightenGlob ψ V1 V' r τ t₀ y₀ t x 0| := by
  rw [straightenGlob_zero hψ1 hV hV' hθ hψ hψc]
  set χ := cutoffAt (finBdry y₀) r x
  have hχ0 : 0 ≤ χ := cutoffAt_nonneg _ _ _
  have hχ1 : χ ≤ 1 := cutoffAt_le_one _ _ _
  have h1 := hc (t₀, y₀)
  have h2 := le_one_add_extNormal hV hθ hψ.continuous hψc hψ0 hψ1 hc (tclamp t₀ τ t) |x 0|
    (finToProd n x).2
  have hF : c ≤ (1 - χ) * (1 + V1 (t₀, y₀)) +
      χ * (1 + scaleMollify ψ V1 (tclamp t₀ τ t) |x 0| (finToProd n x).2) := by
    nlinarith [mul_le_mul_of_nonneg_left h1 (by linarith : (0 : ℝ) ≤ 1 - χ),
      mul_le_mul_of_nonneg_left h2 hχ0]
  rw [abs_mul, mul_comm c]
  exact mul_le_mul_of_nonneg_left (hF.trans (le_abs_self _)) (abs_nonneg _)

section General

variable {d : ℕ}

/-- **A `C^{1,1}` family is Lipschitz on space-time** with constant `M + H`. -/
theorem dist_apply_le_of_isC11Family {Φ Φt : ℝ → (Fin d → ℝ) → Fin d → ℝ}
    {DΦ : ℝ → (Fin d → ℝ) → (Fin d → ℝ) →L[ℝ] (Fin d → ℝ)} {K L : ℝ≥0} {M H : ℝ}
    (hfam : IsC11Family Φ DΦ Φt K L M H) (z z' : ℝ × (Fin d → ℝ)) :
    dist (Φ z.1 z.2) (Φ z'.1 z'.2) ≤ (M + H) * dist z z' := by
  have hM := hfam.M_nonneg
  have hH := hfam.H_nonneg
  have hz1 : dist z.1 z'.1 ≤ dist z z' := by rw [Prod.dist_eq]; exact le_max_left _ _
  have hz2 : dist z.2 z'.2 ≤ dist z z' := by rw [Prod.dist_eq]; exact le_max_right _ _
  calc dist (Φ z.1 z.2) (Φ z'.1 z'.2)
      ≤ dist (Φ z.1 z.2) (Φ z.1 z'.2) + dist (Φ z.1 z'.2) (Φ z'.1 z'.2) :=
        dist_triangle _ _ _
    _ ≤ M * dist z.2 z'.2 + H * dist z.1 z'.1 := by
        refine add_le_add ?_ ?_
        · rw [dist_eq_norm, dist_eq_norm]
          exact hfam.norm_sub_le z.1 z.2 z'.2
        · rw [dist_eq_norm, Real.dist_eq]
          exact hfam.lip_time z.1 z'.1 z'.2
    _ ≤ M * dist z z' + H * dist z z' := by gcongr
    _ = (M + H) * dist z z' := by ring

/-- **Derivative of a local left inverse.** If `Φ ∘ Ψ = id` on an open set containing `y`,
then `DΦ(Ψ y) ∘ DΨ(y) = id`. -/
theorem fderiv_comp_apply_eq_of_leftInvOn {Ψ Φ : (Fin d → ℝ) → Fin d → ℝ}
    {DΨ DΦ : (Fin d → ℝ) → (Fin d → ℝ) →L[ℝ] (Fin d → ℝ)}
    (hΨ : ∀ y, HasFDerivAt Ψ (DΨ y) y) (hΦ : ∀ x, HasFDerivAt Φ (DΦ x) x)
    {U : Set (Fin d → ℝ)} (hU : IsOpen U) (hΦΨ : ∀ y ∈ U, Φ (Ψ y) = y) {y : Fin d → ℝ}
    (hy : y ∈ U) (v : Fin d → ℝ) : DΦ (Ψ y) (DΨ y v) = v := by
  have h1 : HasFDerivAt (Φ ∘ Ψ) ((DΦ (Ψ y)).comp (DΨ y)) y := (hΦ (Ψ y)).comp y (hΨ y)
  have hev : (Φ ∘ Ψ) =ᶠ[𝓝 y] id :=
    Filter.eventually_of_mem (hU.mem_nhds hy) fun x hx => hΦΨ x hx
  have h2 : HasFDerivAt (Φ ∘ Ψ) (ContinuousLinearMap.id ℝ (Fin d → ℝ)) y :=
    (hasFDerivAt_id y).congr_of_eventuallyEq hev
  have h3 := h1.unique h2
  have := congrArg (fun f : (Fin d → ℝ) →L[ℝ] (Fin d → ℝ) => f v) h3
  simpa using this

/-- `|z − ρ_k z| ≤ 2 |z^k|`. -/
theorem dist_reflZ_self_le (k : Fin d) (z : ℝ × (Fin d → ℝ)) :
    dist (reflZ k z) z ≤ 2 * |z.2 k| := by
  rw [Prod.dist_eq]
  refine max_le (by simp [reflZ]) ((dist_pi_le_iff (by positivity)).2 fun i => ?_)
  rw [reflZ_apply_snd]
  split_ifs with hi
  · subst hi
    rw [Real.dist_eq, show -z.2 i - z.2 i = -(2 * z.2 i) by ring, abs_neg, abs_mul,
      abs_two]
  · rw [dist_self]
    positivity

end General

/-- **The points of the flat set of a box.** -/
theorem chartFlatSet_facts {Ψ Φ : (Fin (n + 1) → ℝ) → Fin (n + 1) → ℝ} {LΨ : ℝ≥0}
    (hΨanti : AntilipschitzWith LΨ Ψ) {W : Set (EuclideanSpace ℝ (Fin (n + 1)))}
    (hΨΦ : ∀ x ∈ W, Ψ (Φ (WithLp.ofLp x)) = WithLp.ofLp x)
    {Φs : ℝ → (Fin (n + 1) → ℝ) → Fin (n + 1) → ℝ} {T : WithBot ℝ} {r : ℝ} (hr : 0 < r)
    {q : ℤ × (Fin (n + 1) → ℤ)} (hbW : ∀ x ∈ latSpBox r q, WithLp.toLp 2 x ∈ W)
    {e : ℝ × (Fin (n + 1) → ℝ)} (he : e ∈ chartFlatSet Ψ Φs T r q) :
    0 < e.2 0 ∧ |e.1 - q.1 * r| ≤ r ∧ Ψ (Φs e.1 e.2) ∈ latSpBox r q ∧
      Φ (Ψ (Φs e.1 e.2)) = Φs e.1 e.2 := by
  obtain ⟨hN, hB⟩ := he
  have hx : Ψ (Φs e.1 e.2) ∈ latSpBox r q := snd_mem_latSpBox hB
  refine ⟨hN.2, ?_, hx, ?_⟩
  · have h1 : ⌊e.1 / r⌋ = q.1 := by
      have := congrArg Prod.fst (show latIdx r (spaceMap Ψ (timeMap Φs e)) = q from hB)
      simpa [latIdx, spaceMap, timeMap] using this
    have f1 := Int.floor_le (e.1 / r)
    have f2 := Int.lt_floor_add_one (e.1 / r)
    rw [h1] at f1 f2
    rw [le_div_iff₀ hr] at f1
    rw [div_lt_iff₀ hr] at f2
    rw [abs_le]
    constructor <;> nlinarith
  · apply hΨanti.injective
    have := hΨΦ (WithLp.toLp 2 (Ψ (Φs e.1 e.2))) (hbW _ hx)
    simpa using this

/-- **Points near the flat image of a deep point.** -/
theorem flat_near_facts {Ω W : Set (EuclideanSpace ℝ (Fin (n + 1)))}
    {Ψ Φ : (Fin (n + 1) → ℝ) → Fin (n + 1) → ℝ}
    {DΨ : (Fin (n + 1) → ℝ) → (Fin (n + 1) → ℝ) →L[ℝ] (Fin (n + 1) → ℝ)} {MΨ : ℝ}
    {LΦ : ℝ≥0} (hΨ : ∀ y, HasFDerivAt Ψ (DΨ y) y) (hM : ∀ y, ‖DΨ y‖ ≤ MΨ)
    (hantiΦ : AntilipschitzWith LΦ Φ) {y₀ : Fin (n + 1) → ℝ} {rc : ℝ}
    (hflat : ∀ y ∈ ball y₀ rc, WithLp.toLp 2 (Ψ y) ∈ Ω ↔ 0 < y ⟨0, n.succ_pos⟩)
    (hΦΨ : ∀ y ∈ ball y₀ rc, Φ (Ψ y) = y)
    (hWsub : ∀ y, WithLp.toLp 2 (Ψ y) ∈ W → y ∈ ball y₀ (rc / 4))
    (hΨΦ : ∀ x ∈ W, Ψ (Φ (WithLp.ofLp x)) = WithLp.ofLp x) {δm : ℝ} (hδm : 0 < δm)
    {x : Fin (n + 1) → ℝ} (hx : ∀ z : Fin (n + 1) → ℝ, dist z x ≤ δm → WithLp.toLp 2 z ∈ W)
    {v : Fin (n + 1) → ℝ} (hv : dist v (Φ x) ≤ δm / (MΨ + 1)) :
    v ∈ ball y₀ (rc / 4) ∧ v ∈ ball y₀ rc ∧ (0 < v 0 → WithLp.toLp 2 (Ψ v) ∈ Ω) ∧
      ∀ y, Φ y = v → dist y x ≤ δm := by
  have hM0 : 0 ≤ MΨ := (norm_nonneg _).trans (hM 0)
  have hb := mem_ball_of_flat_near hWsub hΨΦ hΨ hM hδm hx hv
  have hrc : 0 < rc := by
    have := (dist_nonneg).trans_lt (mem_ball.1 hb)
    linarith
  have hvr : v ∈ ball y₀ rc := ball_subset_ball (by linarith) hb
  refine ⟨hb, hvr, fun h => (hflat v hvr).2 h, fun y hy => ?_⟩
  have hid : Ψ (Φ x) = x := hΨΦ _ (hx x (by rw [dist_self]; exact hδm.le))
  have hyv : Ψ v = y := hantiΦ.injective (by rw [hΦΨ v hvr, hy])
  rw [← hyv, dist_eq_norm]
  conv_lhs => rw [← hid]
  refine (norm_sub_le_of_fderiv_le hΨ hM v (Φ x)).trans ?_
  rw [← dist_eq_norm]
  calc MΨ * dist v (Φ x) ≤ MΨ * (δm / (MΨ + 1)) := mul_le_mul_of_nonneg_left hv hM0
    _ ≤ δm := by
      rw [mul_div_assoc', div_le_iff₀ (by linarith)]
      nlinarith

end ReactionDiffusionLib.ParabolicOblique.Assembly

end

/-!
## The geometric conditions of `ChartBoxGeom` for one box

For a flattening chart pair `(Ψ, Φ)` on `W`, a lattice box `latSpBox r q` meeting `Ω` and `Ωᶜ`
whose `δ_m`-neighbourhood lies in `W`, an anchor `x₀` of the box, and a `C^{1,1}` family `Φ̃`
(onto, sign preserving, `c₀ |x_0| ≤ |Φ̃(t, x)_0|`) fixing the boundary point
`A = (0, Φ(x₀)′)` for `|t − q_0 r| ≤ τ`, the flat set `E` of the box satisfies, when `r` is small
compared with the chart constants (explicit linear conditions):

* `E ⊆ B_{1/4}(q_0 r, A)`;
* the cylinder condition `hgeo′` of `ChartBoxGeom`;
* the nearness condition `hnear` of `ChartBoxGeom` (including the reflected half of
  `symThick 0 E (2δ)`, through `c₀ |e_0| ≤ |Φ(x_e)_0| ≤ 3 M_Φ r`);
* for the points `z` of the `2δ`-neighbourhood of `E` with `z_0 > 0`: the straightening
  cylinder bounds, `Φ̃(z) ∈ B_{r_c}(y₀)`, `Ψ(Φ̃ z) ∈ Ω`, and the distance of the back-mapped
  points to those of `E` (inputs of the oscillation bound).

### References

* N. V. Krylov, *Lectures on Elliptic and Parabolic Equations in Sobolev Spaces*, GSM 96,
  §§8.4–8.5 (flattening the boundary and the regularizer).
-/

@[expose] public section

namespace ReactionDiffusionLib.ParabolicOblique.Assembly

open MeasureTheory Filter Topology Set Metric ReactionDiffusionLib.Krylov
  ReactionDiffusionLib.ParabolicOblique.BoundaryStraightening
  ReactionDiffusionLib.ParabolicOblique.ChangeOfVariables
  ReactionDiffusionLib.ParabolicOblique.HalfSpaceNeumann
  ReactionDiffusionLib.ParabolicOblique.Flatten
open scoped ENNReal NNReal

variable {n : ℕ}

/-- **The geometric conditions of one box** (see the section docstring). -/
theorem box_flat_geometry {Ω W : Set (EuclideanSpace ℝ (Fin (n + 1)))}
    {Ψ Φ : (Fin (n + 1) → ℝ) → Fin (n + 1) → ℝ}
    {DΨ DΦ : (Fin (n + 1) → ℝ) → (Fin (n + 1) → ℝ) →L[ℝ] (Fin (n + 1) → ℝ)} {MΨ MΦ : ℝ}
    {LΨ LΦ : ℝ≥0} (hΨ : ∀ y, HasFDerivAt Ψ (DΨ y) y) (hM : ∀ y, ‖DΨ y‖ ≤ MΨ)
    (hanti : AntilipschitzWith LΨ Ψ) (hΦ : ∀ x, HasFDerivAt Φ (DΦ x) x)
    (hMΦ : ∀ x, ‖DΦ x‖ ≤ MΦ) (hantiΦ : AntilipschitzWith LΦ Φ) {y₀ : Fin (n + 1) → ℝ}
    {rc : ℝ} (hflat : ∀ y ∈ ball y₀ rc, WithLp.toLp 2 (Ψ y) ∈ Ω ↔ 0 < y ⟨0, n.succ_pos⟩)
    (hΦΨ : ∀ y ∈ ball y₀ rc, Φ (Ψ y) = y)
    (hWsub : ∀ y, WithLp.toLp 2 (Ψ y) ∈ W → y ∈ ball y₀ (rc / 4))
    (hΨΦ : ∀ x ∈ W, Ψ (Φ (WithLp.ofLp x)) = WithLp.ofLp x)
    {Φs Φst : ℝ → (Fin (n + 1) → ℝ) → Fin (n + 1) → ℝ}
    {DΦs : ℝ → (Fin (n + 1) → ℝ) → (Fin (n + 1) → ℝ) →L[ℝ] (Fin (n + 1) → ℝ)}
    {K₁ L₁ : ℝ≥0} {M₁ H₁ : ℝ} (hfam : IsC11Family Φs DΦs Φst K₁ L₁ M₁ H₁)
    (hsurj : ∀ t y, Φs t (invFam Φs t y) = y)
    (hsign : ∀ t y, 0 < invFam Φs t y 0 ↔ 0 < y 0) {c₀ : ℝ} (hc₀ : 0 < c₀)
    (hlow : ∀ t x, c₀ * |x 0| ≤ |Φs t x 0|) {r : ℝ} (hr : 0 < r)
    {q : ℤ × (Fin (n + 1) → ℤ)} {δm : ℝ} (hδm : 0 < δm)
    (hin : ∃ x ∈ latSpBox r q, WithLp.toLp 2 x ∈ Ω)
    (hout : ∃ x ∈ latSpBox r q, WithLp.toLp 2 x ∉ Ω)
    (hbW : ∀ y : Fin (n + 1) → ℝ, (∃ x ∈ latSpBox r q, dist y x ≤ δm) → WithLp.toLp 2 y ∈ W)
    {x₀ : Fin (n + 1) → ℝ} (hx₀ : x₀ ∈ latSpBox r q) {τ rs : ℝ}
    (hfix : ∀ t, |t - q.1 * r| ≤ τ → Φs t (finBdry (WithLp.toLp 2 (Fin.tail (Φ x₀)))) =
      finBdry (WithLp.toLp 2 (Fin.tail (Φ x₀))))
    {LB : ℝ} (hLB : 1 ≤ LB) (h3τ : 3 * r ≤ τ) (h38 : 3 * r ≤ 1 / 8)
    (hL8 : L₁ * (6 * MΦ * r) ≤ 1 / 8) (hLrs : (1 + 6 * L₁ * MΦ) * r < rs)
    (hPrs : (M₁ + H₁ + 6 * MΦ) * r < rs)
    (hPδ : (2 * (M₁ + H₁) + 3 * MΦ) * r ≤ δm / (MΨ + 1))
    (hPδ' : (M₁ + H₁) * ((1 + 6 * MΦ / c₀) * r) ≤ δm / (MΨ + 1)) (T : WithBot ℝ) :
    (∀ y ∈ chartFlatSet Ψ Φs T r q,
      y ∈ ball ((q.1 : ℝ) * r, finBdry (WithLp.toLp 2 (Fin.tail (Φ x₀)))) (1 / 4)) ∧
    (∀ z ∈ neumannCyl (0 : Fin (n + 1)) T,
      ((|z.1 - q.1 * r| ≤ τ ∧
          dist (Function.update z.2 0 0) (finBdry (WithLp.toLp 2 (Fin.tail (Φ x₀)))) < rs) ∧
          Function.update z.2 0 0 ∈ closedBall y₀ (rc / 4) ∧ z.2 ∈ closedBall y₀ (rc / 4)) ∨
        timeMap (invFam Φs) z ∉ symThick 0 (chartFlatSet Ψ Φs T r q) (2 * deltaFlat LB r)) ∧
    (∀ (t : ℝ) (y : Fin (n + 1) → ℝ),
      timeMap (invFam Φs) (t, Φ y) ∈ symThick 0 (chartFlatSet Ψ Φs T r q) (2 * deltaFlat LB r) →
        ∃ x ∈ latSpBox r q, dist y x ≤ δm) ∧
    ∀ z ∈ thickening (2 * deltaFlat LB r) (chartFlatSet Ψ Φs T r q), 0 < z.2 0 →
      (|z.1 - q.1 * r| ≤ 2 * r ∧ |z.1 - q.1 * r| ≤ τ ∧
        dist z.2 (finBdry (WithLp.toLp 2 (Fin.tail (Φ x₀)))) ≤ (1 + 6 * L₁ * MΦ) * r ∧
        dist z.2 (finBdry (WithLp.toLp 2 (Fin.tail (Φ x₀)))) < rs) ∧
      Φs z.1 z.2 ∈ ball y₀ rc ∧ WithLp.toLp 2 (Ψ (Φs z.1 z.2)) ∈ Ω ∧
      ∀ w ∈ chartFlatSet Ψ Φs T r q, |z.1 - w.1| ≤ 3 * r ∧
        dist (Ψ (Φs z.1 z.2)) (Ψ (Φs w.1 w.2)) ≤ (MΨ * (M₁ + H₁) + 3) * r := by
  have hP0 : 0 ≤ M₁ + H₁ := add_nonneg hfam.M_nonneg hfam.H_nonneg
  have hMΦ0 : 0 ≤ MΦ := (norm_nonneg _).trans (hMΦ 0)
  have hMΨ0 : 0 ≤ MΨ := (norm_nonneg _).trans (hM 0)
  have hL0 : (0 : ℝ) ≤ L₁ := L₁.2
  have hδ2 : 2 * deltaFlat LB r ≤ r := by
    unfold deltaFlat
    rw [show 2 * (r / (2 * LB)) = r / LB by field_simp]
    exact div_le_self hr.le hLB
  set E := chartFlatSet Ψ Φs T r q with hE
  set A := finBdry (WithLp.toLp 2 (Fin.tail (Φ x₀))) with hA
  set t₀ : ℝ := (q.1 : ℝ) * r with ht₀
  have hA0 : A 0 = 0 := finBdry_zero _
  have hAu : A = Function.update (Φ x₀) 0 0 := finBdry_tail_eq_update _
  have hboxW : ∀ x ∈ latSpBox r q, WithLp.toLp 2 x ∈ W := fun x hx =>
    hbW x ⟨x, hx, by rw [dist_self]; exact hδm.le⟩
  have hdeep : ∀ x ∈ latSpBox r q, ∀ z : Fin (n + 1) → ℝ, dist z x ≤ δm →
      WithLp.toLp 2 z ∈ W := fun x hx z hz => hbW z ⟨x, hx, hz⟩
  obtain ⟨x₁, hx₁, hx₁Ω⟩ := hin
  obtain ⟨x₂, hx₂, hx₂Ω⟩ := hout
  have hrc : 0 < rc := by
    have h := hWsub (Φ x₀) (by rw [hΨΦ _ (hboxW x₀ hx₀)]; exact hboxW x₀ hx₀)
    have := (dist_nonneg).trans_lt (mem_ball.1 h)
    linarith
  have hdep : ∀ x ∈ latSpBox r q, |Φ x 0| ≤ MΦ * (3 * r) := fun x hx =>
    abs_flat_zero_le_of_box hflat hWsub hΨΦ hrc hΦ hMΦ hr hx hx₁ hx₁Ω (hboxW x₁ hx₁) hx₂ hx₂Ω
      (hboxW x₂ hx₂)
  have hΦd : ∀ x x', dist (Φ x) (Φ x') ≤ MΦ * dist x x' := fun x x' => by
    rw [dist_eq_norm, dist_eq_norm]
    exact norm_sub_le_of_fderiv_le hΦ hMΦ x x'
  have hΨd : ∀ x x', dist (Ψ x) (Ψ x') ≤ MΨ * dist x x' := fun x x' => by
    rw [dist_eq_norm, dist_eq_norm]
    exact norm_sub_le_of_fderiv_le hΨ hM x x'
  have hx₀A : dist (Φ x₀) A ≤ MΦ * (3 * r) := by
    rw [hAu]; exact (dist_update_zero_self _).trans (hdep x₀ hx₀)
  have hEf : ∀ e ∈ E, 0 < e.2 0 ∧ |e.1 - t₀| ≤ r ∧ Ψ (Φs e.1 e.2) ∈ latSpBox r q ∧
      Φ (Ψ (Φs e.1 e.2)) = Φs e.1 e.2 := fun e he =>
    chartFlatSet_facts hanti hΨΦ hr hboxW he
  have h8 : (L₁ : ℝ) * (MΦ * (3 * r) + |Φ x₀ 0|) ≤ L₁ * (6 * MΦ * r) :=
    mul_le_mul_of_nonneg_left (by linarith [hdep x₀ hx₀]) hL0
  have hLr : (L₁ : ℝ) * (6 * MΦ * r) ≤ (1 + 6 * L₁ * MΦ) * r := by nlinarith
  have hbox : ∀ e ∈ E, (e.1, Ψ (Φs e.1 e.2)) ∈ closedBox t₀ x₀ (3 * r) := fun e he => by
    obtain ⟨-, ht, hxe, -⟩ := hEf e he
    exact ⟨by simp only; linarith, dist_le_of_mem_latSpBox hr hxe hx₀⟩
  have hEA : ∀ e ∈ E, dist e.2 A ≤ L₁ * (6 * MΦ * r) := fun e he =>
    (dist_straight_le_of_box hΦ hMΦ hΦΨ hWsub hfam h3τ hfix (hbox e he)
      (hboxW _ (hEf e he).2.2.1)).2.trans h8
  refine ⟨fun y hy => ?_, fun z hz => ?_, fun t y h => ?_, fun z hz hz0 => ?_⟩
  -- the ball condition
  · exact (mem_ball_and_cyl_of_box hΦ hMΦ hΦΨ hWsub hfam h3τ h38 (h8.trans hL8)
      (h8.trans (hLr.trans hLrs.le)) hfix (hbox y hy) (hboxW _ (hEf y hy).2.2.1)).1
  -- the cylinder condition `hgeo′`
  · by_cases h : timeMap (invFam Φs) z ∈ symThick 0 E (2 * deltaFlat LB r)
    swap
    · exact Or.inr h
    left
    have hz0 : 0 < z.2 0 := hz.2
    have hw0 : 0 < (timeMap (invFam Φs) z).2 0 := (hsign z.1 z.2).2 hz0
    have hth := mem_thickening_of_symThick (fun e he => (hEf e he).1.le) hw0.le h
    obtain ⟨e, he, hde⟩ := mem_thickening_iff.1 hth
    obtain ⟨-, hte, hxe, hΦe⟩ := hEf e he
    set xe := Ψ (Φs e.1 e.2) with hxe_def
    have hzw : Φs (timeMap (invFam Φs) z).1 (timeMap (invFam Φs) z).2 = z.2 := hsurj z.1 z.2
    have hd1 : dist z.2 (Φ xe) ≤ (M₁ + H₁) * r := by
      rw [← hzw, hΦe]
      exact (dist_apply_le_of_isC11Family hfam _ e).trans
        (mul_le_mul_of_nonneg_left (hde.le.trans hδ2) hP0)
    have ht1 : |z.1 - e.1| ≤ r := by
      have : dist z.1 e.1 ≤ dist (timeMap (invFam Φs) z) e := by
        rw [Prod.dist_eq]; exact le_max_left _ _
      rw [Real.dist_eq] at this
      linarith
    have hxe0 := hdep xe hxe
    have hzA : dist z.2 A ≤ (M₁ + H₁ + 6 * MΦ) * r := by
      have h1 := hΦd xe x₀
      have h2 := dist_le_of_mem_latSpBox hr hxe hx₀
      calc dist z.2 A ≤ dist z.2 (Φ xe) + dist (Φ xe) (Φ x₀) + dist (Φ x₀) A :=
            dist_triangle4 _ _ _ _
        _ ≤ (M₁ + H₁) * r + MΦ * (3 * r) + MΦ * (3 * r) := by
            gcongr
            exact h1.trans (mul_le_mul_of_nonneg_left h2 hMΦ0)
        _ = (M₁ + H₁ + 6 * MΦ) * r := by ring
    have hnf := flat_near_facts hΨ hM hantiΦ hflat hΦΨ hWsub hΨΦ hδm (hdeep xe hxe)
      (hd1.trans (le_trans (by nlinarith) hPδ))
    have hupd : dist (Function.update z.2 0 0) (Φ xe) ≤ (2 * (M₁ + H₁) + 3 * MΦ) * r := by
      have h1 : dist (Function.update z.2 0 0) z.2 ≤ |z.2 0| := by
        rw [dist_comm]; exact dist_update_zero_self _
      have h2 : |z.2 0 - Φ xe 0| ≤ dist z.2 (Φ xe) := by
        rw [← Real.dist_eq]; exact dist_le_pi_dist _ _ 0
      have h3 : |z.2 0| ≤ |z.2 0 - Φ xe 0| + |Φ xe 0| := by
        have := abs_add_le (z.2 0 - Φ xe 0) (Φ xe 0)
        rwa [sub_add_cancel] at this
      calc dist (Function.update z.2 0 0) (Φ xe)
          ≤ dist (Function.update z.2 0 0) z.2 + dist z.2 (Φ xe) := dist_triangle _ _ _
        _ ≤ ((M₁ + H₁) * r + MΦ * (3 * r)) + (M₁ + H₁) * r := by
            gcongr
            linarith
        _ = (2 * (M₁ + H₁) + 3 * MΦ) * r := by ring
    have hnf' := flat_near_facts hΨ hM hantiΦ hflat hΦΨ hWsub hΨΦ hδm (hdeep xe hxe)
      (hupd.trans hPδ)
    refine ⟨⟨?_, ?_⟩, ball_subset_closedBall hnf'.1, ball_subset_closedBall hnf.1⟩
    · have := abs_sub_le z.1 e.1 t₀
      linarith
    · exact (dist_update_zero_le _ _ hA0).trans_lt (hzA.trans_lt hPrs)
  -- the nearness condition `hnear`
  · set w := timeMap (invFam Φs) (t, Φ y) with hw
    obtain ⟨e', he', hde'⟩ := mem_symThick_iff.1 h
    have hc6 : 0 ≤ 6 * MΦ / c₀ := by positivity
    have key : ∃ e ∈ E, dist w e ≤ (1 + 6 * MΦ / c₀) * r := by
      rcases he' with he' | he'
      · refine ⟨e', he', (hde'.le.trans hδ2).trans ?_⟩
        nlinarith
      · refine ⟨reflZ 0 e', he', ?_⟩
        obtain ⟨-, -, hxe, hΦe⟩ := hEf _ he'
        have hlo := hlow (reflZ 0 e').1 (reflZ 0 e').2
        rw [← hΦe] at hlo
        have h0 := hdep _ hxe
        have hrefl : |(reflZ 0 e').2 0| = |e'.2 0| := by
          rw [reflZ_apply_snd]; simp
        rw [hrefl] at hlo
        have habs : |e'.2 0| ≤ 3 * MΦ * r / c₀ := by
          rw [le_div_iff₀ hc₀]; nlinarith
        calc dist w (reflZ 0 e') ≤ dist w e' + dist e' (reflZ 0 e') := dist_triangle _ _ _
          _ ≤ r + 2 * (3 * MΦ * r / c₀) := by
              refine add_le_add (hde'.le.trans hδ2) ?_
              rw [dist_comm]
              exact (dist_reflZ_self_le 0 e').trans (by linarith)
          _ = (1 + 6 * MΦ / c₀) * r := by ring
    obtain ⟨e, he, hde⟩ := key
    obtain ⟨-, -, hxe, hΦe⟩ := hEf e he
    have hy1 : Φs w.1 w.2 = Φ y := hsurj t (Φ y)
    have hd : dist (Φ y) (Φ (Ψ (Φs e.1 e.2))) ≤ δm / (MΨ + 1) := by
      rw [← hy1, hΦe]
      exact (dist_apply_le_of_isC11Family hfam w e).trans
        ((mul_le_mul_of_nonneg_left hde hP0).trans hPδ')
    exact ⟨_, hxe, (flat_near_facts hΨ hM hantiΦ hflat hΦΨ hWsub hΨΦ hδm (hdeep _ hxe)
      hd).2.2.2 y rfl⟩
  -- the neighbourhood of `E`
  · obtain ⟨e, he, hde⟩ := mem_thickening_iff.1 hz
    obtain ⟨-, hte, hxe, hΦe⟩ := hEf e he
    set xe := Ψ (Φs e.1 e.2) with hxe_def
    have hdr : dist z e ≤ r := hde.le.trans hδ2
    have ht1 : |z.1 - e.1| ≤ r := by
      have : dist z.1 e.1 ≤ dist z e := by rw [Prod.dist_eq]; exact le_max_left _ _
      rw [Real.dist_eq] at this
      linarith
    have hz2 : dist z.2 e.2 ≤ r := by
      have : dist z.2 e.2 ≤ dist z e := by rw [Prod.dist_eq]; exact le_max_right _ _
      linarith
    have hd1 : dist (Φs z.1 z.2) (Φ xe) ≤ (M₁ + H₁) * r := by
      rw [hΦe]
      exact (dist_apply_le_of_isC11Family hfam z e).trans (mul_le_mul_of_nonneg_left hdr hP0)
    have hnf := flat_near_facts hΨ hM hantiΦ hflat hΦΨ hWsub hΨΦ hδm (hdeep xe hxe)
      (hd1.trans (le_trans (by nlinarith) hPδ))
    have hpos : 0 < Φs z.1 z.2 0 := by
      have := hsign z.1 (Φs z.1 z.2)
      rw [hfam.invFam_apply] at this
      exact this.1 hz0
    have hzt : |z.1 - t₀| ≤ 2 * r := by
      have := abs_sub_le z.1 e.1 t₀
      linarith
    have hzA : dist z.2 A ≤ (1 + 6 * L₁ * MΦ) * r := by
      have := hEA e he
      calc dist z.2 A ≤ dist z.2 e.2 + dist e.2 A := dist_triangle _ _ _
        _ ≤ r + L₁ * (6 * MΦ * r) := add_le_add hz2 this
        _ = (1 + 6 * L₁ * MΦ) * r := by ring
    refine ⟨⟨hzt, by linarith, hzA, hzA.trans_lt hLrs⟩, hnf.2.1, hnf.2.2.1 hpos,
      fun w hw => ⟨?_, ?_⟩⟩
    · have htw := (hEf w hw).2.1
      have := abs_sub_le z.1 t₀ w.1
      rw [abs_sub_comm t₀ w.1] at this
      linarith
    · obtain ⟨-, -, hxw, -⟩ := hEf w hw
      have hxe' : xe = Ψ (Φ xe) := by rw [hΦe]
      calc dist (Ψ (Φs z.1 z.2)) (Ψ (Φs w.1 w.2))
          ≤ dist (Ψ (Φs z.1 z.2)) xe + dist xe (Ψ (Φs w.1 w.2)) := dist_triangle _ _ _
        _ ≤ MΨ * ((M₁ + H₁) * r) + 3 * r := by
            refine add_le_add ?_ (dist_le_of_mem_latSpBox hr hxe hxw)
            conv_lhs => rw [hxe']
            exact (hΨd _ _).trans (mul_le_mul_of_nonneg_left hd1 hMΨ0)
        _ = (MΨ * (M₁ + H₁) + 3) * r := by ring

end ReactionDiffusionLib.ParabolicOblique.Assembly

end

/-!
## The chart interface of a flattening chart pair from the coefficient hypotheses

For a bounded open `W` carrying a flattening chart pair (`IsFlatChartPair`) and meeting `∂Ω`,
the chart data of `chartBackOn_of_boxGeom` (`ChartBoxGeom`) are produced from the hypotheses
of the target theorem:

* the chart centre `|y₀_0| < r/4` (`abs_center_lt_of_frontier`);
* the sign `s` and the normalised coefficients `V¹, V′, m` (`exists_chart_normalised_flat_bdry`)
  and the global flat coefficients (`chartGlob_bounds`);
* probability kernels `ψ` on `ℝ × ℝⁿ` (`exists_probKernel`) and `ψ_g`
  (`exists_probabilityKernel`);
* the straightening family and its inverse with constants uniform in the anchor
  (`exists_isC11Family_straightenGlob_inv`);
* measurable bounded versions `a′, b′, c′` of the coefficients (`exists_chart_coeffs`) and the
  bounds of the transported coefficients (`chart_spCoeff_bounds`);
* the ellipticity constant `κ′ = κ / (1 + d² M₀²)²`, `M₀ = 1 + M_Φ + M_Ψ + M₂ + L₂`.

The remaining input is the per-box geometry for these data, `FlatChartBoxGeom` (one
`ChartBoxGeom` for every choice of the data with the listed properties).

* `FlatChartBoxGeom`, **`exists_chartBackOn_of_flatPair`**,
  **`exists_obliqueRegulariser_of_frozen_boxGeom`** (the provider's `hreg` from the hypotheses of
  the target theorem and `FlatChartBoxGeom`).

### References

* N. V. Krylov, *Lectures on Elliptic and Parabolic Equations in Sobolev Spaces*, GSM 96,
  §§8.4–8.5 (partitions of unity, flattening the boundary and the regularizer).
-/

@[expose] public section

namespace ReactionDiffusionLib.ParabolicOblique.Assembly

open MeasureTheory Filter Topology Set Metric ReactionDiffusionLib.Krylov
  ReactionDiffusionLib.ParabolicOblique.BoundaryStraightening
  ReactionDiffusionLib.ParabolicOblique.ChangeOfVariables
  ReactionDiffusionLib.ParabolicOblique.HalfSpaceNeumann
  ReactionDiffusionLib.ParabolicOblique.Flatten
open scoped ENNReal NNReal

variable {n : ℕ}

/-- **The per-box geometry of a chart set `W`**: `ChartBoxGeom` for every flattening chart pair
over `W` (the components of `IsFlatChartPair` and `|y₀_0| < r/4`), every sign `s` with the
normalised coefficients in `M_θ` (`θ > 1/2`, `1 + V¹ ≥ c > 0`), every probability kernel `ψ`,
every straightening family with uniform constants, every measurable bounded `a′` equal to `a`
on `ℝ × Ω`, and every Lipschitz constant `K_Ψ` of `Ψ`, with
`κ′ = κ / (1 + d² (1 + M_Φ + M_Ψ + M₂ + L₂)²)²`. -/
def FlatChartBoxGeom (Ω W : Set (EuclideanSpace ℝ (Fin (n + 1)))) (κ : ℝ)
    (a : ℝ × (Fin (n + 1) → ℝ) → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (β : Fin (n + 1) → ℝ × (Fin (n + 1) → ℝ) → ℝ) : Prop :=
  ∀ (Ψ : (Fin (n + 1) → ℝ) → Fin (n + 1) → ℝ)
    (DΨ : (Fin (n + 1) → ℝ) → (Fin (n + 1) → ℝ) →L[ℝ] (Fin (n + 1) → ℝ)) (KΨ LΨ : ℝ≥0)
    (MΨ : ℝ) (Φ : (Fin (n + 1) → ℝ) → Fin (n + 1) → ℝ)
    (DΦ : (Fin (n + 1) → ℝ) → (Fin (n + 1) → ℝ) →L[ℝ] (Fin (n + 1) → ℝ)) (KΦ LΦ : ℝ≥0)
    (MΦ : ℝ) (y₀ : Fin (n + 1) → ℝ) (r : ℝ),
    0 < r → (∀ y, HasFDerivAt Ψ (DΨ y) y) → LipschitzWith KΨ DΨ → (∀ y, ‖DΨ y‖ ≤ MΨ) →
    AntilipschitzWith LΨ Ψ → (∀ x, HasFDerivAt Φ (DΦ x) x) → LipschitzWith KΦ DΦ →
    (∀ x, ‖DΦ x‖ ≤ MΦ) → AntilipschitzWith LΦ Φ →
    (∀ y ∈ ball y₀ r, WithLp.toLp 2 (Ψ y) ∈ Ω ↔ 0 < y ⟨0, n.succ_pos⟩) →
    (∀ y ∈ ball y₀ r, Φ (Ψ y) = y) →
    (∀ y, WithLp.toLp 2 (Ψ y) ∈ W → y ∈ ball y₀ (r / 4)) →
    (∀ x ∈ W, Ψ (Φ (WithLp.ofLp x)) = WithLp.ofLp x) → |y₀ ⟨0, n.succ_pos⟩| < r / 4 →
    ∀ s : ℝ, s * s = 1 → ∀ θ KV LV HV : ℝ, 1 / 2 < θ →
    IsBoundaryCoeff θ KV LV HV (chartV1 (sliceCoeff β Ψ (invCoeff DΨ)) s y₀ (r / 4)) →
    (∀ j, IsBoundaryCoeff θ KV LV HV (chartV' (sliceCoeff β Ψ (invCoeff DΨ)) s y₀ (r / 4) j)) →
    ∀ c₀ : ℝ, 0 < c₀ → (∀ q, c₀ ≤ 1 + chartV1 (sliceCoeff β Ψ (invCoeff DΨ)) s y₀ (r / 4) q) →
    ∀ ψ : ℝ × EuclideanSpace ℝ (Fin n) → ℝ, ContDiff ℝ 2 ψ → HasCompactSupport ψ →
    (∀ q, 0 ≤ ψ q) → ∫ q, ψ q = 1 →
    ∀ rs τ : ℝ, 0 < rs → rs ≤ 1 / 3 → 0 < τ →
    ∀ (Φt Φt' : ℝ → EuclideanSpace ℝ (Fin n) → ℝ → (Fin (n + 1) → ℝ) → Fin (n + 1) → ℝ)
      (K₁ L₁ K₂ L₂ : ℝ≥0) (M₁ H₁ M₂ H₂ : ℝ),
    (∀ t₀ y₁, IsC11Family (straightenGlob ψ (chartV1 (sliceCoeff β Ψ (invCoeff DΨ)) s y₀ (r / 4))
        (chartV' (sliceCoeff β Ψ (invCoeff DΨ)) s y₀ (r / 4)) rs τ t₀ y₁)
      (straightenGlobD ψ (chartV1 (sliceCoeff β Ψ (invCoeff DΨ)) s y₀ (r / 4))
        (chartV' (sliceCoeff β Ψ (invCoeff DΨ)) s y₀ (r / 4)) rs τ t₀ y₁)
      (Φt t₀ y₁) K₁ L₁ M₁ H₁) →
    (∀ t₀ y₁, IsC11Family (invFam (straightenGlob ψ
        (chartV1 (sliceCoeff β Ψ (invCoeff DΨ)) s y₀ (r / 4))
        (chartV' (sliceCoeff β Ψ (invCoeff DΨ)) s y₀ (r / 4)) rs τ t₀ y₁))
      (DinvFam (straightenGlobD ψ (chartV1 (sliceCoeff β Ψ (invCoeff DΨ)) s y₀ (r / 4))
          (chartV' (sliceCoeff β Ψ (invCoeff DΨ)) s y₀ (r / 4)) rs τ t₀ y₁)
        (straightenGlob ψ (chartV1 (sliceCoeff β Ψ (invCoeff DΨ)) s y₀ (r / 4))
          (chartV' (sliceCoeff β Ψ (invCoeff DΨ)) s y₀ (r / 4)) rs τ t₀ y₁))
      (Φt' t₀ y₁) K₂ L₂ M₂ H₂) →
    (∀ t₀ y₁ t y, straightenGlob ψ (chartV1 (sliceCoeff β Ψ (invCoeff DΨ)) s y₀ (r / 4))
        (chartV' (sliceCoeff β Ψ (invCoeff DΨ)) s y₀ (r / 4)) rs τ t₀ y₁ t
      (invFam (straightenGlob ψ (chartV1 (sliceCoeff β Ψ (invCoeff DΨ)) s y₀ (r / 4))
        (chartV' (sliceCoeff β Ψ (invCoeff DΨ)) s y₀ (r / 4)) rs τ t₀ y₁) t y) = y) →
    (∀ t₀ y₁ t x, invFam (straightenGlob ψ (chartV1 (sliceCoeff β Ψ (invCoeff DΨ)) s y₀ (r / 4))
        (chartV' (sliceCoeff β Ψ (invCoeff DΨ)) s y₀ (r / 4)) rs τ t₀ y₁) t
      (straightenGlob ψ (chartV1 (sliceCoeff β Ψ (invCoeff DΨ)) s y₀ (r / 4))
        (chartV' (sliceCoeff β Ψ (invCoeff DΨ)) s y₀ (r / 4)) rs τ t₀ y₁ t x) = x) →
    (∀ t₀ y₁ t y, 0 < invFam (straightenGlob ψ
        (chartV1 (sliceCoeff β Ψ (invCoeff DΨ)) s y₀ (r / 4))
        (chartV' (sliceCoeff β Ψ (invCoeff DΨ)) s y₀ (r / 4)) rs τ t₀ y₁) t y 0 ↔ 0 < y 0) →
    ∀ a' : ℝ × (Fin (n + 1) → ℝ) → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ,
    (∀ i j, Measurable fun z => a' z i j) → (∀ z i j, |a' z i j| ≤ κ⁻¹) →
    (∀ z ∈ parabolicCyl Ω ⊥, a' z = a z) →
    ∀ KΨl : ℝ≥0, LipschitzWith KΨl Ψ →
    ChartBoxGeom Ω W Ψ Φ DΦ a' ψ (chartV1 (sliceCoeff β Ψ (invCoeff DΨ)) s y₀ (r / 4))
      (chartV' (sliceCoeff β Ψ (invCoeff DΨ)) s y₀ (r / 4)) rs τ y₀ (r / 4)
      (max 1 (KΨl * (M₁ + H₁)))
      (κ / (1 + ((n + 1 : ℕ) : ℝ) * (n + 1 : ℕ) * (1 + MΦ + MΨ + M₂ + L₂) ^ 2) ^ 2)

/-- **The chart interface of one flattening chart pair.** Under the coefficient hypotheses of
the target theorem (with `β`, `γ` bounds in the uniform form of
`exists_chart_normalised_flat_bdry`), a bounded open `W` carrying a flattening chart pair and
meeting `∂Ω` has `ChartBackOn p κ′ 0 Ω a b c β γ W` for some `κ′ > 0`, given
`FlatChartBoxGeom Ω W κ a β`. -/
theorem exists_chartBackOn_of_flatPair {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp : p ≠ ∞)
    {Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))} (hΩo : IsOpen Ω) {κ K θ Lc H δ : ℝ}
    (hκ : 0 < κ) (hK : 0 ≤ K) (hθ : 1 / 2 < θ) (hL0 : 0 ≤ Lc) (hH : 0 ≤ H)
    (a : ℝ × (Fin (n + 1) → ℝ) → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (b : Fin (n + 1) → ℝ × (Fin (n + 1) → ℝ) → ℝ) (c : ℝ × (Fin (n + 1) → ℝ) → ℝ)
    (β : Fin (n + 1) → ℝ × (Fin (n + 1) → ℝ) → ℝ) (γ : ℝ × (Fin (n + 1) → ℝ) → ℝ)
    (ha_symm : ∀ z ∈ parabolicCyl Ω ⊥, ∀ i j, a z i j = a z j i)
    (ha_ell : ∀ z ∈ parabolicCyl Ω ⊥, ∀ ξ : Fin (n + 1) → ℝ,
      κ * ∑ i, ξ i ^ 2 ≤ ∑ i, ∑ j, a z i j * ξ i * ξ j ∧
        ∑ i, ∑ j, a z i j * ξ i * ξ j ≤ κ⁻¹ * ∑ i, ξ i ^ 2)
    (ha_uc : ∀ i j, UniformContinuousOn (fun z => a z i j) (parabolicCyl Ω ⊥))
    (hb_meas : ∀ i, AEMeasurable (b i) (volume.restrict (parabolicCyl Ω ⊥)))
    (hb_bdd : ∀ i, ∀ z ∈ parabolicCyl Ω ⊥, |b i z| ≤ K)
    (hc_meas : AEMeasurable c (volume.restrict (parabolicCyl Ω ⊥)))
    (hc_bdd : ∀ z ∈ parabolicCyl Ω ⊥, |c z| ≤ K)
    (hβK : ∀ k t, ∀ x ∈ closure Ω, |β k (t, WithLp.ofLp x)| ≤ K)
    (hβL : ∀ k t, ∀ x ∈ closure Ω, ∀ y ∈ closure Ω,
      |β k (t, WithLp.ofLp x) - β k (t, WithLp.ofLp y)| ≤ Lc * dist x y)
    (hβH : ∀ k t s, ∀ x ∈ closure Ω,
      |β k (t, WithLp.ofLp x) - β k (s, WithLp.ofLp x)| ≤ H * |t - s| ^ θ)
    (hγK : ∀ t, ∀ x ∈ closure Ω, |γ (t, WithLp.ofLp x)| ≤ K)
    (hγL : ∀ t, ∀ x ∈ closure Ω, ∀ y ∈ closure Ω,
      |γ (t, WithLp.ofLp x) - γ (t, WithLp.ofLp y)| ≤ Lc * dist x y)
    (hγH : ∀ t s, ∀ x ∈ closure Ω,
      |γ (t, WithLp.ofLp x) - γ (s, WithLp.ofLp x)| ≤ H * |t - s| ^ θ) (hδ : 0 < δ)
    (hobl : ∀ t : ℝ, ∀ x ∈ frontier Ω,
      δ ≤ |∑ i, β i (t, WithLp.ofLp x) * TauCeti.PDE.c1OutwardNormal n.succ_pos Ω x i|)
    {W : Set (EuclideanSpace ℝ (Fin (n + 1)))} (hWb : Bornology.IsBounded W)
    (hWch : IsFlatChartPair p n.succ_pos Ω W) (hx : ∃ x ∈ W, x ∈ frontier Ω)
    (hG : FlatChartBoxGeom Ω W κ a β) :
    ∃ κ' : ℝ, 0 < κ' ∧ ChartBackOn p κ' (0 : Fin (n + 1)) Ω a b c β γ W := by
  obtain ⟨Ψ, DΨ, KΨ, LΨ, MΨ, Φ, DΦ, KΦ, LΦ, MΦ, y₀, r, hr, hΨ, hDΨ, hM, hanti, hΦ, hDΦ, hMΦ,
    hantiΦ, hflat, hΦΨ, hW, hWsub, hΨΦ, -, -⟩ := hWch
  have hy₀ := abs_center_lt_of_frontier n.succ_pos hΨ hDΨ hanti hflat hWsub hΨΦ hx
  obtain ⟨s, c₀, KV, LV, HV, Km, Lm, hs, hc₀, hLV, hHV, hLm, hV1, hV', hc1, hm, -⟩ :=
    exists_chart_normalised_flat_bdry hΩo hΨ hDΨ hM hanti hΦ hDΦ hflat hΦΨ hy₀
      (by linarith) hK hL0 hH hβK hβL hβH hγK hγL hγH hδ hobl
  obtain ⟨KG, LG, HG, -, hLG, -, hFB, hGB⟩ :=
    chartGlob_bounds hΩo hΨ hM hanti hΦ hDΦ hflat hΦΨ hy₀ hK hL0 hH hβK hβL hβH hγK hγL hγH
  obtain ⟨ψ, hψ, hψc, hψ0, hψ1⟩ := exists_probKernel (n := n)
  obtain ⟨ψg, hψg, hψgc, -, hψg1⟩ := exists_probabilityKernel (E := Fin n → ℝ)
  obtain ⟨rs, τ, hrs, hrs3, hτ, K₁, L₁, K₂, L₂, M₁, H₁, M₂, H₂, hfam⟩ :=
    exists_isC11Family_straightenGlob_inv hV1 hV' hθ.le hHV hLV hψ hψc hψ0 hψ1 hc₀ hc1
  obtain ⟨a', b', c', ham, haK, haa, hbm, hbK, hcm, hcK, hcoef⟩ :=
    exists_chart_coeffs hΩo hκ hK a b c ha_symm ha_ell ha_uc hb_meas hb_bdd hc_meas hc_bdd
  have hΨc : Continuous Ψ := continuous_iff_continuousAt.2 fun y => (hΨ y).continuousAt
  have hM0 : 0 ≤ MΨ := (norm_nonneg _).trans (hM 0)
  have hΨlip : LipschitzWith MΨ.toNNReal Ψ := LipschitzWith.of_dist_le_mul fun x y => by
    rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal _ hM0]
    exact norm_sub_le_of_fderiv_le hΨ hM x y
  obtain ⟨hsA, hsB, hsAK, hsBK⟩ :=
    chart_spCoeff_bounds ham haK hbm hbK hΨc.measurable hDΦ hMΦ
  have hss : s * s = 1 := by rcases hs with rfl | rfl <;> norm_num
  have hr4 : 0 < r / 4 := by positivity
  have hκi : 0 ≤ κ⁻¹ := inv_nonneg.2 hκ.le
  have hMΦ0 : 0 ≤ MΦ := (norm_nonneg _).trans (hMΦ 0)
  refine ⟨κ / (1 + ((n + 1 : ℕ) : ℝ) * (n + 1 : ℕ) * (1 + MΦ + MΨ + M₂ + L₂) ^ 2) ^ 2,
    by positivity, ?_⟩
  exact chartBackOn_of_boxGeom hp1 hp hss hr4 rfl rfl hV1 hV' rfl hm hθ hH hLm hFB hGB hLG
    (hψg.of_le (by norm_num)) hψgc hψg1 (hψ.of_le (by norm_num)) hψc hψ1 hrs
    (fun t₀ y₁ => (hfam t₀ y₁).1) (fun t₀ y₁ => (hfam t₀ y₁).2.1)
    (fun t₀ y₁ => (hfam t₀ y₁).2.2.1) (fun t₀ y₁ => (hfam t₀ y₁).2.2.2.2.1) hΩo hΨ hΦ hDΦ hMΦ
    hantiΦ hr hflat hΦΨ hW hWsub hΨΦ hWb hΨc.measurable hΨlip hanti hcoef
    (by positivity) (by positivity) hsA hsB hsAK hsBK hcm hcK
    (hG Ψ DΨ KΨ LΨ MΨ Φ DΦ KΦ LΦ MΦ y₀ r hr hΨ hDΨ hM hanti hΦ hDΦ hMΦ hantiΦ hflat hΦΨ hWsub
      hΨΦ hy₀ s hss θ KV LV HV hθ hV1 hV' c₀ hc₀ hc1 ψ hψ hψc hψ0 hψ1 rs τ hrs hrs3 hτ _ _
      K₁ L₁ K₂ L₂ M₁ H₁ M₂ H₂ (fun t₀ y₁ => (hfam t₀ y₁).1) (fun t₀ y₁ => (hfam t₀ y₁).2.1)
      (fun t₀ y₁ => (hfam t₀ y₁).2.2.1) (fun t₀ y₁ => (hfam t₀ y₁).2.2.2.1)
      (fun t₀ y₁ => (hfam t₀ y₁).2.2.2.2.1) a' ham haK haa _ hΨlip)

/-- **The provider's `hreg` from the hypotheses of the target theorem and the per-box
geometry.** The binders of `exists_obliqueRegulariser_of_frozen_perChart` (the binders of the
target theorem up to `hγ_bdd`) with `hδ`, `hobl`, and `FlatChartBoxGeom` on every bounded open `W`,
in place of the per-chart interface. -/
theorem exists_obliqueRegulariser_of_frozen_boxGeom {p : ℝ≥0∞} (hp : 1 < p) (hp' : p < ∞)
    {Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))} (hΩ : TauCeti.PDE.IsC11Domain n.succ_pos Ω)
    {κ K θ : ℝ} (hκ : 0 < κ ∧ κ < 1) (hK : 0 ≤ K) (hθ : 1 / 2 < θ ∧ θ ≤ 1)
    (a : ℝ × (Fin (n + 1) → ℝ) → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (b : Fin (n + 1) → ℝ × (Fin (n + 1) → ℝ) → ℝ) (c : ℝ × (Fin (n + 1) → ℝ) → ℝ)
    (β : Fin (n + 1) → ℝ × (Fin (n + 1) → ℝ) → ℝ) (γ : ℝ × (Fin (n + 1) → ℝ) → ℝ)
    (ha_symm : ∀ z ∈ parabolicCyl Ω ⊥, ∀ i j, a z i j = a z j i)
    (ha_ell : ∀ z ∈ parabolicCyl Ω ⊥, ∀ ξ : Fin (n + 1) → ℝ,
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
    (hγ_bdd : ∀ z ∈ closure (parabolicCyl Ω ⊥), |γ z| ≤ K) {δ : ℝ} (hδ : 0 < δ)
    (hobl : ∀ t : ℝ, ∀ x ∈ frontier Ω,
      δ ≤ |∑ i, β i (t, WithLp.ofLp x) * TauCeti.PDE.c1OutwardNormal n.succ_pos Ω x i|)
    (hG : ∀ W : Set (EuclideanSpace ℝ (Fin (n + 1))), IsOpen W → Bornology.IsBounded W →
      FlatChartBoxGeom Ω W κ a β) :
    ∃ lamE : ℝ, ∀ T : WithBot ℝ, ∀ lam : ℝ, lamE ≤ lam →
      ObliqueRegulariser p (parabolicCyl Ω T) a b c β γ lam := by
  refine exists_obliqueRegulariser_of_frozen_perChart (n + 1) n.succ_pos hp hp' hΩ hκ hK hθ a b c
    β γ ha_symm ha_ell ha_uc hb_meas hb_bdd hc_meas hc_bdd hβ_lipx hβ_holt hβ_bdd hγ_lipx hγ_holt
    hγ_bdd fun W hWo hWb hWch hx => ?_
  choose Lb hLb using hβ_lipx
  choose Hb hHb using hβ_holt
  obtain ⟨Lg, hLg⟩ := hγ_lipx
  obtain ⟨Hg, hHg⟩ := hγ_holt
  set Lc : ℝ := ∑ i, (Lb i : ℝ) + Lg
  set H : ℝ := ∑ i, (Hb i : ℝ) + Hg
  have hs0 : ∀ (f : Fin (n + 1) → ℝ≥0), 0 ≤ ∑ i, (f i : ℝ) := fun f =>
    Finset.sum_nonneg fun i _ => (f i).2
  have hs1 : ∀ (f : Fin (n + 1) → ℝ≥0) (i : Fin (n + 1)), (f i : ℝ) ≤ ∑ i, (f i : ℝ) :=
    fun f i => Finset.single_le_sum (f := fun i => (f i : ℝ)) (fun j _ => (f j).2)
      (Finset.mem_univ i)
  have hpow : ∀ t s : ℝ, 0 ≤ |t - s| ^ θ := fun t s => Real.rpow_nonneg (abs_nonneg _) _
  exact exists_chartBackOn_of_flatPair hp.le hp'.ne hΩ.isOpen hκ.1 hK hθ.1
    (add_nonneg (hs0 Lb) Lg.2) (add_nonneg (hs0 Hb) Hg.2) a b c β γ ha_symm ha_ell ha_uc
    hb_meas hb_bdd hc_meas hc_bdd
    (fun k t x hx => hβ_bdd k _ (mem_closure_parabolicCyl_bot (by simpa using hx)))
    (fun k t x hx y hy => (hLb k t x hx y hy).trans (mul_le_mul_of_nonneg_right
      (le_add_of_le_of_nonneg (hs1 Lb k) Lg.2) dist_nonneg))
    (fun k t s x hx => (hHb k t s x hx).trans (mul_le_mul_of_nonneg_right
      (le_add_of_le_of_nonneg (hs1 Hb k) Hg.2) (hpow t s)))
    (fun t x hx => hγ_bdd _ (mem_closure_parabolicCyl_bot (by simpa using hx)))
    (fun t x hx y hy => (hLg t x hx y hy).trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (hs0 Lb)) dist_nonneg))
    (fun t s x hx => (hHg t s x hx).trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (hs0 Hb)) (hpow t s)))
    hδ hobl hWb hWch hx (hG W hWo hWb)

end ReactionDiffusionLib.ParabolicOblique.Assembly

end

/-!
## The per-box geometry of every flattening chart pair

`FlatChartBoxGeom Ω W κ a β` (`FlatPairBack`) holds for every set `W`, under the hypotheses on
the leading coefficients of the target theorem (`0 < κ < 1`, symmetry, ellipticity and uniform
continuity of `a` on `ℝ × Ω`). For a box of size `r ≤ r₀(δ_m, ε)` meeting `Ω` and `Ωᶜ`:

* the anchor is a box point `x₀`, `t₀ = q_0 r`, `y₁ = Φ(x₀)′`, the gauge base point
  `e = (t₀, (0, y₁))`; the geometric conditions come from `box_flat_geometry`;
* the frozen matrix is the flat coefficient at a point `w₀` of the flat set `E`
  (`isCh4Coeff_frozen_chart`, with `M₀ = 1 + M_Φ + M_Ψ + M₂ + L₂`), or `1` if `E = ∅`;
* the oscillation `hosc` follows from `abs_pushA_spA_sub_le`: the oscillation of `a` on
  `ℝ × Ω` (uniform continuity; the straightening keeps the sign of the normal coordinate, so
  `a′ = a` at all evaluation points), the distance of the back-mapped points, and the oscillation
  of the straightening derivative (`norm_straightenGlobD_sub_le`).

* `exists_uniform_modulus_entries`, `pushA_bound_le`, `chartBoxGeom_box_of_small` (one box,
  under explicit smallness conditions on `r`), **`flatChartBoxGeom_of_frozen`**,
  **`exists_obliqueRegulariser_of_frozen_bdry`** (the provider's `hreg` from the hypotheses of
  the target theorem alone).

### References

* N. V. Krylov, *Lectures on Elliptic and Parabolic Equations in Sobolev Spaces*, GSM 96,
  §§8.4–8.5 (freezing the coefficients near the boundary, the regularizer).
-/

@[expose] public section

namespace ReactionDiffusionLib.ParabolicOblique.Assembly

open MeasureTheory Filter Topology Set Metric ReactionDiffusionLib.Krylov
  ReactionDiffusionLib.ParabolicOblique.BoundaryStraightening
  ReactionDiffusionLib.ParabolicOblique.ChangeOfVariables
  ReactionDiffusionLib.ParabolicOblique.HalfSpaceNeumann
  ReactionDiffusionLib.ParabolicOblique.Flatten
open scoped ENNReal NNReal

variable {n : ℕ}

/-- **A common modulus for the entries of a uniformly continuous matrix.** -/
theorem exists_uniform_modulus_entries {d : ℕ} {S : Set (ℝ × (Fin d → ℝ))}
    {a : ℝ × (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ}
    (ha : ∀ i j, UniformContinuousOn (fun z => a z i j) S) {η : ℝ} (hη : 0 < η) :
    ∃ δ > 0, ∀ z ∈ S, ∀ z' ∈ S, dist z z' ≤ δ → ∀ i j, |a z i j - a z' i j| ≤ η := by
  have hu : UniformContinuousOn (fun z => fun i j => a z i j) S := by
    rw [uniformContinuousOn_iff_restrict]
    exact uniformContinuous_pi.2 fun i => uniformContinuous_pi.2 fun j =>
      uniformContinuousOn_iff_restrict.1 (ha i j)
  obtain ⟨δ, hδ, h⟩ := Metric.uniformContinuousOn_iff_le.1 hu η hη
  refine ⟨δ, hδ, fun z hz z' hz' hzz i j => ?_⟩
  rw [← Real.dist_eq]
  exact ((dist_le_pi_dist (fun j => a z i j) (fun j => a z' i j) j).trans
    (dist_le_pi_dist (fun i j => a z i j) (fun i j => a z' i j) i)).trans (h z hz z' hz' hzz)

/-- The right side of `abs_pushA_spA_sub_le` is at most `η S` when `ε_a = η` and
`ε_x, ε_s ≤ η`. -/
theorem pushA_bound_le {dR MΦ KΦ Ka M₂ L₁ η εx εs : ℝ} (hd : 0 ≤ dR) (hMΦ : 0 ≤ MΦ)
    (hK : 0 ≤ KΦ) (hKa : 0 ≤ Ka) (hM₂ : 0 ≤ M₂) (hx : εx ≤ η) (hs : εs ≤ η) :
    dR * dR * ((dR * dR * (η * MΦ ^ 2 + 2 * Ka * MΦ * (KΦ * εx))) * M₂ ^ 2 +
        2 * (dR * dR * (Ka * MΦ ^ 2)) * M₂ * (L₁ * εs * L₁)) ≤
      η * (dR * dR * ((dR * dR * (MΦ ^ 2 + 2 * Ka * MΦ * KΦ)) * M₂ ^ 2 +
        2 * (dR * dR * (Ka * MΦ ^ 2)) * M₂ * (L₁ * L₁))) := by
  lift dR to ℝ≥0 using hd
  lift MΦ to ℝ≥0 using hMΦ
  lift KΦ to ℝ≥0 using hK
  lift Ka to ℝ≥0 using hKa
  lift M₂ to ℝ≥0 using hM₂
  have h1 : 0 ≤ (dR : ℝ) * dR * (dR * dR * (2 * Ka * MΦ * KΦ)) * M₂ ^ 2 * (η - εx) :=
    mul_nonneg (by positivity) (sub_nonneg.2 hx)
  have h2 : 0 ≤ (dR : ℝ) * dR * (2 * (dR * dR * (Ka * MΦ ^ 2)) * M₂) * (L₁ * L₁) * (η - εs) :=
    mul_nonneg (mul_nonneg (by positivity) (mul_self_nonneg L₁)) (sub_nonneg.2 hs)
  nlinarith

/-- `c r ≤ m` from `r ≤ m / (c + 1)`. -/
private theorem mul_le_of_le_div_add_one {c m r : ℝ} (hc : 0 ≤ c) (hr : 0 ≤ r)
    (h : r ≤ m / (c + 1)) : c * r ≤ m := by
  rw [le_div_iff₀ (by linarith)] at h
  nlinarith

/-- `0 < m / (c + 1)` for `0 ≤ c` and `0 < m`. -/
private theorem div_add_one_pos {c m : ℝ} (hc : 0 ≤ c) (hm : 0 < m) : 0 < m / (c + 1) :=
  div_pos hm (by linarith)

/-- **One box.** The conclusion of `ChartBoxGeom` for one box of size `r`, when `r` satisfies
explicit smallness conditions in terms of the chart constants, the target oscillation `η`
(`η S ≤ ε`), the modulus `δ_a` of `a` at level `η`, and any `m′ > 0` with `4 C m′ ≤ η` (`C` the
constant of `norm_straightenGlobD_sub_le`). -/
theorem chartBoxGeom_box_of_small {Ω W : Set (EuclideanSpace ℝ (Fin (n + 1)))} {κ : ℝ}
    (hκ : 0 < κ) (hκ1 : κ < 1)
    {a a' : ℝ × (Fin (n + 1) → ℝ) → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    (ha_symm : ∀ z ∈ parabolicCyl Ω ⊥, ∀ i j, a z i j = a z j i)
    (ha_ell : ∀ z ∈ parabolicCyl Ω ⊥, ∀ ξ : Fin (n + 1) → ℝ,
      κ * ∑ i, ξ i ^ 2 ≤ ∑ i, ∑ j, a z i j * ξ i * ξ j ∧
        ∑ i, ∑ j, a z i j * ξ i * ξ j ≤ κ⁻¹ * ∑ i, ξ i ^ 2)
    (haK : ∀ z i j, |a' z i j| ≤ κ⁻¹) (haa : ∀ z ∈ parabolicCyl Ω ⊥, a' z = a z)
    {Ψ Φ : (Fin (n + 1) → ℝ) → Fin (n + 1) → ℝ}
    {DΨ DΦ : (Fin (n + 1) → ℝ) → (Fin (n + 1) → ℝ) →L[ℝ] (Fin (n + 1) → ℝ)} {MΨ MΦ : ℝ}
    {LΨ KΦ LΦ : ℝ≥0} (hΨ : ∀ y, HasFDerivAt Ψ (DΨ y) y) (hM : ∀ y, ‖DΨ y‖ ≤ MΨ)
    (hanti : AntilipschitzWith LΨ Ψ) (hΦ : ∀ x, HasFDerivAt Φ (DΦ x) x)
    (hDΦ : LipschitzWith KΦ DΦ) (hMΦ : ∀ x, ‖DΦ x‖ ≤ MΦ) (hantiΦ : AntilipschitzWith LΦ Φ)
    {y₀ : Fin (n + 1) → ℝ} {rc : ℝ}
    (hflat : ∀ y ∈ ball y₀ rc, WithLp.toLp 2 (Ψ y) ∈ Ω ↔ 0 < y ⟨0, n.succ_pos⟩)
    (hΦΨ : ∀ y ∈ ball y₀ rc, Φ (Ψ y) = y)
    (hWsub : ∀ y, WithLp.toLp 2 (Ψ y) ∈ W → y ∈ ball y₀ (rc / 4))
    (hΨΦ : ∀ x ∈ W, Ψ (Φ (WithLp.ofLp x)) = WithLp.ofLp x)
    {ψ V1 : ℝ × EuclideanSpace ℝ (Fin n) → ℝ} {V' : Fin n → ℝ × EuclideanSpace ℝ (Fin n) → ℝ}
    {θ KV LV HV : ℝ} (hθ : 1 / 2 ≤ θ) (hV1 : IsBoundaryCoeff θ KV LV HV V1)
    (hV' : ∀ j, IsBoundaryCoeff θ KV LV HV (V' j)) {c₀ : ℝ} (hc₀ : 0 < c₀)
    (hc1 : ∀ q, c₀ ≤ 1 + V1 q) (hψ : ContDiff ℝ 1 ψ) (hψc : HasCompactSupport ψ)
    (hψ0 : ∀ q, 0 ≤ ψ q) (hψ1 : ∫ q, ψ q = 1) {rs τ : ℝ} (hrs : 0 < rs)
    {Φt Φt' : ℝ → EuclideanSpace ℝ (Fin n) → ℝ → (Fin (n + 1) → ℝ) → Fin (n + 1) → ℝ}
    {K₁ L₁ K₂ L₂ : ℝ≥0} {M₁ H₁ M₂ H₂ : ℝ}
    (hfam : ∀ t₀ y₁, IsC11Family (straightenGlob ψ V1 V' rs τ t₀ y₁)
      (straightenGlobD ψ V1 V' rs τ t₀ y₁) (Φt t₀ y₁) K₁ L₁ M₁ H₁)
    (hfamI : ∀ t₀ y₁, IsC11Family (invFam (straightenGlob ψ V1 V' rs τ t₀ y₁))
      (DinvFam (straightenGlobD ψ V1 V' rs τ t₀ y₁) (straightenGlob ψ V1 V' rs τ t₀ y₁))
      (Φt' t₀ y₁) K₂ L₂ M₂ H₂)
    (hsurj : ∀ t₀ y₁ t y, straightenGlob ψ V1 V' rs τ t₀ y₁ t
      (invFam (straightenGlob ψ V1 V' rs τ t₀ y₁) t y) = y)
    (hsign : ∀ t₀ y₁ t y, 0 < invFam (straightenGlob ψ V1 V' rs τ t₀ y₁) t y 0 ↔ 0 < y 0)
    {C : ℝ} (hC0 : 0 ≤ C)
    (hCst : ∀ (t₀ : ℝ) (y₁ : EuclideanSpace ℝ (Fin n)) (t : ℝ) (x : Fin (n + 1) → ℝ),
      |t - t₀| ≤ τ → dist x (finBdry y₁) < rs →
      ‖straightenGlobD ψ V1 V' rs τ t₀ y₁ t x - straightenA ψ V1 V' t₀ y₁‖ ≤
        C * (‖x - finBdry y₁‖ + |t - t₀| ^ θ))
    {ε η δa m' δm : ℝ} (hδm : 0 < δm)
    (hηS : η * (((n + 1 : ℕ) : ℝ) * (n + 1 : ℕ) *
      ((((n + 1 : ℕ) : ℝ) * (n + 1 : ℕ) * (MΦ ^ 2 + 2 * κ⁻¹ * MΦ * KΦ)) * M₂ ^ 2 +
        2 * (((n + 1 : ℕ) : ℝ) * (n + 1 : ℕ) * (κ⁻¹ * MΦ ^ 2)) * M₂ * ((L₁ : ℝ) * L₁))) ≤ ε)
    (hmod : ∀ z ∈ parabolicCyl Ω ⊥, ∀ z' ∈ parabolicCyl Ω ⊥, dist z z' ≤ δa →
      ∀ i j, |a z i j - a z' i j| ≤ η)
    (hm'0 : 0 < m') (h4C : 4 * C * m' ≤ η) (KΨl : ℝ≥0)
    {r : ℝ} (hr : 0 < r) (T : WithBot ℝ) (q : ℤ × (Fin (n + 1) → ℤ))
    (hin : ∃ x ∈ latSpBox r q, WithLp.toLp 2 x ∈ Ω)
    (hout : ∃ x ∈ latSpBox r q, WithLp.toLp 2 x ∉ Ω)
    (hbW : ∀ y : Fin (n + 1) → ℝ, (∃ x ∈ latSpBox r q, dist y x ≤ δm) → WithLp.toLp 2 y ∈ W)
    (d1 : 3 * r ≤ τ) (d2 : 3 * r ≤ 1 / 8) (d3 : L₁ * 6 * MΦ * r ≤ 1 / 8)
    (d4 : (1 + 6 * L₁ * MΦ) * r ≤ rs / 2) (d5 : (M₁ + H₁ + 6 * MΦ) * r ≤ rs / 2)
    (d6 : (2 * (M₁ + H₁) + 3 * MΦ) * r ≤ δm / (MΨ + 1))
    (d7 : (M₁ + H₁) * (1 + 6 * MΦ / c₀) * r ≤ δm / (MΨ + 1))
    (d8 : (MΨ * (M₁ + H₁) + 6) * r ≤ δa) (d9 : (MΨ * (M₁ + H₁) + 3) * r ≤ η)
    (d10 : (1 + 6 * L₁ * MΦ) * r ≤ m') (d11 : r ≤ m' ^ 2 / 2) :
    ∃ (t₀ : ℝ) (y₁ : EuclideanSpace ℝ (Fin n)) (e : ℝ × (Fin (n + 1) → ℝ))
      (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ),
      e.2 0 = 0 ∧ (IsCh4Coeff (κ / (1 + ((n + 1 : ℕ) : ℝ) * (n + 1 : ℕ) *
          (1 + MΦ + MΨ + M₂ + L₂) ^ 2) ^ 2) fun _ => A) ∧
      (∀ y ∈ chartFlatSet Ψ (straightenGlob ψ V1 V' rs τ t₀ y₁) T r q, y ∈ ball e (1 / 4)) ∧
      (∀ z ∈ neumannCyl (0 : Fin (n + 1)) T,
        ((|z.1 - t₀| ≤ τ ∧ dist (Function.update z.2 0 0) (finBdry y₁) < rs) ∧
            Function.update z.2 0 0 ∈ closedBall y₀ (rc / 4) ∧ z.2 ∈ closedBall y₀ (rc / 4)) ∨
          timeMap (invFam (straightenGlob ψ V1 V' rs τ t₀ y₁)) z ∉
            symThick 0 (chartFlatSet Ψ (straightenGlob ψ V1 V' rs τ t₀ y₁) T r q)
              (2 * deltaFlat (max 1 (KΨl * (M₁ + H₁))) r)) ∧
      (∀ (t : ℝ) (y : Fin (n + 1) → ℝ),
        timeMap (invFam (straightenGlob ψ V1 V' rs τ t₀ y₁)) (t, Φ y) ∈
            symThick 0 (chartFlatSet Ψ (straightenGlob ψ V1 V' rs τ t₀ y₁) T r q)
              (2 * deltaFlat (max 1 (KΨl * (M₁ + H₁))) r) →
          ∃ x ∈ latSpBox r q, dist y x ≤ δm) ∧
      ∀ z ∈ thickening (2 * deltaFlat (max 1 (KΨl * (M₁ + H₁))) r)
          (chartFlatSet Ψ (straightenGlob ψ V1 V' rs τ t₀ y₁) T r q),
        0 < z.2 0 → ∀ i j,
        |pushA (spA a' Ψ DΦ)
            (DinvFam (straightenGlobD ψ V1 V' rs τ t₀ y₁) (straightenGlob ψ V1 V' rs τ t₀ y₁))
            (timeMap (straightenGlob ψ V1 V' rs τ t₀ y₁)) z i j - A i j| ≤ ε := by
  have hP0 : 0 ≤ M₁ + H₁ := add_nonneg (hfam 0 0).M_nonneg (hfam 0 0).H_nonneg
  have hM₂0 : 0 ≤ M₂ := (hfamI 0 0).M_nonneg
  have hMΦ0 : 0 ≤ MΦ := (norm_nonneg _).trans (hMΦ 0)
  have hMΨ0 : 0 ≤ MΨ := (norm_nonneg _).trans (hM 0)
  have hL₁0 : (0 : ℝ) ≤ L₁ := L₁.2
  have hL₂0 : (0 : ℝ) ≤ L₂ := L₂.2
  have hθ0 : 0 < θ := by linarith
  have hr0 := hr.le
  have hdR0 : (0 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
  have hc6 : 0 ≤ 6 * MΦ / c₀ := div_nonneg (by linarith) hc₀.le
  have d7' : (M₁ + H₁) * ((1 + 6 * MΦ / c₀) * r) ≤ δm / (MΨ + 1) := by linarith
  -- the anchor
  obtain ⟨x₀, hx₀, hx₀Ω⟩ := hin
  set t₀ : ℝ := (q.1 : ℝ) * r with ht₀
  set y₁ : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (Fin.tail (Φ x₀)) with hy₁
  set Φs := straightenGlob ψ V1 V' rs τ t₀ y₁ with hΦs
  set DΦs := straightenGlobD ψ V1 V' rs τ t₀ y₁ with hDΦs
  have hlow : ∀ t x, c₀ * |x 0| ≤ |Φs t x 0| := fun t x =>
    mul_abs_le_abs_straightenGlob_zero hψ1 hψ0 hV1 hV' hθ0 hψ hψc hc1 rs τ t₀ y₁ t x
  have hLB : (1 : ℝ) ≤ max 1 ((KΨl : ℝ) * (M₁ + H₁)) := le_max_left _ _
  have geo := box_flat_geometry hΨ hM hanti hΦ hMΦ hantiΦ hflat hΦΨ hWsub hΨΦ (hfam t₀ y₁)
    (hsurj t₀ y₁) (hsign t₀ y₁) hc₀ hlow hr hδm ⟨x₀, hx₀, hx₀Ω⟩ hout hbW hx₀
    (τ := τ) (rs := rs) (fun t ht => straightenGlob_fix_anchor hrs y₁ t ht) hLB d1 d2
    (by linarith) (by linarith) (by linarith) d6 d7' T
  obtain ⟨gball, ggeo, gnear, gthick⟩ := geo
  have hδpos : 0 < 2 * deltaFlat (max 1 ((KΨl : ℝ) * (M₁ + H₁))) r :=
    mul_pos two_pos (deltaFlat_pos (by linarith) hr)
  set E := chartFlatSet Ψ Φs T r q with hE
  have hX : 0 ≤ ((n + 1 : ℕ) : ℝ) * (n + 1 : ℕ) * (1 + MΦ + MΨ + M₂ + L₂) ^ 2 :=
    mul_nonneg (mul_nonneg hdR0 hdR0) (sq_nonneg _)
  rcases E.eq_empty_or_nonempty with hE0 | ⟨w₀, hw₀⟩
  · -- empty flat set: `A = 1`
    have hκ' : 0 < κ / (1 + ((n + 1 : ℕ) : ℝ) * (n + 1 : ℕ) *
        (1 + MΦ + MΨ + M₂ + L₂) ^ 2) ^ 2 := div_pos hκ (pow_pos (by linarith) 2)
    refine ⟨t₀, y₁, (t₀, finBdry y₁), 1, finBdry_zero _, isCh4Coeff_one_of_le hκ' ?_, gball,
      ggeo, gnear, fun z hz => ?_⟩
    · exact (div_le_self hκ.le (one_le_pow₀ (by linarith))).trans hκ1.le
    · obtain ⟨e, he, -⟩ := mem_thickening_iff.1 hz
      have he' : e ∈ E := he
      rw [hE0] at he'
      exact absurd he' (notMem_empty e)
  -- the frozen point `w₀ ∈ E`
  have hw₀0 : 0 < w₀.2 0 := hw₀.1.2
  obtain ⟨⟨hw₀t, hw₀τ, hw₀A, hw₀rs⟩, hw₀b, hw₀Ω, -⟩ :=
    gthick w₀ (self_subset_thickening hδpos _ hw₀) hw₀0
  have hmem₀ : spaceMap Ψ (timeMap Φs w₀) ∈ parabolicCyl Ω ⊥ :=
    ⟨WithBot.bot_lt_coe _, hw₀Ω⟩
  set A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
    Matrix.of (congrR (fun i j => spA a' Ψ DΦ (timeMap Φs w₀) i j)
      (fun i m => dPhiT (DinvFam DΦs Φs) i m (timeMap Φs w₀))) with hA
  have hM₀ : 0 < 1 + MΦ + MΨ + M₂ + L₂ := by linarith
  have hAch : IsCh4Coeff (κ / (1 + ((n + 1 : ℕ) : ℝ) * (n + 1 : ℕ) *
      (1 + MΦ + MΨ + M₂ + L₂) ^ 2) ^ 2) fun _ => A :=
    isCh4Coeff_frozen_chart n.succ_pos (hfamI t₀ y₁) hκ (ha_symm _ hmem₀) (ha_ell _ hmem₀)
      (haa _ hmem₀) (fderiv_comp_apply_eq_of_leftInvOn hΨ hΦ isOpen_ball hΦΨ hw₀b) hM₀
      (fun i k => (abs_dPhi_le hMΦ i k _).trans (by linarith))
      (fun m i => (abs_dPhi_le hM m i _).trans (by linarith))
      (by linarith) (by linarith)
  refine ⟨t₀, y₁, (t₀, finBdry y₁), A, finBdry_zero _, hAch, gball, ggeo, gnear,
    fun z hz hz0 i j => ?_⟩
  obtain ⟨⟨hzt, hzτ, hzA, hzrs⟩, -, hzΩ, hzw⟩ := gthick z hz hz0
  obtain ⟨hzw1, hzw2⟩ := hzw w₀ hw₀
  have hmemz : spaceMap Ψ (timeMap Φs z) ∈ parabolicCyl Ω ⊥ := ⟨WithBot.bot_lt_coe _, hzΩ⟩
  -- the oscillation of `a`
  have ha : ∀ i j, |a' (spaceMap Ψ (timeMap Φs z)) i j -
      a' (spaceMap Ψ (timeMap Φs w₀)) i j| ≤ η := by
    have hprod : 0 ≤ MΨ * (M₁ + H₁) * r := mul_nonneg (mul_nonneg hMΨ0 hP0) hr0
    have h1 : dist z.1 w₀.1 ≤ δa := by rw [Real.dist_eq]; linarith
    have h2 : dist (Ψ (Φs z.1 z.2)) (Ψ (Φs w₀.1 w₀.2)) ≤ δa := by linarith
    have hdist : dist (spaceMap Ψ (timeMap Φs z)) (spaceMap Ψ (timeMap Φs w₀)) ≤ δa := by
      rw [Prod.dist_eq]
      exact max_le h1 h2
    intro i j
    rw [haa _ hmemz, haa _ hmem₀]
    exact hmod _ hmemz _ hmem₀ hdist i j
  have hx : ‖Ψ (Φs z.1 z.2) - Ψ (Φs w₀.1 w₀.2)‖ ≤ (MΨ * (M₁ + H₁) + 3) * r := by
    rw [← dist_eq_norm]; exact hzw2
  -- the oscillation of the straightening
  have hrp : ∀ u : ℝ, |u - t₀| ≤ 2 * r → |u - t₀| ^ θ ≤ m' := fun u hu => by
    have h2r : 2 * r ≤ 1 := by linarith
    calc |u - t₀| ^ θ ≤ (2 * r) ^ θ := Real.rpow_le_rpow (abs_nonneg _) hu hθ0.le
      _ ≤ (2 * r) ^ (1 / 2 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_ge (by linarith) h2r (by linarith)
      _ = Real.sqrt (2 * r) := (Real.sqrt_eq_rpow _).symm
      _ ≤ Real.sqrt (m' ^ 2) := Real.sqrt_le_sqrt (by linarith)
      _ = m' := Real.sqrt_sq hm'0.le
  have hs : ‖DΦs w₀.1 w₀.2 - DΦs z.1 z.2‖ ≤ η := by
    refine (norm_straightenGlobD_sub_two_le
      (fun t x ht hx => hCst t₀ y₁ t x ht hx) ⟨hw₀τ, hw₀rs⟩ ⟨hzτ, hzrs⟩).trans ?_
    rw [← dist_eq_norm, ← dist_eq_norm]
    have e1 := hrp w₀.1 hw₀t
    have e2 := hrp z.1 hzt
    have e3 : dist w₀.2 (finBdry y₁) ≤ m' := hw₀A.trans d10
    have e4 : dist z.2 (finBdry y₁) ≤ m' := hzA.trans d10
    have := add_le_add (mul_le_mul_of_nonneg_left (add_le_add e3 e1) hC0)
      (mul_le_mul_of_nonneg_left (add_le_add e4 e2) hC0)
    linarith
  refine (abs_pushA_spA_sub_le (hfam t₀ y₁) (hfamI t₀ y₁) hMΦ hDΦ ha (fun i j => haK _ i j) hx
    hs i j).trans ?_
  exact (pushA_bound_le hdR0 hMΦ0 KΦ.2 (inv_nonneg.2 hκ.le) hM₂0 (by linarith) le_rfl).trans
    hηS

/-- **The per-box geometry of every flattening chart pair**, from the hypotheses on the
leading coefficients of the target theorem. -/
theorem flatChartBoxGeom_of_frozen {Ω W : Set (EuclideanSpace ℝ (Fin (n + 1)))} {κ : ℝ}
    (hκ : 0 < κ) (hκ1 : κ < 1) (a : ℝ × (Fin (n + 1) → ℝ) → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (β : Fin (n + 1) → ℝ × (Fin (n + 1) → ℝ) → ℝ)
    (ha_symm : ∀ z ∈ parabolicCyl Ω ⊥, ∀ i j, a z i j = a z j i)
    (ha_ell : ∀ z ∈ parabolicCyl Ω ⊥, ∀ ξ : Fin (n + 1) → ℝ,
      κ * ∑ i, ξ i ^ 2 ≤ ∑ i, ∑ j, a z i j * ξ i * ξ j ∧
        ∑ i, ∑ j, a z i j * ξ i * ξ j ≤ κ⁻¹ * ∑ i, ξ i ^ 2)
    (ha_uc : ∀ i j, UniformContinuousOn (fun z => a z i j) (parabolicCyl Ω ⊥)) :
    FlatChartBoxGeom Ω W κ a β := by
  intro Ψ DΨ KΨ LΨ MΨ Φ DΦ KΦ LΦ MΦ y₀ rc _ hΨ _ hM hanti hΦ hDΦ hMΦ hantiΦ hflat hΦΨ
    hWsub hΨΦ _ s _ θ KV LV HV hθ hV1 hV' c₀ hc₀ hc1 ψ hψ hψc hψ0 hψ1 rs τ hrs hrs3 _ Φt Φt'
    K₁ L₁ K₂ L₂ M₁ H₁ M₂ H₂ hfam hfamI hsurj _ hsign a' _ haK haa KΨl _ δm hδm ε hε
  -- constants of the chart
  have hP0 : 0 ≤ M₁ + H₁ := add_nonneg (hfam 0 0).M_nonneg (hfam 0 0).H_nonneg
  have hM₂0 : 0 ≤ M₂ := (hfamI 0 0).M_nonneg
  have hMΦ0 : 0 ≤ MΦ := (norm_nonneg _).trans (hMΦ 0)
  have hMΨ0 : 0 ≤ MΨ := (norm_nonneg _).trans (hM 0)
  have hL₁0 : (0 : ℝ) ≤ L₁ := L₁.2
  have hHV : 0 ≤ HV := by
    have := (abs_nonneg _).trans (hV1.hol 1 0 0)
    simpa using this
  have hmono : ∀ {m : ℝ × EuclideanSpace ℝ (Fin n) → ℝ}, IsBoundaryCoeff θ KV LV HV m →
      IsBoundaryCoeff θ KV (max LV 0) HV m := fun hm =>
    ⟨hm.abs_le, fun t y y' => (hm.lip t y y').trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)), hm.hol⟩
  obtain ⟨C, hC0, hCst⟩ := norm_straightenGlobD_sub_le (hmono hV1) (fun j => hmono (hV' j))
    hθ.le hHV (le_max_right _ _) hψ hψc hψ1
  have hdR0 : (0 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
  have hS0 : 0 ≤ ((n + 1 : ℕ) : ℝ) * (n + 1 : ℕ) *
      ((((n + 1 : ℕ) : ℝ) * (n + 1 : ℕ) * (MΦ ^ 2 + 2 * κ⁻¹ * MΦ * KΦ)) * M₂ ^ 2 +
        2 * (((n + 1 : ℕ) : ℝ) * (n + 1 : ℕ) * (κ⁻¹ * MΦ ^ 2)) * M₂ * ((L₁ : ℝ) * L₁)) := by
    have h0 : 0 ≤ (((n + 1 : ℕ) : ℝ) * (n + 1 : ℕ) * (MΦ ^ 2 + 2 * κ⁻¹ * MΦ * KΦ)) * M₂ ^ 2 :=
      mul_nonneg (mul_nonneg (mul_nonneg hdR0 hdR0) (add_nonneg (sq_nonneg _)
        (mul_nonneg (mul_nonneg (mul_nonneg zero_le_two (inv_nonneg.2 hκ.le)) hMΦ0) KΦ.2)))
        (sq_nonneg _)
    have h1 : 0 ≤ 2 * (((n + 1 : ℕ) : ℝ) * (n + 1 : ℕ) * (κ⁻¹ * MΦ ^ 2)) * M₂ *
        ((L₁ : ℝ) * L₁) :=
      mul_nonneg (mul_nonneg (mul_nonneg zero_le_two (mul_nonneg (mul_nonneg hdR0 hdR0)
        (mul_nonneg (inv_nonneg.2 hκ.le) (sq_nonneg _)))) hM₂0) (mul_self_nonneg _)
    exact mul_nonneg (mul_nonneg hdR0 hdR0) (add_nonneg h0 h1)
  obtain ⟨S, hSe, hS0⟩ : ∃ S : ℝ, S = ((n + 1 : ℕ) : ℝ) * (n + 1 : ℕ) *
      ((((n + 1 : ℕ) : ℝ) * (n + 1 : ℕ) * (MΦ ^ 2 + 2 * κ⁻¹ * MΦ * KΦ)) * M₂ ^ 2 +
        2 * (((n + 1 : ℕ) : ℝ) * (n + 1 : ℕ) * (κ⁻¹ * MΦ ^ 2)) * M₂ * ((L₁ : ℝ) * L₁)) ∧
      0 ≤ S := ⟨_, rfl, hS0⟩
  obtain ⟨η, hη0, hηS⟩ : ∃ η : ℝ, 0 < η ∧ η * S ≤ ε := by
    refine ⟨ε / (1 + S), div_pos hε (by linarith), ?_⟩
    rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith)]
    nlinarith
  rw [hSe] at hηS
  obtain ⟨δa, hδa, hmod⟩ := exists_uniform_modulus_entries ha_uc hη0
  obtain ⟨m', hm'0, h4C⟩ : ∃ m' : ℝ, 0 < m' ∧ 4 * C * m' ≤ η := by
    refine ⟨η / (4 * C + 1), div_pos hη0 (by linarith), ?_⟩
    rw [mul_div_assoc', div_le_iff₀ (by linarith)]
    nlinarith
  have hc6 : 0 ≤ 6 * MΦ / c₀ := div_nonneg (by linarith) hc₀.le
  have hδ' : 0 < δm / (MΨ + 1) := div_pos hδm (by linarith)
  have hL6 : 0 ≤ (L₁ : ℝ) * 6 * MΦ := mul_nonneg (mul_nonneg hL₁0 (by norm_num)) hMΦ0
  have h16 : 0 ≤ 1 + 6 * (L₁ : ℝ) * MΦ := by linarith
  have hk5 : 0 ≤ M₁ + H₁ + 6 * MΦ := by linarith
  have hk6 : 0 ≤ 2 * (M₁ + H₁) + 3 * MΦ := by linarith
  have hk7 : 0 ≤ (M₁ + H₁) * (1 + 6 * MΦ / c₀) := mul_nonneg hP0 (by linarith)
  have hk8 : 0 ≤ MΨ * (M₁ + H₁) + 6 := by have := mul_nonneg hMΨ0 hP0; linarith
  have hk9 : 0 ≤ MΨ * (M₁ + H₁) + 3 := by have := mul_nonneg hMΨ0 hP0; linarith
  -- the radius
  refine ⟨min (min (min (τ / (3 + 1)) ((1 / 8) / (3 + 1)))
      (min ((1 / 8) / (L₁ * 6 * MΦ + 1)) ((rs / 2) / ((1 + 6 * L₁ * MΦ) + 1))))
    (min (min ((rs / 2) / ((M₁ + H₁ + 6 * MΦ) + 1))
        ((δm / (MΨ + 1)) / ((2 * (M₁ + H₁) + 3 * MΦ) + 1)))
      (min (min ((δm / (MΨ + 1)) / ((M₁ + H₁) * (1 + 6 * MΦ / c₀) + 1))
          (δa / ((MΨ * (M₁ + H₁) + 6) + 1)))
        (min (η / ((MΨ * (M₁ + H₁) + 3) + 1))
          (min (m' / ((1 + 6 * L₁ * MΦ) + 1)) (m' ^ 2 / 2))))), ?_, ?_⟩
  · have hτ' : 0 < τ := by assumption
    exact lt_min (lt_min (lt_min (div_add_one_pos (by norm_num) hτ')
      (div_add_one_pos (by norm_num) (by norm_num))) (lt_min (div_add_one_pos hL6 (by norm_num))
      (div_add_one_pos h16 (by linarith)))) (lt_min (lt_min
      (div_add_one_pos hk5 (by linarith)) (div_add_one_pos hk6 hδ'))
      (lt_min (lt_min (div_add_one_pos hk7 hδ') (div_add_one_pos hk8 hδa))
        (lt_min (div_add_one_pos hk9 hη0)
          (lt_min (div_add_one_pos h16 hm'0) (div_pos (pow_pos hm'0 2) two_pos)))))
  intro r hr hrr T q hin hout hbW
  simp only [le_min_iff] at hrr
  obtain ⟨⟨⟨c1, c2⟩, c3, c4⟩, ⟨c5, c6⟩, ⟨c7, c8⟩, c9, c10, c11⟩ := hrr
  have hr0 := hr.le
  exact chartBoxGeom_box_of_small hκ hκ1 ha_symm ha_ell haK haa hΨ hM hanti hΦ hDΦ hMΦ hantiΦ
    hflat hΦΨ hWsub hΨΦ hθ.le hV1 hV' hc₀ hc1 (hψ.of_le (by norm_num)) hψc hψ0 hψ1 hrs hfam
    hfamI hsurj hsign hC0 (fun t₀ y₁ t x ht hx => hCst rs τ t₀ y₁ t x hrs hrs3 ht hx) hδm hηS
    hmod hm'0 h4C KΨl hr T q hin hout hbW
    (mul_le_of_le_div_add_one (by norm_num) hr0 c1)
    (mul_le_of_le_div_add_one (by norm_num) hr0 c2)
    (mul_le_of_le_div_add_one hL6 hr0 c3) (mul_le_of_le_div_add_one h16 hr0 c4)
    (mul_le_of_le_div_add_one hk5 hr0 c5) (mul_le_of_le_div_add_one hk6 hr0 c6)
    (mul_le_of_le_div_add_one hk7 hr0 c7) (mul_le_of_le_div_add_one hk8 hr0 c8)
    (mul_le_of_le_div_add_one hk9 hr0 c9) (mul_le_of_le_div_add_one h16 hr0 c10) c11

/-- **The provider's `hreg` from the hypotheses of the target theorem alone.** The binders of
`exists_obliqueRegulariser_of_frozen_boxGeom` without the per-box geometry, which is supplied
by `flatChartBoxGeom_of_frozen`. -/
theorem exists_obliqueRegulariser_of_frozen_bdry {p : ℝ≥0∞} (hp : 1 < p) (hp' : p < ∞)
    {Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))} (hΩ : TauCeti.PDE.IsC11Domain n.succ_pos Ω)
    {κ K θ : ℝ} (hκ : 0 < κ ∧ κ < 1) (hK : 0 ≤ K) (hθ : 1 / 2 < θ ∧ θ ≤ 1)
    (a : ℝ × (Fin (n + 1) → ℝ) → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (b : Fin (n + 1) → ℝ × (Fin (n + 1) → ℝ) → ℝ) (c : ℝ × (Fin (n + 1) → ℝ) → ℝ)
    (β : Fin (n + 1) → ℝ × (Fin (n + 1) → ℝ) → ℝ) (γ : ℝ × (Fin (n + 1) → ℝ) → ℝ)
    (ha_symm : ∀ z ∈ parabolicCyl Ω ⊥, ∀ i j, a z i j = a z j i)
    (ha_ell : ∀ z ∈ parabolicCyl Ω ⊥, ∀ ξ : Fin (n + 1) → ℝ,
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
    (hγ_bdd : ∀ z ∈ closure (parabolicCyl Ω ⊥), |γ z| ≤ K) {δ : ℝ} (hδ : 0 < δ)
    (hobl : ∀ t : ℝ, ∀ x ∈ frontier Ω,
      δ ≤ |∑ i, β i (t, WithLp.ofLp x) * TauCeti.PDE.c1OutwardNormal n.succ_pos Ω x i|) :
    ∃ lamE : ℝ, ∀ T : WithBot ℝ, ∀ lam : ℝ, lamE ≤ lam →
      ObliqueRegulariser p (parabolicCyl Ω T) a b c β γ lam :=
  exists_obliqueRegulariser_of_frozen_boxGeom hp hp' hΩ hκ hK hθ a b c β γ ha_symm ha_ell ha_uc
    hb_meas hb_bdd hc_meas hc_bdd hβ_lipx hβ_holt hβ_bdd hγ_lipx hγ_holt hγ_bdd hδ hobl
    fun _ _ _ => flatChartBoxGeom_of_frozen hκ.1 hκ.2 a β ha_symm ha_ell ha_uc

end ReactionDiffusionLib.ParabolicOblique.Assembly

end
