/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.ParabolicOblique.Internal.Assembly.FunctionSpaces
public import ReactionDiffusionLib.ParabolicOblique.Internal.Assembly.FiniteTime
public import ReactionDiffusionLib.ParabolicOblique.Internal.ChangeOfVariables.LiftClassComp
public import ReactionDiffusionLib.ParabolicOblique.Internal.HalfSpaceLift.Cutoff
public import ReactionDiffusionLib.ParabolicOblique.Internal.BoundaryStraightening.W2InftyMul

/-!
# The data class `G` of boundary data

Closure properties of the data class `G`, multiplication by `C¹` functions, and the gauged
boundary data.

Sections, in dependency order (each keeps its own docstring, `open`s and
`variable`s):

* Elementary closure properties of the data class `G`
* Multiplication of the data class `G` by a `C¹` function
* The gauged boundary data

## References

* N. V. Krylov, *Lectures on Elliptic and Parabolic Equations in Sobolev Spaces*, Graduate
  Studies in Mathematics 96, AMS, 2008.
-/

/-!
## Elementary closure properties of the data class `G`

For `Q ⊆ ℝ^{d+1}` and `1 ≤ p < ∞` (`G(Q)` is `IsLiftClassG`: `g, g_t, Dg ∈ L_p(Q)` as `L_p(Q)`
limits of smooth functions and their derivatives):

* `isLiftClassG_of_C1_approx`: `C¹` approximants (with `F` and its first derivatives in `L_p(Q)`)
  suffice; they are mollified by `ChangeOfVariables.exists_smooth_approx_C1`;
* `isLiftClassG_add`: `G(Q)` is closed under sums;
* `isLiftClassG_of_isW12pSobolev`: `W^{1,2}_p(Q) ⊆ G(Q)` (with the trace data `g = u`, `g_t = u_t`,
  `g_x = u_x`) when `u` has `C²` compactly supported approximants (`HasSmoothW12pApprox`), and
  `isLiftClassG_of_isW12pSobolev_neumannCyl` for the cylinders `neumannCyl k T`, every `T`;
* `gNormH_le_wNormLam`: `‖u‖_{G,λ} ≤ λ^{-1/2} ‖u‖_{W,λ}` (`λ > 0`), the lower-order bound of the
  trace data by the weighted `W^{1,2}_p` norm;
* `gNormH_add_le`: the triangle inequality for `‖·‖_{G,λ}`.

### References

* N. V. Krylov, *Lectures on Elliptic and Parabolic Equations in Sobolev Spaces*, Graduate
  Studies in Mathematics 96, AMS, 2008, Definition 2.2.1 (Sobolev derivatives as `L_p` limits)
  and Chapter 2.
-/

@[expose] public section

namespace ReactionDiffusionLib.ParabolicOblique.Assembly

open MeasureTheory Filter Topology Set ReactionDiffusionLib.Krylov
  ReactionDiffusionLib.ParabolicOblique.ChangeOfVariables
  ReactionDiffusionLib.ParabolicOblique.HalfSpaceNeumann
open scoped ENNReal NNReal

variable {d : ℕ}

/-- `‖a − c‖ ≤ ε` from `‖a − b‖ ≤ ε/2/2 + ε/2/2` and `‖b − c‖ ≤ ε/2`. -/
theorem eLpNorm_sub_le_of_halves {α : Type*} [MeasurableSpace α] {μ : Measure α} {p : ℝ≥0∞}
    (hp1 : 1 ≤ p) {a b c : α → ℂ} {ε : ℝ≥0∞}
    (hab : eLpNorm (fun z => a z - b z) p μ ≤ ε / 2 / 2 + ε / 2 / 2)
    (hbc : eLpNorm (fun z => b z - c z) p μ ≤ ε / 2) :
    eLpNorm (fun z => a z - c z) p μ ≤ ε := by
  have e : (fun z => a z - c z) = (fun z => a z - b z) + fun z => b z - c z := by
    funext z; simp
  rw [e]
  refine (eLpNorm_add_le hp1).trans ((add_le_add hab hbc).trans_eq ?_)
  rw [ENNReal.add_halves, ENNReal.add_halves]

/-- **`C¹` approximants suffice for the class `G`.** -/
theorem isLiftClassG_of_C1_approx {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp : p ≠ ∞)
    {Q : Set (ℝ × (Fin d → ℝ))} {g gt : ℝ × (Fin d → ℝ) → ℂ}
    {gx : Fin d → ℝ × (Fin d → ℝ) → ℂ}
    (h0 : MemLp g p (volume.restrict Q)) (h1 : MemLp gt p (volume.restrict Q))
    (h2 : ∀ i, MemLp (gx i) p (volume.restrict Q))
    (happrox : ∀ ε : ℝ≥0∞, 0 < ε → ∃ F : ℝ × (Fin d → ℝ) → ℂ, ContDiff ℝ 1 F ∧
      MemLp F p (volume.restrict Q) ∧
      (∀ a, MemLp (fun z => fderiv ℝ F z (dirTX a)) p (volume.restrict Q)) ∧
      eLpNorm (fun z => F z - g z) p (volume.restrict Q) ≤ ε ∧
      eLpNorm (fun z => fderiv ℝ F z dirT - gt z) p (volume.restrict Q) ≤ ε ∧
      ∀ i, eLpNorm (fun z => fderiv ℝ F z (dirX i) - gx i z) p (volume.restrict Q) ≤ ε) :
    IsLiftClassG p Q g gt gx := by
  refine isLiftClassG_of_approx h0 h1 h2 fun n => ?_
  have hε : 0 < (n : ℝ≥0∞)⁻¹ := ENNReal.inv_pos.2 (ENNReal.natCast_ne_top n)
  have hε2 : 0 < (n : ℝ≥0∞)⁻¹ / 2 := ENNReal.half_pos hε.ne'
  obtain ⟨F, hF, hF0, hF1, e0, e1, e2⟩ := happrox _ hε2
  obtain ⟨θ, hθ, t0, t1⟩ := exists_smooth_approx_C1 hp1 hp hF hF0 hF1
    (ENNReal.half_pos hε2.ne')
  refine ⟨θ, hθ, ?_, ?_, fun i => ?_⟩
  · exact eLpNorm_sub_le_of_halves hp1 (b := F) t0 e0
  · exact eLpNorm_sub_le_of_halves hp1 (b := fun z => fderiv ℝ F z dirT) (t1 none) e1
  · exact eLpNorm_sub_le_of_halves hp1 (b := fun z => fderiv ℝ F z (dirX i)) (t1 (some i))
      (e2 i)

/-- `‖a_n + b_n‖ → 0` from `‖a_n‖ → 0` and `‖b_n‖ → 0`. -/
theorem tendsto_eLpNorm_fun_add_zero {α : Type*} [MeasurableSpace α] {μ : Measure α} {p : ℝ≥0∞}
    (hp1 : 1 ≤ p) {a b : ℕ → α → ℂ} (ha : Tendsto (fun n => eLpNorm (a n) p μ) atTop (𝓝 0))
    (hb : Tendsto (fun n => eLpNorm (b n) p μ) atTop (𝓝 0)) :
    Tendsto (fun n => eLpNorm (fun z => a n z + b n z) p μ) atTop (𝓝 0) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (by simpa using ha.add hb)
    (fun _ => zero_le) fun _ => eLpNorm_add_le hp1

/-- **Sums in the class `G`.** -/
theorem isLiftClassG_add {p : ℝ≥0∞} (hp1 : 1 ≤ p) {Q : Set (ℝ × (Fin d → ℝ))}
    {g gt g' gt' : ℝ × (Fin d → ℝ) → ℂ} {gx gx' : Fin d → ℝ × (Fin d → ℝ) → ℂ}
    (hg : IsLiftClassG p Q g gt gx) (hg' : IsLiftClassG p Q g' gt' gx') :
    IsLiftClassG p Q (fun z => g z + g' z) (fun z => gt z + gt' z)
      (fun i z => gx i z + gx' i z) := by
  obtain ⟨a0, a1, a2, ψ, hψ, l0, l1, l2⟩ := hg
  obtain ⟨b0, b1, b2, χ, hχ, m0, m1, m2⟩ := hg'
  have hd : ∀ n z (v : ℝ × (Fin d → ℝ)), fderiv ℝ (ψ n + χ n) z v =
      fderiv ℝ (ψ n) z v + fderiv ℝ (χ n) z v := fun n z v => by
    rw [fderiv_add ((hψ n).differentiable (by simp) z) ((hχ n).differentiable (by simp) z)]
    rfl
  refine ⟨a0.add b0, a1.add b1, fun i => (a2 i).add (b2 i), fun n => ψ n + χ n,
    fun n => (hψ n).add (hχ n), ?_, ?_, fun i => ?_⟩
  · refine (tendsto_eLpNorm_fun_add_zero hp1 l0 m0).congr fun n => ?_
    congr 1; funext z; simp only [Pi.sub_apply, Pi.add_apply]; ring
  · refine (tendsto_eLpNorm_fun_add_zero hp1 l1 m1).congr fun n => ?_
    congr 1; funext z; rw [hd]; ring
  · refine (tendsto_eLpNorm_fun_add_zero hp1 (l2 i) (m2 i)).congr fun n => ?_
    congr 1; funext z; rw [hd]; ring

/-- **`W^{1,2}_p(Q) ⊆ G(Q)`**, for `u` with `C²` compactly supported approximants. -/
theorem isLiftClassG_of_isW12pSobolev {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp : p ≠ ∞)
    {Q : Set (ℝ × (Fin d → ℝ))} {u ut : ℝ × (Fin d → ℝ) → ℂ}
    {ux : Fin d → ℝ × (Fin d → ℝ) → ℂ} {uxx : Fin d → Fin d → ℝ × (Fin d → ℝ) → ℂ}
    (hu : IsW12pSobolev p Q u ut ux uxx) (happ : HasSmoothW12pApprox p Q u ut ux uxx) :
    IsLiftClassG p Q u ut ux := by
  obtain ⟨φ, hφ, hlim⟩ := happ
  refine isLiftClassG_of_C1_approx hp1 hp hu.1 hu.2.1 hu.2.2.1 fun ε hε => ?_
  obtain ⟨n, hn⟩ := ((ENNReal.tendsto_nhds_zero.1 hlim) ε hε).exists
  obtain ⟨hφ2, R, hR⟩ := hφ n
  have hc : HasCompactSupport (φ n) :=
    HasCompactSupport.intro (isCompact_closedBall 0 R) fun z hz => hR z (by
      rw [Metric.mem_closedBall, dist_zero_right, not_le] at hz; exact hz)
  have h1 : ContDiff ℝ 1 (φ n) := hφ2.of_le (by norm_num)
  have mem : ∀ v, MemLp (fun z => fderiv ℝ (φ n) z v) p (volume.restrict Q) := fun v =>
    (((h1.continuous_fderiv one_ne_zero).clm_apply continuous_const).memLp_of_hasCompactSupport
      (hc.fderiv_apply (𝕜 := ℝ) v)).restrict Q
  refine ⟨φ n, h1, (h1.continuous.memLp_of_hasCompactSupport hc).restrict Q,
    fun a => mem _, ?_, ?_, fun i => ?_⟩
  · exact (le_add_right (le_add_right (le_add_right le_rfl))).trans hn
  · exact (le_add_right (le_add_right le_add_self)).trans hn
  · refine le_trans ?_ ((le_add_right le_add_self).trans hn)
    exact Finset.single_le_sum
      (f := fun i => eLpNorm ((cDX (φ n) - ux) i) p (volume.restrict Q))
      (fun _ _ => zero_le) (Finset.mem_univ i)

/-- `W^{1,2}_p(Q_T) ⊆ G(Q_T)` on the cylinders `neumannCyl k T`, every `T : WithBot ℝ`. -/
theorem isLiftClassG_of_isW12pSobolev_neumannCyl {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp : p ≠ ∞)
    {k : Fin d} (T : WithBot ℝ) {u ut : ℝ × (Fin d → ℝ) → ℂ}
    {ux : Fin d → ℝ × (Fin d → ℝ) → ℂ} {uxx : Fin d → Fin d → ℝ × (Fin d → ℝ) → ℂ}
    (hu : IsW12pSobolev p (neumannCyl k T) u ut ux uxx) :
    IsLiftClassG p (neumannCyl k T) u ut ux :=
  isLiftClassG_of_isW12pSobolev hp1 hp hu (hasSmoothW12pApprox_neumannCyl_all hp1 hp T hu)

/-- **The `G`-norm of `W^{1,2}_p` data**: `‖u‖_{G,λ} ≤ λ^{-1/2} ‖u‖_{W,λ}`. -/
theorem gNormH_le_wNormLam {p : ℝ≥0∞} (hp1 : 1 ≤ p) {Q : Set (ℝ × (Fin d → ℝ))} {lam : ℝ}
    (hlam : 0 < lam) (u ut : ℝ × (Fin d → ℝ) → ℂ) {ux : Fin d → ℝ × (Fin d → ℝ) → ℂ}
    (uxx : Fin d → Fin d → ℝ × (Fin d → ℝ) → ℂ)
    (hux : ∀ i, AEStronglyMeasurable (ux i) (volume.restrict Q)) :
    gNormH p Q lam u ut ux ≤
      ENNReal.ofReal (Real.sqrt lam)⁻¹ * BoundaryStraightening.wNormLam p Q lam u ut ux uxx := by
  have hs : 0 < Real.sqrt lam := Real.sqrt_pos.2 hlam
  have e1 : ENNReal.ofReal (Real.sqrt lam)⁻¹ * ENNReal.ofReal (Real.sqrt lam) = 1 := by
    rw [← ENNReal.ofReal_mul (inv_nonneg.2 hs.le), inv_mul_cancel₀ hs.ne', ENNReal.ofReal_one]
  have e2 : ENNReal.ofReal (Real.sqrt lam)⁻¹ * ENNReal.ofReal lam =
      ENNReal.ofReal (Real.sqrt lam) := by
    rw [← ENNReal.ofReal_mul (inv_nonneg.2 hs.le)]
    congr 1
    rw [inv_mul_eq_div, div_eq_iff hs.ne', Real.mul_self_sqrt hlam.le]
  have hA := eLpNorm_gradNorm_le hp1 hux (p := p)
  unfold gNormH BoundaryStraightening.wNormLam
  set s' := ENNReal.ofReal (Real.sqrt lam)⁻¹
  set s := ENNReal.ofReal (Real.sqrt lam)
  set S := ∑ i, eLpNorm (ux i) p (volume.restrict Q)
  set H := ∑ i, ∑ j, eLpNorm (uxx i j) p (volume.restrict Q)
  calc eLpNorm (gradNorm ux) p (volume.restrict Q) + s * eLpNorm u p (volume.restrict Q) +
        s' * eLpNorm ut p (volume.restrict Q)
      ≤ s' * (s * S) + s' * (ENNReal.ofReal lam * eLpNorm u p (volume.restrict Q)) +
        s' * eLpNorm ut p (volume.restrict Q) := by
        rw [← mul_assoc, e1, one_mul, ← mul_assoc, e2]
        gcongr
    _ = s' * eLpNorm ut p (volume.restrict Q) + s' * (s * S) +
        s' * (ENNReal.ofReal lam * eLpNorm u p (volume.restrict Q)) := by ring
    _ ≤ s' * eLpNorm ut p (volume.restrict Q) + s' * H + s' * (s * S) +
        s' * (ENNReal.ofReal lam * eLpNorm u p (volume.restrict Q)) :=
        add_le_add_left (add_le_add_left le_self_add _) _
    _ = s' * (eLpNorm ut p (volume.restrict Q) + H + s * S +
        ENNReal.ofReal lam * eLpNorm u p (volume.restrict Q)) := by ring

/-- The pointwise triangle inequality for `|Dg|`. -/
theorem gradNorm_add_le {X : Type*} (v w : Fin d → X → ℂ) (z : X) :
    gradNorm (fun i z => v i z + w i z) z ≤ gradNorm v z + gradNorm w z := by
  rw [gradNorm_eq_norm_toLp, gradNorm_eq_norm_toLp, gradNorm_eq_norm_toLp]
  exact (norm_add_le _ _).trans_eq' (by congr 1)

/-- **The triangle inequality for the `G`-norm.** -/
theorem gNormH_add_le {p : ℝ≥0∞} (hp1 : 1 ≤ p) {Q : Set (ℝ × (Fin d → ℝ))} (lam : ℝ)
    {g gt g' gt' : ℝ × (Fin d → ℝ) → ℂ} {gx gx' : Fin d → ℝ × (Fin d → ℝ) → ℂ}
    (hgx : ∀ i, AEStronglyMeasurable (gx i) (volume.restrict Q))
    (hgx' : ∀ i, AEStronglyMeasurable (gx' i) (volume.restrict Q)) :
    gNormH p Q lam (fun z => g z + g' z) (fun z => gt z + gt' z)
      (fun i z => gx i z + gx' i z) ≤ gNormH p Q lam g gt gx + gNormH p Q lam g' gt' gx' := by
  have hm : AEStronglyMeasurable (gradNorm fun i z => gx i z + gx' i z) (volume.restrict Q) :=
    aestronglyMeasurable_gradNorm fun i => (hgx i).add (hgx' i)
  have h1 : eLpNorm (gradNorm fun i z => gx i z + gx' i z) p (volume.restrict Q) ≤
      eLpNorm (gradNorm gx) p (volume.restrict Q) +
        eLpNorm (gradNorm gx') p (volume.restrict Q) := by
    refine (eLpNorm_mono_real hm fun z => ?_).trans (eLpNorm_add_le hp1)
    rw [Real.norm_of_nonneg (gradNorm_nonneg _ _)]
    exact gradNorm_add_le gx gx' z
  have h2 : eLpNorm (fun z => g z + g' z) p (volume.restrict Q) ≤
      eLpNorm g p (volume.restrict Q) + eLpNorm g' p (volume.restrict Q) :=
    eLpNorm_add_le hp1
  have h3 : eLpNorm (fun z => gt z + gt' z) p (volume.restrict Q) ≤
      eLpNorm gt p (volume.restrict Q) + eLpNorm gt' p (volume.restrict Q) :=
    eLpNorm_add_le hp1
  unfold gNormH
  calc _ ≤ (eLpNorm (gradNorm gx) p (volume.restrict Q) +
        eLpNorm (gradNorm gx') p (volume.restrict Q)) +
        ENNReal.ofReal (Real.sqrt lam) * (eLpNorm g p (volume.restrict Q) +
          eLpNorm g' p (volume.restrict Q)) +
        ENNReal.ofReal (Real.sqrt lam)⁻¹ * (eLpNorm gt p (volume.restrict Q) +
          eLpNorm gt' p (volume.restrict Q)) := by gcongr
    _ = _ := by ring

end ReactionDiffusionLib.ParabolicOblique.Assembly

end

/-!
## Multiplication of the data class `G` by a `C¹` function

Let `1 ≤ p < ∞`, `g ∈ G(Q)` (`IsLiftClassG p Q g gt gx`) and `f : ℝ^{d+1} → ℝ` of class `C¹` with
`|f|, |∂_t f|, |D_i f| ≤ B` (`Krylov.dT`, `Krylov.dX`). Then (`isLiftClassG_ofReal_mul`)

`f g ∈ G(Q)`, with `(f g)_t = f_t g + f g_t` and `D_i (f g) = D_i f g + f D_i g`.

Proof: the smooth compactly supported approximants `g_n` of `g`
(`HalfSpaceLift.IsLiftClassG.exists_smooth_compact`) give `C¹` compactly supported products `f g_n`,
whose errors are bounded by `B` times those of `g_n`; `isLiftClassG_of_C1_approx` mollifies them.

For `λ ≥ 1` (`gNormH_ofReal_mul_le`):
`‖f g‖_{G,λ} ≤ B ‖g‖_{G,λ} + (d + 1) B ‖g‖_{L_p(Q)} ≤ (d + 2) B ‖g‖_{G,λ}`
(the second form is `gNormH_ofReal_mul_le'`). A `C¹` function with compact support has such a
bound `B` (`exists_bound_dT_dX`).

### References

* N. V. Krylov, *Lectures on Elliptic and Parabolic Equations in Sobolev Spaces*, Graduate
  Studies in Mathematics 96, AMS, 2008, Definition 2.2.1 and Chapter 2.
-/

@[expose] public section

namespace ReactionDiffusionLib.ParabolicOblique.Assembly

open MeasureTheory Filter Topology Set ReactionDiffusionLib.Krylov
  ReactionDiffusionLib.ParabolicOblique.ChangeOfVariables
open scoped ENNReal NNReal

variable {d : ℕ}

/-- A `C¹` function with compact support: `|f|, |∂_t f|, |D_i f| ≤ B`. -/
theorem exists_bound_dT_dX {f : ℝ × (Fin d → ℝ) → ℝ} (hf : ContDiff ℝ 1 f)
    (hc : HasCompactSupport f) :
    ∃ B : ℝ, 0 ≤ B ∧ (∀ z, |f z| ≤ B) ∧ (∀ z, |dT f z| ≤ B) ∧ ∀ i z, |dX f i z| ≤ B := by
  obtain ⟨C1, hC1⟩ := hf.continuous.bounded_above_of_compact_support hc
  obtain ⟨C2, hC2⟩ :=
    (hf.continuous_fderiv one_ne_zero).bounded_above_of_compact_support (hc.fderiv (𝕜 := ℝ))
  have hd : ∀ z (v : ℝ × (Fin d → ℝ)), ‖v‖ ≤ 1 → |fderiv ℝ f z v| ≤ max (max C1 C2) 0 :=
    fun z v hv => by
      rw [← Real.norm_eq_abs]
      exact (((fderiv ℝ f z).le_opNorm v).trans (mul_le_of_le_one_right (norm_nonneg _) hv)).trans
        ((hC2 z).trans ((le_max_right _ _).trans (le_max_left _ _)))
  refine ⟨max (max C1 C2) 0, le_max_right _ _, fun z => ?_, fun z => hd z _
      BoundaryStraightening.norm_dirT_le,
    fun i z => hd z _ (BoundaryStraightening.norm_dirX_le i)⟩
  rw [← Real.norm_eq_abs]
  exact (hC1 z).trans ((le_max_left _ _).trans (le_max_left _ _))

section Mul

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} {p : ℝ≥0∞}

/-- Multiplication by a real function bounded by `B`, on the left. -/
theorem eLpNorm_ofReal_mul_le {c : α → ℝ} {B : ℝ} (hcm : Measurable c) (hcB : ∀ z, |c z| ≤ B)
    (h : α → ℂ) : eLpNorm (fun z => (c z : ℂ) * h z) p μ ≤ ENNReal.ofReal B * eLpNorm h p μ := by
  have e : (fun z => (c z : ℂ) * h z) = fun z => h z * (c z : ℂ) := funext fun z => mul_comm _ _
  rw [e]
  rcases isEmpty_or_nonempty α with hα | ⟨⟨z₀⟩⟩
  · simp [eLpNorm_of_isEmpty]
  exact BoundaryStraightening.eLpNorm_mul_ofReal_le ((abs_nonneg _).trans (hcB z₀)) hcm hcB

theorem memLp_ofReal_mul {c : α → ℝ} {B : ℝ} (hcm : Measurable c) (hcB : ∀ z, |c z| ≤ B)
    {h : α → ℂ} (hh : MemLp h p μ) : MemLp (fun z => (c z : ℂ) * h z) p μ :=
  memLp_iff.2 ((eLpNorm_ofReal_mul_le hcm hcB h).trans_lt
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (memLp_iff.1 hh)))

/-- `‖c h‖ = c ‖h‖` for a constant `c ≥ 0` and a real function `h`. -/
theorem eLpNorm_const_mul_real {c : ℝ} (hc : 0 ≤ c) (h : α → ℝ) :
    eLpNorm (fun z => c * h z) p μ = ENNReal.ofReal c * eLpNorm h p μ := by
  have := eLpNorm_const_smul c h p μ
  rw [Real.eNorm_eq_ofReal hc] at this
  exact this

end Mul

theorem continuous_dT {f : ℝ × (Fin d → ℝ) → ℝ} (hf : ContDiff ℝ 1 f) : Continuous (dT f) :=
  (hf.continuous_fderiv one_ne_zero).clm_apply continuous_const

theorem continuous_dX {f : ℝ × (Fin d → ℝ) → ℝ} (hf : ContDiff ℝ 1 f) (i : Fin d) :
    Continuous (dX f i) :=
  (hf.continuous_fderiv one_ne_zero).clm_apply continuous_const

/-- **The product of `g ∈ G(Q)` with a `C¹` function** with bounded first derivatives. -/
theorem isLiftClassG_ofReal_mul {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp : p ≠ ∞)
    {Q : Set (ℝ × (Fin d → ℝ))} {g gt : ℝ × (Fin d → ℝ) → ℂ}
    {gx : Fin d → ℝ × (Fin d → ℝ) → ℂ} (hg : IsLiftClassG p Q g gt gx)
    {f : ℝ × (Fin d → ℝ) → ℝ} (hf : ContDiff ℝ 1 f) {B : ℝ} (hfB : ∀ z, |f z| ≤ B)
    (hfT : ∀ z, |dT f z| ≤ B) (hfX : ∀ i z, |dX f i z| ≤ B) :
    IsLiftClassG p Q (fun z => (f z : ℂ) * g z)
      (fun z => (dT f z : ℂ) * g z + (f z : ℂ) * gt z)
      (fun i z => (dX f i z : ℂ) * g z + (f z : ℂ) * gx i z) := by
  set μ := volume.restrict Q
  have hfd : Differentiable ℝ f := hf.differentiable one_ne_zero
  have hfc : Continuous f := hf.continuous
  obtain ⟨gs, hgs, l0, lT, lX⟩ := HalfSpaceLift.IsLiftClassG.exists_smooth_compact hp1 hp hg
  obtain ⟨hg0, hgt, hgx, -⟩ := hg
  refine isLiftClassG_of_C1_approx hp1 hp (memLp_ofReal_mul hfc.measurable hfB hg0)
    ((memLp_ofReal_mul (continuous_dT hf).measurable hfT hg0).add
      (memLp_ofReal_mul hfc.measurable hfB hgt))
    (fun i => (memLp_ofReal_mul (continuous_dX hf i).measurable (hfX i) hg0).add
      (memLp_ofReal_mul hfc.measurable hfB (hgx i))) fun ε hε => ?_
  set c := ENNReal.ofReal B
  have tc : ∀ {a : ℕ → ℝ≥0∞}, Tendsto a atTop (𝓝 0) → Tendsto (fun n => c * a n) atTop (𝓝 0) :=
    fun ha => by simpa using ENNReal.Tendsto.const_mul ha (Or.inr ENNReal.ofReal_ne_top)
  have t0 := tc l0
  have tT := (tc l0).add (tc lT)
  have tX := fun i => (tc l0).add (tc (lX i))
  rw [add_zero] at tT
  simp only [add_zero] at tX
  obtain ⟨n, h0n, hTn, hXn⟩ := ((ENNReal.tendsto_nhds_zero.1 t0 ε hε).and
    ((ENNReal.tendsto_nhds_zero.1 tT ε hε).and
      (eventually_all.2 fun i => ENNReal.tendsto_nhds_zero.1 (tX i) ε hε))).exists
  obtain ⟨hs, hsc⟩ := hgs n
  have hψ1 : ContDiff ℝ 1 (gs n) := hs.of_le (by simp)
  have hψd : Differentiable ℝ (gs n) := hψ1.differentiable one_ne_zero
  have hF : ContDiff ℝ 1 fun z => (f z : ℂ) * gs n z :=
    (Complex.ofRealCLM.contDiff.comp hf).mul hψ1
  have hFc : HasCompactSupport fun z => (f z : ℂ) * gs n z :=
    hsc.mul_left (f := fun z => (f z : ℂ))
  have hFd : ∀ z v, fderiv ℝ (fun z => (f z : ℂ) * gs n z) z v =
      (f z : ℂ) * fderiv ℝ (gs n) z v + gs n z * (fderiv ℝ f z v : ℂ) :=
    fun z v => BoundaryStraightening.fderiv_ofReal_mul_apply hfd hψd z v
  refine ⟨_, hF, (hF.continuous.memLp_of_hasCompactSupport hFc).restrict Q, fun a =>
    (((hF.continuous_fderiv one_ne_zero).clm_apply continuous_const).memLp_of_hasCompactSupport
      (hFc.fderiv_apply (𝕜 := ℝ) _)).restrict Q, ?_, ?_, fun i => ?_⟩
  · have e : (fun z => (f z : ℂ) * gs n z - (f z : ℂ) * g z) =
        fun z => (f z : ℂ) * (gs n - g) z := funext fun z => by simp [mul_sub]
    rw [e]
    exact (eLpNorm_ofReal_mul_le hfc.measurable hfB _).trans h0n
  · have e : (fun z => fderiv ℝ (fun z => (f z : ℂ) * gs n z) z dirT -
        ((dT f z : ℂ) * g z + (f z : ℂ) * gt z)) =
        (fun z => (dT f z : ℂ) * (gs n - g) z) +
          fun z => (f z : ℂ) * (HalfSpaceLift.dTc (gs n) - gt) z := funext fun z => by
      simp only [hFd, Pi.add_apply, Pi.sub_apply, HalfSpaceLift.dTc, dT, dirT]
      ring
    rw [e]
    exact (eLpNorm_add_le hp1).trans ((add_le_add
      (eLpNorm_ofReal_mul_le (continuous_dT hf).measurable hfT _)
      (eLpNorm_ofReal_mul_le hfc.measurable hfB _)).trans hTn)
  · have e : (fun z => fderiv ℝ (fun z => (f z : ℂ) * gs n z) z (dirX i) -
        ((dX f i z : ℂ) * g z + (f z : ℂ) * gx i z)) =
        (fun z => (dX f i z : ℂ) * (gs n - g) z) +
          fun z => (f z : ℂ) * (HalfSpaceLift.dXc (gs n) i - gx i) z := funext fun z => by
      simp only [hFd, Pi.add_apply, Pi.sub_apply, HalfSpaceLift.dXc, dX, dirX]
      ring
    rw [e]
    exact (eLpNorm_add_le hp1).trans ((add_le_add
      (eLpNorm_ofReal_mul_le (continuous_dX hf i).measurable (hfX i) _)
      (eLpNorm_ofReal_mul_le hfc.measurable hfB _)).trans (hXn i))

/-- `|D(f g)| ≤ d B |g| + B |Dg|` pointwise. -/
theorem gradNorm_ofReal_mul_le {X : Type*} {f : X → ℝ} {fx : Fin d → X → ℝ} {B : ℝ}
    (hfB : ∀ z, |f z| ≤ B) (hfX : ∀ i z, |fx i z| ≤ B) (g : X → ℂ) (gx : Fin d → X → ℂ)
    (z : X) :
    gradNorm (fun i z => (fx i z : ℂ) * g z + (f z : ℂ) * gx i z) z ≤
      (d * B) * ‖g z‖ + B * gradNorm gx z := by
  refine (gradNorm_add_le _ _ z).trans (add_le_add ?_ ?_)
  · refine (gradNorm_le_sum _ z).trans ?_
    calc ∑ i, ‖(fx i z : ℂ) * g z‖ ≤ ∑ _i : Fin d, B * ‖g z‖ :=
          Finset.sum_le_sum fun i _ => by
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
            exact mul_le_mul_of_nonneg_right (hfX i z) (norm_nonneg _)
      _ = (d * B) * ‖g z‖ := by simp [Finset.sum_const, nsmul_eq_mul, mul_assoc]
  · have e : ∑ i, ‖(f z : ℂ) * gx i z‖ ^ 2 = f z ^ 2 * ∑ i, ‖gx i z‖ ^ 2 := by
      simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs,
        Finset.mul_sum]
    rw [gradNorm, gradNorm, e, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs]
    exact mul_le_mul_of_nonneg_right (hfB z) (Real.sqrt_nonneg _)

/-- **The `G`-norm of the product**, `λ ≥ 1`:
`‖f g‖_{G,λ} ≤ B ‖g‖_{G,λ} + (d + 1) B ‖g‖`. -/
theorem gNormH_ofReal_mul_le {p : ℝ≥0∞} (hp1 : 1 ≤ p) {Q : Set (ℝ × (Fin d → ℝ))} {lam : ℝ}
    (hlam : 1 ≤ lam) {g gt : ℝ × (Fin d → ℝ) → ℂ} {gx : Fin d → ℝ × (Fin d → ℝ) → ℂ}
    (hgm : AEStronglyMeasurable g (volume.restrict Q))
    (hgxm : ∀ i, AEStronglyMeasurable (gx i) (volume.restrict Q))
    {f : ℝ × (Fin d → ℝ) → ℝ} (hf : ContDiff ℝ 1 f) {B : ℝ} (hfB : ∀ z, |f z| ≤ B)
    (hfT : ∀ z, |dT f z| ≤ B) (hfX : ∀ i z, |dX f i z| ≤ B) :
    gNormH p Q lam (fun z => (f z : ℂ) * g z)
      (fun z => (dT f z : ℂ) * g z + (f z : ℂ) * gt z)
      (fun i z => (dX f i z : ℂ) * g z + (f z : ℂ) * gx i z) ≤
      ENNReal.ofReal B * gNormH p Q lam g gt gx +
        ENNReal.ofReal ((d + 1) * B) * eLpNorm g p (volume.restrict Q) := by
  set μ := volume.restrict Q
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hfB 0)
  have hfc : Continuous f := hf.continuous
  -- the three terms
  have hm : AEStronglyMeasurable (gradNorm fun i z => (dX f i z : ℂ) * g z + (f z : ℂ) * gx i z)
      μ := aestronglyMeasurable_gradNorm fun i =>
    ((Complex.continuous_ofReal.comp (continuous_dX hf i)).aestronglyMeasurable.mul hgm).add
      ((Complex.continuous_ofReal.comp hfc).aestronglyMeasurable.mul (hgxm i))
  have h1 : eLpNorm (gradNorm fun i z => (dX f i z : ℂ) * g z + (f z : ℂ) * gx i z) p μ ≤
      ENNReal.ofReal (d * B) * eLpNorm g p μ + ENNReal.ofReal B * eLpNorm (gradNorm gx) p μ := by
    calc _ ≤ eLpNorm (fun z => (d * B) * ‖g z‖ + B * gradNorm gx z) p μ :=
          eLpNorm_mono_real hm fun z => by
            rw [Real.norm_of_nonneg (gradNorm_nonneg _ _)]
            exact gradNorm_ofReal_mul_le hfB hfX g gx z
      _ ≤ eLpNorm (fun z => (d * B) * ‖g z‖) p μ + eLpNorm (fun z => B * gradNorm gx z) p μ :=
          eLpNorm_add_le (f := fun z => (d * B) * ‖g z‖) (g := fun z => B * gradNorm gx z) hp1
      _ = _ := by
          rw [eLpNorm_const_mul_real (by positivity), eLpNorm_const_mul_real hB0,
            eLpNorm_norm g hgm]
  have h2 : eLpNorm (fun z => (f z : ℂ) * g z) p μ ≤ ENNReal.ofReal B * eLpNorm g p μ :=
    eLpNorm_ofReal_mul_le hfc.measurable hfB g
  have h3 : eLpNorm (fun z => (dT f z : ℂ) * g z + (f z : ℂ) * gt z) p μ ≤
      ENNReal.ofReal B * eLpNorm g p μ + ENNReal.ofReal B * eLpNorm gt p μ :=
    (eLpNorm_add_le hp1).trans (add_le_add
      (eLpNorm_ofReal_mul_le (continuous_dT hf).measurable hfT g)
      (eLpNorm_ofReal_mul_le hfc.measurable hfB gt))
  have hs' : ENNReal.ofReal (Real.sqrt lam)⁻¹ ≤ 1 :=
    ENNReal.ofReal_le_one.2 (inv_le_one_of_one_le₀ (Real.one_le_sqrt.2 hlam))
  have hadd : ENNReal.ofReal (((d : ℝ) + 1) * B) = ENNReal.ofReal ((d : ℝ) * B) +
      ENNReal.ofReal B := by
    rw [add_mul, one_mul, ENNReal.ofReal_add (by positivity) hB0]
  unfold gNormH
  set s := ENNReal.ofReal (Real.sqrt lam)
  set s' := ENNReal.ofReal (Real.sqrt lam)⁻¹
  set b := eLpNorm g p μ
  set Bf := ENNReal.ofReal B
  calc _ ≤ (ENNReal.ofReal (d * B) * b + Bf * eLpNorm (gradNorm gx) p μ) + s * (Bf * b) +
        s' * (Bf * b + Bf * eLpNorm gt p μ) := by gcongr
    _ ≤ (ENNReal.ofReal (d * B) * b + Bf * eLpNorm (gradNorm gx) p μ) + s * (Bf * b) +
        (Bf * b + s' * (Bf * eLpNorm gt p μ)) :=
        add_le_add_right (le_of_eq_of_le (mul_add _ _ _)
          (add_le_add_left (mul_le_of_le_one_left zero_le hs') _)) _
    _ = Bf * (eLpNorm (gradNorm gx) p μ + s * b + s' * eLpNorm gt p μ) +
        (ENNReal.ofReal (d * B) + Bf) * b := by ring
    _ = _ := by rw [hadd]

/-- **The `G`-norm of the product**, `λ ≥ 1`: `‖f g‖_{G,λ} ≤ (d + 2) B ‖g‖_{G,λ}`. -/
theorem gNormH_ofReal_mul_le' {p : ℝ≥0∞} (hp1 : 1 ≤ p) {Q : Set (ℝ × (Fin d → ℝ))} {lam : ℝ}
    (hlam : 1 ≤ lam) {g gt : ℝ × (Fin d → ℝ) → ℂ} {gx : Fin d → ℝ × (Fin d → ℝ) → ℂ}
    (hgm : AEStronglyMeasurable g (volume.restrict Q))
    (hgxm : ∀ i, AEStronglyMeasurable (gx i) (volume.restrict Q))
    {f : ℝ × (Fin d → ℝ) → ℝ} (hf : ContDiff ℝ 1 f) {B : ℝ} (hfB : ∀ z, |f z| ≤ B)
    (hfT : ∀ z, |dT f z| ≤ B) (hfX : ∀ i z, |dX f i z| ≤ B) :
    gNormH p Q lam (fun z => (f z : ℂ) * g z)
      (fun z => (dT f z : ℂ) * g z + (f z : ℂ) * gt z)
      (fun i z => (dX f i z : ℂ) * g z + (f z : ℂ) * gx i z) ≤
      ENNReal.ofReal ((d + 2) * B) * gNormH p Q lam g gt gx := by
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hfB 0)
  have hb : eLpNorm g p (volume.restrict Q) ≤ gNormH p Q lam g gt gx := by
    have hs : 1 ≤ ENNReal.ofReal (Real.sqrt lam) := by
      rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (Real.one_le_sqrt.2 hlam)
    exact (le_mul_of_one_le_left zero_le hs).trans (le_add_right le_add_self)
  have hadd : ENNReal.ofReal (((d : ℝ) + 2) * B) = ENNReal.ofReal B +
      ENNReal.ofReal (((d : ℝ) + 1) * B) := by
    rw [← ENNReal.ofReal_add hB0 (by positivity)]
    congr 1; ring
  refine (gNormH_ofReal_mul_le hp1 hlam hgm hgxm hf hfB hfT hfX).trans ?_
  rw [hadd, add_mul (ENNReal.ofReal B)]
  gcongr

end ReactionDiffusionLib.ParabolicOblique.Assembly

end

/-!
## The gauged boundary data

In the Robin step of the boundary piece (`lemmaR_boundary_neumannCyl`,
`exists_boundary_piece_gauge_le`) the gauged function `V = f w` satisfies the Neumann condition
`D_0 V − ĝ ∈ W̊` with data `ĝ = f g + h w`, where `f = η e^{φ}` and `h = (D_0 η) e^{φ}` are `C¹`
with bounded first derivatives, `g ∈ G` and `w ∈ W^{1,2}_p`. Here (`gaugeData_isLiftClassG_le`):

* `ĝ ∈ G(Q)`, with `ĝ_t = f_t g + f g_t + h_t w + h w_t` and
  `D_i ĝ = D_i f g + f D_i g + D_i h w + h D_i w`;
* for `λ ≥ 1` and `|f|, |∂_t f|, |D_i f|, |h|, |∂_t h|, |D_i h| ≤ B`:
  `‖ĝ‖_{G,λ} ≤ (d + 2) B ‖g‖_{G,λ} + (d + 2) B λ^{-1/2} ‖w‖_{W,λ}`.

This is the hypothesis `hGh` of `exists_boundary_piece_gauge_le` with `C_f ≥ (d + 2) B`,
`G = ‖g‖_{G,λ}` and `δ ≥ (d + 2) B λ^{-1/2}`. `gaugeData_isLiftClassG_le_neumannCyl` is the
version on `neumannCyl k T` (every `T : WithBot ℝ`), where the `C²` approximants of `w` exist
(`hasSmoothW12pApprox_neumannCyl_all`).

### References

* N. V. Krylov, *Lectures on Elliptic and Parabolic Equations in Sobolev Spaces*, Graduate
  Studies in Mathematics 96, AMS, 2008, Definition 2.2.1 and Chapter 2.
-/

@[expose] public section

namespace ReactionDiffusionLib.ParabolicOblique.Assembly

open MeasureTheory Filter Topology Set ReactionDiffusionLib.Krylov
  ReactionDiffusionLib.ParabolicOblique.ChangeOfVariables
  ReactionDiffusionLib.ParabolicOblique.HalfSpaceNeumann
open scoped ENNReal NNReal

variable {d : ℕ}

/-- **The gauged data `f g + h w`**: membership in `G(Q)` and the `G`-norm bound. -/
theorem gaugeData_isLiftClassG_le {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp : p ≠ ∞)
    {Q : Set (ℝ × (Fin d → ℝ))} {lam : ℝ} (hlam : 1 ≤ lam)
    {g gt : ℝ × (Fin d → ℝ) → ℂ} {gx : Fin d → ℝ × (Fin d → ℝ) → ℂ}
    (hg : IsLiftClassG p Q g gt gx)
    {w wt : ℝ × (Fin d → ℝ) → ℂ} {wx : Fin d → ℝ × (Fin d → ℝ) → ℂ}
    {wxx : Fin d → Fin d → ℝ × (Fin d → ℝ) → ℂ} (hw : IsW12pSobolev p Q w wt wx wxx)
    (happ : HasSmoothW12pApprox p Q w wt wx wxx)
    {f h : ℝ × (Fin d → ℝ) → ℝ} (hf : ContDiff ℝ 1 f) (hh : ContDiff ℝ 1 h) {B : ℝ}
    (hfB : ∀ z, |f z| ≤ B) (hfT : ∀ z, |dT f z| ≤ B) (hfX : ∀ i z, |dX f i z| ≤ B)
    (hhB : ∀ z, |h z| ≤ B) (hhT : ∀ z, |dT h z| ≤ B) (hhX : ∀ i z, |dX h i z| ≤ B) :
    IsLiftClassG p Q (fun z => (f z : ℂ) * g z + (h z : ℂ) * w z)
      (fun z => ((dT f z : ℂ) * g z + (f z : ℂ) * gt z) +
        ((dT h z : ℂ) * w z + (h z : ℂ) * wt z))
      (fun i z => ((dX f i z : ℂ) * g z + (f z : ℂ) * gx i z) +
        ((dX h i z : ℂ) * w z + (h z : ℂ) * wx i z)) ∧
    gNormH p Q lam (fun z => (f z : ℂ) * g z + (h z : ℂ) * w z)
      (fun z => ((dT f z : ℂ) * g z + (f z : ℂ) * gt z) +
        ((dT h z : ℂ) * w z + (h z : ℂ) * wt z))
      (fun i z => ((dX f i z : ℂ) * g z + (f z : ℂ) * gx i z) +
        ((dX h i z : ℂ) * w z + (h z : ℂ) * wx i z)) ≤
      ENNReal.ofReal ((d + 2) * B) * gNormH p Q lam g gt gx +
        ENNReal.ofReal ((d + 2) * B) * ENNReal.ofReal (Real.sqrt lam)⁻¹ *
          BoundaryStraightening.wNormLam p Q lam w wt wx wxx := by
  have hG1 := isLiftClassG_ofReal_mul hp1 hp hg hf hfB hfT hfX
  have hW := isLiftClassG_of_isW12pSobolev hp1 hp hw happ
  have hG2 := isLiftClassG_ofReal_mul hp1 hp hW hh hhB hhT hhX
  refine ⟨isLiftClassG_add hp1 hG1 hG2, ?_⟩
  refine (gNormH_add_le hp1 lam (fun i => (hG1.2.2.1 i).aestronglyMeasurable)
    (fun i => (hG2.2.2.1 i).aestronglyMeasurable)).trans (add_le_add ?_ ?_)
  · exact gNormH_ofReal_mul_le' hp1 hlam hg.1.aestronglyMeasurable
      (fun i => (hg.2.2.1 i).aestronglyMeasurable) hf hfB hfT hfX
  · refine (gNormH_ofReal_mul_le' hp1 hlam hw.1.aestronglyMeasurable
      (fun i => (hw.2.2.1 i).aestronglyMeasurable) hh hhB hhT hhX).trans ?_
    rw [mul_assoc]
    gcongr
    exact gNormH_le_wNormLam hp1 (zero_lt_one.trans_le hlam) w wt wxx
      (fun i => (hw.2.2.1 i).aestronglyMeasurable)

/-- **The gauged data on `neumannCyl k T`** (every `T : WithBot ℝ`): the input `hGh` of
`exists_boundary_piece_gauge_le`. -/
theorem gaugeData_isLiftClassG_le_neumannCyl {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp : p ≠ ∞)
    {k : Fin d} (T : WithBot ℝ) {lam : ℝ} (hlam : 1 ≤ lam)
    {g gt : ℝ × (Fin d → ℝ) → ℂ} {gx : Fin d → ℝ × (Fin d → ℝ) → ℂ}
    (hg : IsLiftClassG p (neumannCyl k T) g gt gx)
    {w wt : ℝ × (Fin d → ℝ) → ℂ} {wx : Fin d → ℝ × (Fin d → ℝ) → ℂ}
    {wxx : Fin d → Fin d → ℝ × (Fin d → ℝ) → ℂ}
    (hw : IsW12pSobolev p (neumannCyl k T) w wt wx wxx)
    {f h : ℝ × (Fin d → ℝ) → ℝ} (hf : ContDiff ℝ 1 f) (hh : ContDiff ℝ 1 h) {B : ℝ}
    (hfB : ∀ z, |f z| ≤ B) (hfT : ∀ z, |dT f z| ≤ B) (hfX : ∀ i z, |dX f i z| ≤ B)
    (hhB : ∀ z, |h z| ≤ B) (hhT : ∀ z, |dT h z| ≤ B) (hhX : ∀ i z, |dX h i z| ≤ B) :
    IsLiftClassG p (neumannCyl k T) (fun z => (f z : ℂ) * g z + (h z : ℂ) * w z)
      (fun z => ((dT f z : ℂ) * g z + (f z : ℂ) * gt z) +
        ((dT h z : ℂ) * w z + (h z : ℂ) * wt z))
      (fun i z => ((dX f i z : ℂ) * g z + (f z : ℂ) * gx i z) +
        ((dX h i z : ℂ) * w z + (h z : ℂ) * wx i z)) ∧
    gNormH p (neumannCyl k T) lam (fun z => (f z : ℂ) * g z + (h z : ℂ) * w z)
      (fun z => ((dT f z : ℂ) * g z + (f z : ℂ) * gt z) +
        ((dT h z : ℂ) * w z + (h z : ℂ) * wt z))
      (fun i z => ((dX f i z : ℂ) * g z + (f z : ℂ) * gx i z) +
        ((dX h i z : ℂ) * w z + (h z : ℂ) * wx i z)) ≤
      ENNReal.ofReal ((d + 2) * B) * gNormH p (neumannCyl k T) lam g gt gx +
        ENNReal.ofReal ((d + 2) * B) * ENNReal.ofReal (Real.sqrt lam)⁻¹ *
          BoundaryStraightening.wNormLam p (neumannCyl k T) lam w wt wx wxx :=
  gaugeData_isLiftClassG_le hp1 hp hlam hg hw (hasSmoothW12pApprox_neumannCyl_all hp1 hp T hw)
    hf hh hfB hfT hfX hhB hhT hhX

end ReactionDiffusionLib.ParabolicOblique.Assembly

end
