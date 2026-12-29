/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.LamLou.Internal.StrongMax.Barrier
public import ReactionDiffusionLib.LamLou.Internal.StrongMax.InteriorPositivity
public import ReactionDiffusionLib.LamLou.Internal.StrongMax.SmoothW2p
import ReactionDiffusionLib.GilbargTrudinger.Internal.GT98.Cor924Setup
import ReactionDiffusionLib.ObliqueProblem.Internal.MaximumPrinciple.BoundaryDerivative
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Normed.Module.RCLike.Real
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas

/-!
# The Hopf boundary point lemma for strong supersolutions

The second step of the proof of Lam–Lou, Lemma 1.3.5: "In the latter case `w > 0` in `Ω` and
`w(x₀) = 0` for some `x₀ ∈ ∂Ω`. By the Hopf boundary lemma, this implies that `Bw = pⁱDᵢw` …
at `x₀`", with the footnote: "By the Alexandrov–Bakelman–Pucci maximum principle [16,
Theorem 9.1], one can repeat the proof of [16, Lemma 3.4] … to compare the supersolution `w` (in
the strong sense) with the barrier function."

Lean route. The comparison of `w` with the barrier `εh` in the annulus
`A = B_R(y) \ B̄_{R/2}(y)` needs a weak maximum principle for `W^{2,n}` strong subsolutions with
`c ≤ 0`. It is derived here from the openness of the zero set of nonnegative strong
supersolutions (`eq_zero_on_ball_of_strongOp_nonpos`, i.e. Gilbarg–Trudinger, Theorem 9.22), in
place of the Alexandrov–Bakelman–Pucci principle: if `v` had a positive maximum `M` over `Ā`, the
set `{v = M} ∩ A` would be open and closed in `ℝⁿ`, nonempty and not all of `ℝⁿ`
(`nonpos_of_strongOp_nonneg`).

As in Gilbarg–Trudinger, Lemma 3.4, the zeroth-order coefficient is replaced by `min c 0`, which
keeps `w` a supersolution because `w ≥ 0`; no sign condition on `c` is needed.

## Main statements

* `ReactionDiffusionLib.LamLou.StrongMax.nonpos_of_strongOp_nonneg`: weak maximum principle.
* `ReactionDiffusionLib.LamLou.StrongMax.exists_pos_mul_le_of_strongOp_nonpos`: `w` grows at
  least linearly along the inward radius of an interior ball.
* `ReactionDiffusionLib.LamLou.StrongMax.fderiv_apply_inward_pos`: the inward derivative at a
  boundary zero is positive (Hopf).
* `ReactionDiffusionLib.LamLou.StrongMax.fderiv_apply_neg_of_inner_pos`: hence `pⁱDᵢw(x₀) < 0`
  for every `p` pointing out of the interior ball.

## References

* K.-Y. Lam and Y. Lou, *Introduction to Reaction-Diffusion Equations*, Springer, 2022,
  Lemma 1.3.5 and its proof.
* D. Gilbarg and N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*,
  2nd ed., Springer, Lemma 3.4 and Theorem 9.22.
-/

public section

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal RealInnerProductSpace

namespace ReactionDiffusionLib.LamLou.StrongMax

open ReactionDiffusionLib.GilbargTrudinger

variable {n : ℕ}

/-- `L(u + M) = Lu + cM`. -/
theorem strongOp_add_const (a : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (c u : EuclideanSpace ℝ (Fin n) → ℝ) (Du : Fin n → EuclideanSpace ℝ (Fin n) → ℝ)
    (D2u : Fin n → Fin n → EuclideanSpace ℝ (Fin n) → ℝ) (M : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    strongOp a b c (fun x ↦ u x + M) Du D2u x = strongOp a b c u Du D2u x + c x * M := by
  simp only [strongOp]
  ring

/-- Changing the zeroth-order coefficient. -/
theorem strongOp_change_c (a : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (c c' u : EuclideanSpace ℝ (Fin n) → ℝ) (Du : Fin n → EuclideanSpace ℝ (Fin n) → ℝ)
    (D2u : Fin n → Fin n → EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    strongOp a b c' u Du D2u x = strongOp a b c u Du D2u x + (c' x - c x) * u x := by
  simp only [strongOp]
  ring

/-- **Weak maximum principle for strong subsolutions**, derived from the weak Harnack
inequality. Let `A` be a bounded open set, `A ≠ ℝⁿ`, (9.47) hold in `A` with `c ≤ 0`, and
`v ∈ W^{2,n}(A)` be continuous on `Ā` with `Lv ≥ 0` almost everywhere in `A` and `v ≤ 0` on
`∂A`. Then `v ≤ 0` in `A`. -/
theorem nonpos_of_strongOp_nonneg (hn : 0 < n) {A : Set (EuclideanSpace ℝ (Fin n))}
    (hA : IsOpen A) (hAb : Bornology.IsBounded A) (hAu : A ≠ univ)
    {a : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {b : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {c : EuclideanSpace ℝ (Fin n) → ℝ} {lam γ ν : ℝ} (hcond : Condition947 A a b c lam γ ν)
    (hc : ∀ x ∈ A, c x ≤ 0) {v : EuclideanSpace ℝ (Fin n) → ℝ}
    {Dv : Fin n → EuclideanSpace ℝ (Fin n) → ℝ}
    {D2v : Fin n → Fin n → EuclideanSpace ℝ (Fin n) → ℝ} (hW : HasW2pWeakDerivs A n v Dv D2v)
    (hL : ∀ᵐ x ∂(volume.restrict A), 0 ≤ strongOp a b c v Dv D2v x)
    (hcont : ContinuousOn v (closure A)) (hfr : ∀ z ∈ frontier A, v z ≤ 0) :
    ∀ x ∈ A, v x ≤ 0 := by
  by_contra hcon
  push Not at hcon
  obtain ⟨x₁, hx₁A, hx₁⟩ := hcon
  obtain ⟨xs, hxs, hmax⟩ :=
    hAb.isCompact_closure.exists_isMaxOn ⟨x₁, subset_closure hx₁A⟩ hcont
  set M := v xs with hMdef
  have hM : 0 < M := hx₁.trans_le (hmax (subset_closure hx₁A))
  have hmemA : ∀ z ∈ closure A, v z = M → z ∈ A := by
    intro z hz hvz
    by_contra hzA
    have hfz : z ∈ frontier A := ⟨hz, by rwa [hA.interior_eq]⟩
    linarith [hfr z hfz]
  have hxsA : xs ∈ A := hmemA xs hxs rfl
  have hfin : volume A ≠ ∞ := hAb.measure_lt_top.ne
  have hWu : HasW2pWeakDerivs A n (fun x ↦ -1 * v x + M) (fun i x ↦ -1 * Dv i x)
      (fun i j x ↦ -1 * D2v i j x) :=
    Internal.GT98.HasW2pWeakDerivs.add_const (HasW2pWeakDerivs.const_mul hW (-1)) hfin M
  have hLu : ∀ᵐ x ∂(volume.restrict A), strongOp a b c (fun x ↦ -1 * v x + M)
      (fun i x ↦ -1 * Dv i x) (fun i j x ↦ -1 * D2v i j x) x ≤ 0 := by
    filter_upwards [hL, ae_restrict_mem hA.measurableSet] with x hx hxA
    rw [strongOp_add_const a b c (fun x ↦ -1 * v x), strongOp_const_mul]
    nlinarith [hc x hxA]
  have hucont : ContinuousOn (fun x ↦ -1 * v x + M) A :=
    (continuousOn_const.mul (hcont.mono subset_closure)).add continuousOn_const
  have hunonneg : ∀ x ∈ A, 0 ≤ -1 * v x + M := fun x hx ↦ by
    have := hmax (subset_closure hx)
    simp only [mem_ofPred_eq] at this
    linarith
  have hzero : ∀ x ∈ A, v x = M → ∃ r > 0, ball x r ⊆ A ∧ ∀ z ∈ ball x r, v z = M := by
    intro x hx hvx
    obtain ⟨r, hr, hb, hz⟩ := eq_zero_on_ball_of_strongOp_nonpos hn hA hcond
      (fun z hz ↦ by
        obtain ⟨r, hr, hb⟩ := Metric.isOpen_iff.1 hA z hz
        exact ⟨r, hr, hb, Internal.GT98.HasW2pWeakDerivs.mono' hWu hb⟩)
      hLu hucont hunonneg hx (by rw [hvx]; ring)
    exact ⟨r, hr, hb, fun z hzb ↦ by linarith [hz z hzb]⟩
  set S := A ∩ v ⁻¹' {M}
  have hSopen : IsOpen S := by
    refine Metric.isOpen_iff.2 fun x hx ↦ ?_
    obtain ⟨r, hr, hb, hz⟩ := hzero x hx.1 hx.2
    exact ⟨r, hr, fun z hzb ↦ show z ∈ A ∩ v ⁻¹' {M} from ⟨hb hzb, hz z hzb⟩⟩
  have hSclosed : IsClosed S := by
    have hC : IsClosed (closure A ∩ v ⁻¹' {M}) :=
      hcont.preimage_isClosed_of_isClosed isClosed_closure isClosed_singleton
    refine closure_subset_iff_isClosed.1 fun z hz ↦ ?_
    have hSC : S ⊆ closure A ∩ v ⁻¹' {M} := fun x hx ↦ ⟨subset_closure hx.1, hx.2⟩
    have hz' := closure_minimal hSC hC hz
    exact ⟨hmemA z hz'.1 hz'.2, hz'.2⟩
  rcases isClopen_iff.1 ⟨hSclosed, hSopen⟩ with h | h
  · have : xs ∈ S := ⟨hxsA, rfl⟩
    rw [h] at this
    exact this
  · exact hAu (eq_univ_of_univ_subset (h ▸ inter_subset_left))

/-- `|min c 0| ≤ |c|`. -/
theorem abs_min_zero_le (t : ℝ) : |min t 0| ≤ |t| :=
  abs_le.2 ⟨le_min (neg_abs_le _) (neg_nonpos.2 (abs_nonneg _)),
    (min_le_right _ _).trans (abs_nonneg _)⟩

/-- A point of `ℝⁿ`, `n ≥ 1`, at distance `ρ ≥ 0` from `y`. -/
theorem sphere_nonempty_of_pos (hn : 0 < n) (y : EuclideanSpace ℝ (Fin n)) {ρ : ℝ}
    (hρ : 0 ≤ ρ) : (sphere y ρ).Nonempty := by
  refine ⟨y + ρ • EuclideanSpace.single ⟨0, hn⟩ 1, ?_⟩
  rw [mem_sphere, dist_eq_norm, add_sub_cancel_left, norm_smul]
  simp [abs_of_nonneg hρ]

/-- **Comparison with the barrier** (the core of the Hopf lemma, Gilbarg–Trudinger, Lemma 3.4,
for strong supersolutions). Let `Ω` be open, `L` uniformly elliptic in `Ω` with bounded
coefficients, `w ∈ W^{2,p}(Ω)`, `p ≥ n ≥ 1`, continuous and nonnegative on `Ω̄`, positive in `Ω`,
with `Lw ≤ 0` almost everywhere in `Ω`, and let `B_R(y) ⊆ Ω`, `|x₀ - y| = R`. Then `w` grows at
least linearly along the radius from `x₀` to `y`: `κ s ≤ w(x₀ + s (y - x₀))` for `0 < s < 1/2`,
with some `κ > 0`. -/
theorem exists_pos_mul_le_of_strongOp_nonpos (hn : 0 < n)
    {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {a : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {b : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {c w : EuclideanSpace ℝ (Fin n) → ℝ} {Dw : Fin n → EuclideanSpace ℝ (Fin n) → ℝ}
    {D2w : Fin n → Fin n → EuclideanSpace ℝ (Fin n) → ℝ} {lam K : ℝ} {p : ℝ≥0∞}
    (hlam : 0 < lam)
    (hell : ∀ x ∈ Ω, ∀ ξ : EuclideanSpace ℝ (Fin n),
      lam * ‖ξ‖ ^ 2 ≤ ∑ i, ∑ j, a x i j * ξ i * ξ j)
    (hK : ∀ x ∈ Ω, (∀ i j, |a x i j| ≤ K) ∧ ‖b x‖ ≤ K ∧ |c x| ≤ K)
    (hW : HasW2pWeakDerivs Ω p w Dw D2w) (hnp : (n : ℝ≥0∞) ≤ p)
    (hL : ∀ᵐ x ∂(volume.restrict Ω), strongOp a b c w Dw D2w x ≤ 0)
    (hcont : ContinuousOn w (closure Ω)) (hnonneg : ∀ x ∈ closure Ω, 0 ≤ w x)
    (hpos : ∀ x ∈ Ω, 0 < w x) {y x₀ : EuclideanSpace ℝ (Fin n)} {R : ℝ} (hR : 0 < R)
    (hball : ball y R ⊆ Ω) (hx₀ : ‖x₀ - y‖ = R) :
    ∃ κ > 0, ∀ s ∈ Ioo (0 : ℝ) (1 / 2), κ * s ≤ w (x₀ + s • (y - x₀)) := by
  set ρ := R / 2 with hρdef
  have hρ : 0 < ρ := by positivity
  have hρR : ρ < R := by rw [hρdef]; linarith
  have hK0 : 0 ≤ K := (norm_nonneg _).trans (hK y (hball (mem_ball_self hR))).2.1
  set α := max 1 ((2 * n * K + 2 * K * R + K) / (4 * lam * ρ ^ 2)) with hαdef
  have hα1 : 1 ≤ α := le_max_left _ _
  have hα : 2 * n * K + 2 * K * R + K ≤ 4 * α * lam * ρ ^ 2 := by
    have h4 : 0 < 4 * lam * ρ ^ 2 := by positivity
    have := (div_le_iff₀ h4).1 (le_max_right 1 ((2 * n * K + 2 * K * R + K) / (4 * lam * ρ ^ 2)))
    linarith [show α * (4 * lam * ρ ^ 2) = 4 * α * lam * ρ ^ 2 by ring]
  -- the minimum `ε` of `w` on the inner sphere
  have hsph : sphere y ρ ⊆ Ω := (sphere_subset_ball hρR).trans hball
  obtain ⟨zm, hzm, hmin⟩ := (isCompact_sphere y ρ).exists_isMinOn
    (sphere_nonempty_of_pos hn y hρ.le) (hcont.mono (hsph.trans subset_closure))
  set ε := w zm
  have hε : 0 < ε := hpos zm (hsph hzm)
  -- the annulus
  set A := ball y R ∩ (closedBall y ρ)ᶜ with hAdef
  have hAΩ : A ⊆ Ω := inter_subset_left.trans hball
  have hAo : IsOpen A := isOpen_ball.inter isClosed_closedBall.isOpen_compl
  have hAb : Bornology.IsBounded A := isBounded_ball.subset inter_subset_left
  have hAu : A ≠ univ := fun h ↦ by
    have : y ∈ A := h ▸ mem_univ y
    exact this.2 (mem_closedBall_self hρ.le)
  have hfin : volume A ≠ ∞ := hAb.measure_lt_top.ne
  have hn1 : (1 : ℝ≥0∞) ≤ n := by exact_mod_cast hn
  set c₀ : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ min (c x) 0
  have hKA : ∀ x ∈ A, (∀ i j, |a x i j| ≤ K) ∧ ‖b x‖ ≤ K ∧ |c₀ x| ≤ K := fun x hx ↦
    ⟨(hK x (hAΩ hx)).1, (hK x (hAΩ hx)).2.1, (abs_min_zero_le _).trans (hK x (hAΩ hx)).2.2⟩
  have hcond := condition947_of_bounds hlam (fun x hx ↦ hell x (hAΩ hx)) hKA
  have hWw : HasW2pWeakDerivs A n w Dw D2w :=
    hasW2pWeakDerivs_of_le (Internal.GT98.HasW2pWeakDerivs.mono' hW hAΩ) hfin hn1 hnp
  have hWv := HasW2pWeakDerivs.add
    (HasW2pWeakDerivs.const_mul (hasW2pWeakDerivs_barrier hAb hn1 α R y (p := n)) ε)
    (HasW2pWeakDerivs.const_mul hWw (-1))
  have hLv : ∀ᵐ x ∂(volume.restrict A), 0 ≤ strongOp a b c₀
      (fun x ↦ ε * barrier α R y x + -1 * w x)
      (fun i x ↦ ε * barrierD α y i x + -1 * Dw i x)
      (fun i j x ↦ ε * barrierD2 α y i j x + -1 * D2w i j x) x := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hAΩ hL,
      ae_restrict_mem hAo.measurableSet] with x hx hxA
    rw [strongOp_add a b c₀ (fun x ↦ ε * barrier α R y x) (fun x ↦ -1 * w x),
      strongOp_const_mul, strongOp_const_mul, strongOp_change_c a b c c₀ w]
    have hxΩ := hAΩ hxA
    have h1 : 0 ≤ strongOp a b c₀ (barrier α R y) (barrierD α y) (barrierD2 α y) x := by
      have hdist1 : ρ ≤ ‖x - y‖ := by
        have := hxA.2
        simp only [mem_compl_iff, mem_closedBall, not_le, dist_eq_norm] at this
        exact this.le
      have hdist2 : ‖x - y‖ ≤ R := by
        have := hxA.1
        rw [mem_ball, dist_eq_norm] at this
        exact this.le
      exact strongOp_barrier_nonneg hlam hρ hα1 hα (hell x hxΩ)
        (fun i ↦ (hK x hxΩ).1 i i) (hK x hxΩ).2.1 (hKA x hxA).2.2 hdist1 hdist2
    have h2 : (c₀ x - c x) * w x ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (by simp [c₀]) (hpos x hxΩ).le
    nlinarith
  have hvcont : ContinuousOn (fun x ↦ ε * barrier α R y x + -1 * w x) (closure A) := by
    have hb : Continuous (barrier α R y) :=
      (continuous_gaussFactor α y).sub continuous_const
    exact (continuous_const.mul hb).continuousOn.add
      (continuousOn_const.mul (hcont.mono (closure_mono hAΩ)))
  have hfr : ∀ z ∈ frontier A, ε * barrier α R y z + -1 * w z ≤ 0 := by
    intro z hz
    have hzΩ : 0 ≤ w z := hnonneg z (closure_mono hAΩ (frontier_subset_closure hz))
    rcases frontier_inter_subset _ _ hz with ⟨hz1, -⟩ | ⟨-, hz2⟩
    · have hzR : ‖z - y‖ = R := by
        have := frontier_ball_subset_sphere hz1
        rwa [mem_sphere, dist_eq_norm] at this
      have : barrier α R y z = 0 := by simp [barrier, gaussFactor, hzR]
      rw [this]
      linarith
    · rw [frontier_compl] at hz2
      have hzρ := frontier_closedBall_subset_sphere hz2
      have hle : barrier α R y z ≤ 1 := by
        have : gaussFactor α y z ≤ 1 := by
          apply Real.exp_le_one_iff.2
          have : 0 ≤ α := by linarith
          nlinarith [norm_nonneg (z - y)]
        simp only [barrier]
        linarith [Real.exp_pos (-α * R ^ 2)]
      have hwz : ε ≤ w z := hmin hzρ
      nlinarith
  have hcomp := nonpos_of_strongOp_nonneg hn hAo hAb hAu hcond (fun x _ ↦ min_le_right _ _)
    hWv hLv hvcont hfr
  -- the linear lower bound
  refine ⟨ε * Real.exp (-α * R ^ 2) * α * R ^ 2, by positivity, fun s hs ↦ ?_⟩
  set xs := x₀ + s • (y - x₀)
  have hxsy : ‖xs - y‖ = (1 - s) * R := by
    have : xs - y = (1 - s) • (x₀ - y) := by
      simp only [xs, sub_smul, one_smul, smul_sub]
      abel
    rw [this, norm_smul, Real.norm_eq_abs, abs_of_pos (by linarith [hs.2]), hx₀]
  have hxsA : xs ∈ A := by
    refine ⟨?_, ?_⟩
    · rw [mem_ball, dist_eq_norm, hxsy]
      nlinarith [hs.1]
    · rw [mem_compl_iff, mem_closedBall, not_le, dist_eq_norm, hxsy, hρdef]
      nlinarith [hs.2]
  have hv := hcomp xs hxsA
  have hbar : Real.exp (-α * R ^ 2) * α * R ^ 2 * s ≤ barrier α R y xs := by
    simp only [barrier, gaussFactor, hxsy]
    set t₀ := -α * R ^ 2
    have he := Real.add_one_le_exp (-α * ((1 - s) * R) ^ 2 - t₀)
    have hsplit : Real.exp (-α * ((1 - s) * R) ^ 2) =
        Real.exp t₀ * Real.exp (-α * ((1 - s) * R) ^ 2 - t₀) := by
      rw [← Real.exp_add]
      ring_nf
    rw [hsplit]
    have hE0 := Real.exp_pos t₀
    have hgap : α * R ^ 2 * s ≤ -α * ((1 - s) * R) ^ 2 - t₀ := by
      have : 0 ≤ α * R ^ 2 * (s - s ^ 2) := by
        have : 0 ≤ s - s ^ 2 := by nlinarith [hs.1, hs.2]
        positivity
      simp only [t₀]
      nlinarith
    nlinarith
  have := mul_le_mul_of_nonneg_left hbar hε.le
  nlinarith

/-- **Hopf boundary point lemma for strong supersolutions** (Gilbarg–Trudinger, Lemma 3.4, for
`W^{2,p}` supersolutions, `p ≥ n`). Under the hypotheses of
`exists_pos_mul_le_of_strongOp_nonpos`, let moreover `w` be differentiable in `Ω` with a
derivative `Dw₁` continuous on `Ω̄` (`w ∈ C¹(Ω̄)`), and `w(x₀) = 0`. Then the derivative of `w`
at `x₀` in the inward direction `y - x₀` is positive. -/
theorem fderiv_apply_inward_pos (hn : 0 < n)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsOpen Ω)
    {a : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {b : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {c w : EuclideanSpace ℝ (Fin n) → ℝ} {Dw : Fin n → EuclideanSpace ℝ (Fin n) → ℝ}
    {D2w : Fin n → Fin n → EuclideanSpace ℝ (Fin n) → ℝ} {lam K : ℝ} {p : ℝ≥0∞}
    (hlam : 0 < lam)
    (hell : ∀ x ∈ Ω, ∀ ξ : EuclideanSpace ℝ (Fin n),
      lam * ‖ξ‖ ^ 2 ≤ ∑ i, ∑ j, a x i j * ξ i * ξ j)
    (hK : ∀ x ∈ Ω, (∀ i j, |a x i j| ≤ K) ∧ ‖b x‖ ≤ K ∧ |c x| ≤ K)
    (hW : HasW2pWeakDerivs Ω p w Dw D2w) (hnp : (n : ℝ≥0∞) ≤ p)
    (hL : ∀ᵐ x ∂(volume.restrict Ω), strongOp a b c w Dw D2w x ≤ 0)
    (hcont : ContinuousOn w (closure Ω)) (hnonneg : ∀ x ∈ closure Ω, 0 ≤ w x)
    (hpos : ∀ x ∈ Ω, 0 < w x) (hwd : DifferentiableOn ℝ w Ω)
    {Dw₁ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ}
    (hDw₁ : ContinuousOn Dw₁ (closure Ω)) (hDwEq : EqOn Dw₁ (fderiv ℝ w) Ω)
    {y x₀ : EuclideanSpace ℝ (Fin n)} {R : ℝ} (hR : 0 < R)
    (hball : ball y R ⊆ Ω) (hx₀ : ‖x₀ - y‖ = R) (hw₀ : w x₀ = 0) :
    0 < Dw₁ x₀ (y - x₀) := by
  obtain ⟨κ, hκ, hlow⟩ := exists_pos_mul_le_of_strongOp_nonpos hn hlam hell hK hW hnp hL hcont
    hnonneg hpos hR hball hx₀
  have hx₀cl : x₀ ∈ closure Ω := by
    refine closure_mono hball ?_
    rw [closure_ball y hR.ne', mem_closedBall, dist_eq_norm, hx₀]
  have hseg : ∀ t ∈ Ioo (0 : ℝ) (1 / 2), x₀ + t • (y - x₀) ∈ Ω := by
    intro t ht
    refine hball ?_
    have : x₀ + t • (y - x₀) - y = (1 - t) • (x₀ - y) := by
      simp only [sub_smul, one_smul, smul_sub]
      abel
    rw [mem_ball, dist_eq_norm, this, norm_smul, Real.norm_eq_abs,
      abs_of_pos (by linarith [ht.2]), hx₀]
    nlinarith [ht.1]
  have hEq : EqOn (fun x ↦ -Dw₁ x) (fderiv ℝ (fun x ↦ -w x)) Ω := fun x hx ↦ by
    simp only [fderiv_fun_neg, hDwEq hx]
  have h := ObliqueProblem.apply_le_of_sub_le_mul (u := fun x ↦ -w x) (Du := fun x ↦ -Dw₁ x)
    (k := -κ) hΩ hcont.neg hwd.neg hDw₁.neg hEq hx₀cl (by norm_num : (0 : ℝ) < 1 / 2) hseg
    (fun t ht ↦ by
      have := hlow t ht
      rw [hw₀]
      linarith)
  simp only [neg_apply] at h
  linarith

/-- **The oblique derivative at a boundary zero** (the contradiction in the proof of Lam–Lou,
Lemma 1.3.5). Under the hypotheses of `fderiv_apply_inward_pos`, every vector `p` pointing out of
the interior ball at `x₀` (`⟪p, x₀ - y⟫ > 0`) satisfies `pⁱDᵢw(x₀) < 0`. -/
theorem fderiv_apply_neg_of_inner_pos (hn : 0 < n)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsOpen Ω)
    {a : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {b : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {c w : EuclideanSpace ℝ (Fin n) → ℝ} {Dw : Fin n → EuclideanSpace ℝ (Fin n) → ℝ}
    {D2w : Fin n → Fin n → EuclideanSpace ℝ (Fin n) → ℝ} {lam K : ℝ} {p : ℝ≥0∞}
    (hlam : 0 < lam)
    (hell : ∀ x ∈ Ω, ∀ ξ : EuclideanSpace ℝ (Fin n),
      lam * ‖ξ‖ ^ 2 ≤ ∑ i, ∑ j, a x i j * ξ i * ξ j)
    (hK : ∀ x ∈ Ω, (∀ i j, |a x i j| ≤ K) ∧ ‖b x‖ ≤ K ∧ |c x| ≤ K)
    (hW : HasW2pWeakDerivs Ω p w Dw D2w) (hnp : (n : ℝ≥0∞) ≤ p)
    (hL : ∀ᵐ x ∂(volume.restrict Ω), strongOp a b c w Dw D2w x ≤ 0)
    (hcont : ContinuousOn w (closure Ω)) (hnonneg : ∀ x ∈ closure Ω, 0 ≤ w x)
    (hpos : ∀ x ∈ Ω, 0 < w x) (hwd : DifferentiableOn ℝ w Ω)
    {Dw₁ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ}
    (hDw₁ : ContinuousOn Dw₁ (closure Ω)) (hDwEq : EqOn Dw₁ (fderiv ℝ w) Ω)
    {y x₀ : EuclideanSpace ℝ (Fin n)} {R : ℝ} (hR : 0 < R)
    (hball : ball y R ⊆ Ω) (hx₀ : ‖x₀ - y‖ = R) (hw₀ : w x₀ = 0)
    {v : EuclideanSpace ℝ (Fin n)} (hv : 0 < ⟪v, x₀ - y⟫) : Dw₁ x₀ v < 0 := by
  have hν := fderiv_apply_inward_pos hn hΩ hlam hell hK hW hnp hL hcont hnonneg hpos hwd hDw₁
    hDwEq hR hball hx₀ hw₀
  have hx₀cl : x₀ ∈ closure Ω := by
    refine closure_mono hball ?_
    rw [closure_ball y hR.ne', mem_closedBall, dist_eq_norm, hx₀]
  have hEq : EqOn (fun x ↦ -Dw₁ x) (fderiv ℝ (fun x ↦ -w x)) Ω := fun x hx ↦ by
    simp only [fderiv_fun_neg, hDwEq hx]
  have hmax : IsMaxOn (fun x ↦ -w x) (closure Ω) x₀ := isMaxOn_iff.2 fun x hx ↦ by
    simp only [hw₀, neg_zero, neg_nonpos]
    exact hnonneg x hx
  have hin : ∀ u : EuclideanSpace ℝ (Fin n), 0 < ⟪u, y - x₀⟫ → 0 ≤ Dw₁ x₀ u := by
    intro u hu
    obtain ⟨ε, hε, hseg⟩ := ObliqueProblem.exists_add_smul_mem_ball hx₀ hu
    have h := ObliqueProblem.apply_nonpos_of_isMaxOn (u := fun x ↦ -w x)
      (Du := fun x ↦ -Dw₁ x) hΩ hcont.neg hwd.neg hDw₁.neg hEq hx₀cl hmax hε
      (fun t ht ↦ hball (hseg t ht))
    simp only [neg_apply] at h
    linarith
  set ν := y - x₀
  have hνν : ⟪ν, ν⟫ = R ^ 2 := by
    rw [real_inner_self_eq_norm_sq, norm_sub_rev, hx₀]
  have hvν : ⟪v, ν⟫ = -⟪v, x₀ - y⟫ := by
    rw [← inner_neg_right, neg_sub]
  set δ := ⟪v, x₀ - y⟫ / (2 * R ^ 2)
  have hδ : 0 < δ := by positivity
  have hδR : δ * R ^ 2 = ⟪v, x₀ - y⟫ / 2 := by
    simp only [δ]
    field_simp
  have hu : 0 < ⟪-v - δ • ν, ν⟫ := by
    rw [inner_sub_left, inner_neg_left, real_inner_smul_left, hνν, hvν, hδR]
    linarith
  have h := hin _ hu
  rw [map_sub, map_neg, map_smul, smul_eq_mul] at h
  nlinarith

end ReactionDiffusionLib.LamLou.StrongMax

end
