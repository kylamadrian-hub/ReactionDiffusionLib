module

public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Normed.Operator.Completeness
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Topology.MetricSpace.Contracting

/-!
# Global $C^{2,\delta}$ Inverse for Small-Derivative Perturbations of the Identity

Given a complete real normed space $E$ and a $C^{2,\delta}$ perturbation $R : E \to E$ satisfying
$\|DR(w)\| \le 1/2$ globally, the map $F(w) = w + R(w)$ is a global $C^{2,\delta}$ diffeomorphism
of $E$ onto $E$ with explicit uniform bi-Lipschitz, $C^1$, $C^2$, and $C^{2,\delta}$ bounds on
its global inverse $F^{-1}$.

## Main declarations

* `TauCeti.PDE.globalPerturbInv`: global inverse $F^{-1}$ of $w \mapsto w + R(w)$.
* `TauCeti.PDE.globalPerturbInv_right`, `TauCeti.PDE.globalPerturbInv_left`: bijection identities.
* `TauCeti.PDE.norm_globalPerturb_sub_le`, `TauCeti.PDE.norm_globalPerturbInv_sub_le`:
  global $(3/2)$- and $2$-Lipschitz bounds.
* `TauCeti.PDE.hasFDerivAt_globalPerturbInv`, `TauCeti.PDE.fderiv_globalPerturbInv_eq`,
  `TauCeti.PDE.norm_fderiv_globalPerturbInv_le`: exact first derivative formula and bound $\le 2$.
* `TauCeti.PDE.contDiff_two_globalPerturbInv`, `TauCeti.PDE.norm_fderiv_fderiv_globalPerturbInv_le`,
  `TauCeti.PDE.norm_fderiv_fderiv_globalPerturbInv_sub_le`: global $C^2$ regularity and uniform
  $C^2$ and $C^{2,\delta}$ bounds on the inverse.
-/

public section

noncomputable section

open Set Filter Topology
open scoped ENNReal NNReal

namespace TauCeti.PDE

section GlobalPerturbInverse

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- Global inverse of the perturbation map $w \mapsto w + R(w)$ on a Banach space $E$. -/
def globalPerturbInv (R : E → E) (y : E) : E :=
  Function.invFun (fun w : E ↦ w + R w) y

omit [CompleteSpace E] in
private lemma norm_sub_le_half_of_fderiv_le {R : E → E} (hR_cd : ContDiff ℝ 2 R)
    (hR_lip : ∀ w, ‖fderiv ℝ R w‖ ≤ (1 / 2 : ℝ)) (a b : E) :
    ‖R a - R b‖ ≤ (1 / 2 : ℝ) * ‖a - b‖ := by
  have hd : ∀ w ∈ (univ : Set E), DifferentiableAt ℝ R w :=
    fun w _ ↦ hR_cd.differentiable (by norm_num) w
  exact convex_univ.norm_image_sub_le_of_norm_fderiv_le hd (fun w _ ↦ hR_lip w)
    (mem_univ b) (mem_univ a)

private lemma existsUnique_globalPerturb {R : E → E} (hR_cd : ContDiff ℝ 2 R)
    (hR_lip : ∀ w, ‖fderiv ℝ R w‖ ≤ (1 / 2 : ℝ)) (y : E) :
    ∃! w : E, w + R w = y := by
  have hlip : ∀ a b, ‖R a - R b‖ ≤ (1 / 2 : ℝ) * ‖a - b‖ :=
    norm_sub_le_half_of_fderiv_le hR_cd hR_lip
  have hcontr : ContractingWith (1 / 2 : ℝ≥0) (fun w : E ↦ y - R w) := by
    refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun a b ↦ ?_⟩
    rw [dist_eq_norm, dist_eq_norm, sub_sub_sub_cancel_left, norm_sub_rev]
    exact_mod_cast hlip a b
  obtain ⟨w, hw_fix, _, _⟩ := hcontr.exists_fixedPoint 0 (edist_ne_top 0 (y - R 0))
  refine ⟨w, ?_, fun w' hw' ↦ ?_⟩
  · change y - R w = w at hw_fix
    exact eq_sub_iff_add_eq.mp hw_fix.symm
  · have hfix : y - R w = w := hw_fix
    have hEq : w + R w = y := eq_sub_iff_add_eq.mp hfix.symm
    have hdiff : w' - w = -(R w' - R w) := by
      have : (w' - w) + (R w' - R w) = 0 := by
        calc (w' - w) + (R w' - R w) = (w' + R w') - (w + R w) := by abel
          _ = y - y := by rw [hw', hEq]
          _ = 0 := sub_self y
      exact eq_neg_of_add_eq_zero_left this
    have hn : ‖w' - w‖ ≤ (1 / 2 : ℝ) * ‖w' - w‖ := by
      calc ‖w' - w‖ = ‖-(R w' - R w)‖ := by rw [hdiff]
        _ = ‖R w' - R w‖ := norm_neg _
        _ ≤ (1 / 2 : ℝ) * ‖w' - w‖ := hlip w' w
    have hzero : ‖w' - w‖ = 0 := by linarith [norm_nonneg (w' - w)]
    exact sub_eq_zero.mp (norm_eq_zero.mp hzero)

/-- Right inverse identity $F(F^{-1}(y)) = y$. -/
theorem globalPerturbInv_right {R : E → E} (hR_cd : ContDiff ℝ 2 R)
    (hR_lip : ∀ w, ‖fderiv ℝ R w‖ ≤ (1 / 2 : ℝ)) (y : E) :
    globalPerturbInv R y + R (globalPerturbInv R y) = y :=
  Function.invFun_eq (existsUnique_globalPerturb hR_cd hR_lip y).exists

/-- Left inverse identity $F^{-1}(F(w)) = w$. -/
theorem globalPerturbInv_left {R : E → E} (hR_cd : ContDiff ℝ 2 R)
    (hR_lip : ∀ w, ‖fderiv ℝ R w‖ ≤ (1 / 2 : ℝ)) (w : E) :
    globalPerturbInv R (w + R w) = w := by
  have hu := existsUnique_globalPerturb hR_cd hR_lip (w + R w)
  have h1 := globalPerturbInv_right hR_cd hR_lip (w + R w)
  exact hu.unique h1 rfl

omit [CompleteSpace E] in
/-- Global $(3/2)$-Lipschitz bound on $w \mapsto w + R(w)$. -/
theorem norm_globalPerturb_sub_le {R : E → E} (hR_cd : ContDiff ℝ 2 R)
    (hR_lip : ∀ w, ‖fderiv ℝ R w‖ ≤ (1 / 2 : ℝ)) (w₁ w₂ : E) :
    ‖(w₁ + R w₁) - (w₂ + R w₂)‖ ≤ (3 / 2 : ℝ) * ‖w₁ - w₂‖ := by
  have heq : (w₁ + R w₁) - (w₂ + R w₂) = (w₁ - w₂) + (R w₁ - R w₂) := by abel
  rw [heq]
  have hlip := norm_sub_le_half_of_fderiv_le hR_cd hR_lip w₁ w₂
  linarith [norm_add_le (w₁ - w₂) (R w₁ - R w₂)]

/-- Global $2$-Lipschitz bound on `globalPerturbInv R`. -/
theorem norm_globalPerturbInv_sub_le {R : E → E} (hR_cd : ContDiff ℝ 2 R)
    (hR_lip : ∀ w, ‖fderiv ℝ R w‖ ≤ (1 / 2 : ℝ)) (y₁ y₂ : E) :
    ‖globalPerturbInv R y₁ - globalPerturbInv R y₂‖ ≤ 2 * ‖y₁ - y₂‖ := by
  set w₁ := globalPerturbInv R y₁
  set w₂ := globalPerturbInv R y₂
  have h1 : w₁ + R w₁ = y₁ := globalPerturbInv_right hR_cd hR_lip y₁
  have h2 : w₂ + R w₂ = y₂ := globalPerturbInv_right hR_cd hR_lip y₂
  have hdiff : w₁ - w₂ = (y₁ - y₂) - (R w₁ - R w₂) := by
    rw [← h1, ← h2]; abel
  have hlip := norm_sub_le_half_of_fderiv_le hR_cd hR_lip w₁ w₂
  have htri : ‖w₁ - w₂‖ ≤ ‖y₁ - y₂‖ + ‖R w₁ - R w₂‖ := by
    rw [hdiff]; exact norm_sub_le _ _
  linarith

omit [CompleteSpace E] in
private lemma fderiv_globalPerturb_eq {R : E → E} (hR_cd : ContDiff ℝ 2 R) (w : E) :
    fderiv ℝ (fun z : E ↦ z + R z) w = ContinuousLinearMap.id ℝ E + fderiv ℝ R w :=
  ((hasFDerivAt_id w).fun_add (hR_cd.differentiable (by norm_num) w).hasFDerivAt).fderiv

/-- The derivative of $w \mapsto w + R(w)$ is an invertible continuous linear map everywhere. -/
theorem isUnit_fderiv_globalPerturb {R : E → E} (hR_cd : ContDiff ℝ 2 R)
    (hR_lip : ∀ w, ‖fderiv ℝ R w‖ ≤ (1 / 2 : ℝ)) (w : E) :
    IsUnit (fderiv ℝ (fun z : E ↦ z + R z) w) := by
  rw [fderiv_globalPerturb_eq hR_cd w]
  have hlt : ‖-fderiv ℝ R w‖ < 1 := by
    rw [norm_neg]; exact lt_of_le_of_lt (hR_lip w) (by norm_num)
  refine ⟨Units.oneSub (-fderiv ℝ R w) hlt, ?_⟩
  change (1 : E →L[ℝ] E) - (-fderiv ℝ R w) = ContinuousLinearMap.id ℝ E + fderiv ℝ R w
  rw [sub_neg_eq_add]; rfl

/-- The inverse of $DF(w)$ has operator norm at most $2$. -/
theorem norm_ringInverse_fderiv_globalPerturb_le {R : E → E} (hR_cd : ContDiff ℝ 2 R)
    (hR_lip : ∀ w, ‖fderiv ℝ R w‖ ≤ (1 / 2 : ℝ)) (w : E) :
    ‖Ring.inverse (fderiv ℝ (fun z : E ↦ z + R z) w)‖ ≤ 2 := by
  set L := fderiv ℝ (fun z : E ↦ z + R z) w
  set A := Ring.inverse L
  have hu : IsUnit L := isUnit_fderiv_globalPerturb hR_cd hR_lip w
  have hmul : A * L = 1 := Ring.inverse_mul_cancel L hu
  have hL : L = (1 : E →L[ℝ] E) + fderiv ℝ R w := fderiv_globalPerturb_eq hR_cd w
  have hA_eq : A = (1 : E →L[ℝ] E) - A * fderiv ℝ R w := by
    have h1 : A + A * fderiv ℝ R w = 1 := by
      calc A + A * fderiv ℝ R w = A * (1 + fderiv ℝ R w) := by rw [mul_add, mul_one]
        _ = A * L := by rw [← hL]
        _ = 1 := hmul
    exact eq_sub_of_add_eq h1
  have hnorm1 : ‖(1 : E →L[ℝ] E)‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ by simp
  have hbound : ‖A‖ ≤ 1 + ‖A‖ * (1 / 2 : ℝ) := by
    calc ‖A‖ = ‖(1 : E →L[ℝ] E) - A * fderiv ℝ R w‖ := by conv_lhs => rw [hA_eq]
      _ ≤ ‖(1 : E →L[ℝ] E)‖ + ‖A * fderiv ℝ R w‖ := norm_sub_le _ _
      _ ≤ 1 + ‖A‖ * ‖fderiv ℝ R w‖ := add_le_add hnorm1 (norm_mul_le _ _)
      _ ≤ 1 + ‖A‖ * (1 / 2 : ℝ) :=
          add_le_add le_rfl (mul_le_mul_of_nonneg_left (hR_lip w) (norm_nonneg _))
  linarith

/-- Exact Fréchet derivative of `globalPerturbInv R`. -/
theorem hasFDerivAt_globalPerturbInv {R : E → E} (hR_cd : ContDiff ℝ 2 R)
    (hR_lip : ∀ w, ‖fderiv ℝ R w‖ ≤ (1 / 2 : ℝ)) (y : E) :
    HasFDerivAt (globalPerturbInv R)
      (Ring.inverse (fderiv ℝ (fun z : E ↦ z + R z) (globalPerturbInv R y))) y := by
  let F : E → E := fun z ↦ z + R z
  let G : E → E := globalPerturbInv R
  let w : E := G y
  let L : E →L[ℝ] E := fderiv ℝ F w
  let A : E →L[ℝ] E := Ring.inverse L
  have hu : IsUnit L := isUnit_fderiv_globalPerturb hR_cd hR_lip w
  have hAL : A * L = 1 := Ring.inverse_mul_cancel L hu
  have hAL_apply : ∀ v : E, A (L v) = v := fun v ↦ by
    change (A * L) v = v
    rw [hAL]; rfl
  have hF_fd : HasFDerivAt F L w :=
    (((hasFDerivAt_id w).fun_add
      (hR_cd.differentiable (by norm_num) w).hasFDerivAt).differentiableAt).hasFDerivAt
  have hF_o : (fun δ : E ↦ F (w + δ) - F w - L δ) =o[𝓝 (0 : E)] id :=
    hasFDerivAt_iff_isLittleO_nhds_zero.mp hF_fd
  let k : E → E := fun h ↦ G (y + h) - w
  have hk_bound : ∀ h : E, ‖k h‖ ≤ 2 * ‖h‖ := fun h ↦ by
    simpa [k, w, G] using norm_globalPerturbInv_sub_le hR_cd hR_lip (y + h) y
  have hk_tendsto : Tendsto k (𝓝 (0 : E)) (𝓝 (0 : E)) := by
    rw [Metric.tendsto_nhds_nhds]
    intro ε hε
    refine ⟨ε / 2, half_pos hε, fun h hh ↦ ?_⟩
    rw [dist_zero_right] at hh ⊢
    exact (hk_bound h).trans_lt (by linarith)
  have hk_O : k =O[𝓝 (0 : E)] (id : E → E) :=
    Asymptotics.IsBigO.of_bound 2 (Eventually.of_forall fun h ↦ hk_bound h)
  have hcomp_o : (fun h : E ↦ F (w + k h) - F w - L (k h)) =o[𝓝 (0 : E)] (id : E → E) :=
    (hF_o.comp_tendsto hk_tendsto).trans_isBigO hk_O
  have hA_o : (fun h : E ↦ (-A) (F (w + k h) - F w - L (k h))) =o[𝓝 (0 : E)] (id : E → E) :=
    ((-A).isBigO_comp (fun h ↦ F (w + k h) - F w - L (k h)) (𝓝 (0 : E))).trans_isLittleO hcomp_o
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  refine hA_o.congr' (Eventually.of_forall fun h ↦ ?_) EventuallyEq.rfl
  have hFG : F (w + k h) = y + h := by
    have : w + k h = G (y + h) := add_sub_cancel w (G (y + h))
    rw [this]; exact globalPerturbInv_right hR_cd hR_lip (y + h)
  have hFw : F w = y := globalPerturbInv_right hR_cd hR_lip y
  simp only [neg_apply, map_sub, hAL_apply, hFG, hFw, add_sub_cancel_left]
  change -A h - -(G (y + h) - G y) = G (y + h) - G y - A h
  abel

/-- Formula for `fderiv ℝ (globalPerturbInv R)`. -/
theorem fderiv_globalPerturbInv_eq {R : E → E} (hR_cd : ContDiff ℝ 2 R)
    (hR_lip : ∀ w, ‖fderiv ℝ R w‖ ≤ (1 / 2 : ℝ)) (y : E) :
    fderiv ℝ (globalPerturbInv R) y =
      Ring.inverse (fderiv ℝ (fun z : E ↦ z + R z) (globalPerturbInv R y)) :=
  (hasFDerivAt_globalPerturbInv hR_cd hR_lip y).fderiv

/-- Uniform $C^1$ bound on `globalPerturbInv R`. -/
theorem norm_fderiv_globalPerturbInv_le {R : E → E} (hR_cd : ContDiff ℝ 2 R)
    (hR_lip : ∀ w, ‖fderiv ℝ R w‖ ≤ (1 / 2 : ℝ)) (y : E) :
    ‖fderiv ℝ (globalPerturbInv R) y‖ ≤ 2 := by
  rw [fderiv_globalPerturbInv_eq hR_cd hR_lip y]
  exact norm_ringInverse_fderiv_globalPerturb_le hR_cd hR_lip _

omit [CompleteSpace E] in
private lemma fderiv_fderiv_globalPerturb_eq {R : E → E} (hR_cd : ContDiff ℝ 2 R) (w : E) :
    fderiv ℝ (fderiv ℝ (fun z : E ↦ z + R z)) w = fderiv ℝ (fderiv ℝ R) w := by
  have heq : fderiv ℝ (fun z : E ↦ z + R z) =
      fun z ↦ ContinuousLinearMap.id ℝ E + fderiv ℝ R z :=
    funext fun z ↦ fderiv_globalPerturb_eq hR_cd z
  rw [heq]
  have hd : DifferentiableAt ℝ (fderiv ℝ R) w :=
    (hR_cd.fderiv_right (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).differentiable one_ne_zero w
  exact ((hasFDerivAt_const (ContinuousLinearMap.id ℝ E) w).fun_add hd.hasFDerivAt).fderiv.trans
    (zero_add _)

private lemma hasFDerivAt_fderiv_globalPerturbInv {R : E → E} (hR_cd : ContDiff ℝ 2 R)
    (hR_lip : ∀ w, ‖fderiv ℝ R w‖ ≤ (1 / 2 : ℝ)) (y : E) :
    let A := fderiv ℝ (globalPerturbInv R) y
    HasFDerivAt (fderiv ℝ (globalPerturbInv R))
      ((-ContinuousLinearMap.mulLeftRight ℝ (E →L[ℝ] E) A A).comp
        ((fderiv ℝ (fderiv ℝ R) (globalPerturbInv R y)).comp A)) y := by
  intro A
  let F : E → E := fun z ↦ z + R z
  let w : E := globalPerturbInv R y
  obtain ⟨u, hu⟩ := isUnit_fderiv_globalPerturb hR_cd hR_lip w
  have hA_eq : A = ↑u⁻¹ := by
    change fderiv ℝ (globalPerturbInv R) y = ↑u⁻¹
    rw [fderiv_globalPerturbInv_eq hR_cd hR_lip y, ← hu, Ring.inverse_unit]
  have hinv_fd : HasFDerivAt (@Ring.inverse (E →L[ℝ] E) _)
      (-ContinuousLinearMap.mulLeftRight ℝ (E →L[ℝ] E) A A) (fderiv ℝ F w) := by
    rw [← hu, hA_eq]; exact hasFDerivAt_ringInverse u
  have hDF_fd : HasFDerivAt (fderiv ℝ F) (fderiv ℝ (fderiv ℝ R) w) w := by
    have hDF_cd : ContDiff ℝ 1 (fderiv ℝ F) :=
      ((contDiff_id.add hR_cd).fderiv_right (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2))
    rw [← fderiv_fderiv_globalPerturb_eq hR_cd w]
    exact (hDF_cd.differentiable one_ne_zero w).hasFDerivAt
  have hG_fd : HasFDerivAt (globalPerturbInv R) A y := by
    change HasFDerivAt (globalPerturbInv R) (fderiv ℝ (globalPerturbInv R) y) y
    rw [fderiv_globalPerturbInv_eq hR_cd hR_lip y]
    exact hasFDerivAt_globalPerturbInv hR_cd hR_lip y
  have hcomp := hinv_fd.comp y (hDF_fd.comp y hG_fd)
  have hfun_eq : (Ring.inverse ∘ fderiv ℝ F ∘ globalPerturbInv R) =
      fderiv ℝ (globalPerturbInv R) :=
    funext fun z ↦ (fderiv_globalPerturbInv_eq hR_cd hR_lip z).symm
  rwa [hfun_eq] at hcomp

/-- Global $C^2$ regularity of `globalPerturbInv R`. -/
theorem contDiff_two_globalPerturbInv {R : E → E} (hR_cd : ContDiff ℝ 2 R)
    (hR_lip : ∀ w, ‖fderiv ℝ R w‖ ≤ (1 / 2 : ℝ)) :
    ContDiff ℝ 2 (globalPerturbInv R) := by
  rw [show (2 : WithTop ℕ∞) = (1 : ℕ) + 1 by norm_num, contDiff_succ_iff_fderiv]
  refine ⟨fun y ↦ (hasFDerivAt_globalPerturbInv hR_cd hR_lip y).differentiableAt, by simp, ?_⟩
  change ContDiff ℝ 1 (fderiv ℝ (globalPerturbInv R))
  rw [contDiff_one_iff_fderiv]
  refine ⟨fun y ↦ (hasFDerivAt_fderiv_globalPerturbInv hR_cd hR_lip y).differentiableAt, ?_⟩
  have hfeq : fderiv ℝ (fderiv ℝ (globalPerturbInv R)) = fun y ↦
      (-ContinuousLinearMap.mulLeftRight ℝ (E →L[ℝ] E)
          (fderiv ℝ (globalPerturbInv R) y) (fderiv ℝ (globalPerturbInv R) y)).comp
        ((fderiv ℝ (fderiv ℝ R) (globalPerturbInv R y)).comp
          (fderiv ℝ (globalPerturbInv R) y)) :=
    funext fun y ↦ (hasFDerivAt_fderiv_globalPerturbInv hR_cd hR_lip y).fderiv
  rw [hfeq]
  have hG_cont : Continuous (globalPerturbInv R) :=
    continuous_iff_continuousAt.mpr fun y ↦
      (hasFDerivAt_globalPerturbInv hR_cd hR_lip y).continuousAt
  have hDG_cont : Continuous (fderiv ℝ (globalPerturbInv R)) :=
    continuous_iff_continuousAt.mpr fun y ↦
      (hasFDerivAt_fderiv_globalPerturbInv hR_cd hR_lip y).continuousAt
  have hD2R_cont : Continuous (fderiv ℝ (fderiv ℝ R)) :=
    (hR_cd.fderiv_right (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).continuous_fderiv one_ne_zero
  have hM_cont : Continuous (fun y : E ↦
      -ContinuousLinearMap.mulLeftRight ℝ (E →L[ℝ] E)
        (fderiv ℝ (globalPerturbInv R) y) (fderiv ℝ (globalPerturbInv R) y)) :=
    ((ContinuousLinearMap.mulLeftRight_isBoundedBilinear ℝ (E →L[ℝ] E)).continuous.comp
      (hDG_cont.prodMk hDG_cont)).neg
  have hinner_cont : Continuous (fun y : E ↦
      (fderiv ℝ (fderiv ℝ R) (globalPerturbInv R y)).comp (fderiv ℝ (globalPerturbInv R) y)) :=
    (ContinuousLinearMap.compL ℝ E E (E →L[ℝ] E)).isBoundedBilinearMap.continuous.comp
      ((hD2R_cont.comp hG_cont).prodMk hDG_cont)
  exact (ContinuousLinearMap.compL ℝ E (E →L[ℝ] E) (E →L[ℝ] E)).isBoundedBilinearMap.continuous.comp
    (hM_cont.prodMk hinner_cont)

/-- Uniform $C^2$ bound on `globalPerturbInv R`. -/
theorem norm_fderiv_fderiv_globalPerturbInv_le {R : E → E} (hR_cd : ContDiff ℝ 2 R)
    (hR_lip : ∀ w, ‖fderiv ℝ R w‖ ≤ (1 / 2 : ℝ))
    {K₂ : ℝ} (hK₂ : 0 ≤ K₂) (hR_c2 : ∀ w, ‖fderiv ℝ (fderiv ℝ R) w‖ ≤ K₂) (y : E) :
    ‖fderiv ℝ (fderiv ℝ (globalPerturbInv R)) y‖ ≤ 8 * K₂ := by
  set A := fderiv ℝ (globalPerturbInv R) y
  set H := fderiv ℝ (fderiv ℝ R) (globalPerturbInv R y)
  have hA : ‖A‖ ≤ 2 := norm_fderiv_globalPerturbInv_le hR_cd hR_lip y
  have hH : ‖H‖ ≤ K₂ := hR_c2 _
  rw [(hasFDerivAt_fderiv_globalPerturbInv hR_cd hR_lip y).fderiv]
  calc ‖(-ContinuousLinearMap.mulLeftRight ℝ (E →L[ℝ] E) A A).comp (H.comp A)‖
      ≤ ‖-ContinuousLinearMap.mulLeftRight ℝ (E →L[ℝ] E) A A‖ * ‖H.comp A‖ :=
        ContinuousLinearMap.opNorm_comp_le _ _
    _ = ‖ContinuousLinearMap.mulLeftRight ℝ (E →L[ℝ] E) A A‖ * ‖H.comp A‖ := by rw [norm_neg]
    _ ≤ (‖A‖ * ‖A‖) * (‖H‖ * ‖A‖) :=
        mul_le_mul (ContinuousLinearMap.opNorm_mulLeftRight_apply_apply_le ℝ (E →L[ℝ] E) A A)
          (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _) (mul_nonneg (norm_nonneg _)
          (norm_nonneg _))
    _ ≤ (2 * 2) * (K₂ * 2) :=
        mul_le_mul (mul_le_mul hA hA (norm_nonneg _) (by norm_num))
          (mul_le_mul hH hA (norm_nonneg _) hK₂) (mul_nonneg (norm_nonneg _) (norm_nonneg _))
          (by norm_num)
    _ = 8 * K₂ := by ring

private lemma norm_fderiv_globalPerturbInv_sub_le {R : E → E} (hR_cd : ContDiff ℝ 2 R)
    (hR_lip : ∀ w, ‖fderiv ℝ R w‖ ≤ (1 / 2 : ℝ))
    {K₂ : ℝ} (hK₂ : 0 ≤ K₂) (hR_c2 : ∀ w, ‖fderiv ℝ (fderiv ℝ R) w‖ ≤ K₂) (y₁ y₂ : E) :
    ‖fderiv ℝ (globalPerturbInv R) y₁ - fderiv ℝ (globalPerturbInv R) y₂‖ ≤
      8 * K₂ * ‖y₁ - y₂‖ := by
  let F : E → E := fun z ↦ z + R z
  set w₁ := globalPerturbInv R y₁
  set w₂ := globalPerturbInv R y₂
  set L₁ := fderiv ℝ F w₁
  set L₂ := fderiv ℝ F w₂
  set A₁ := fderiv ℝ (globalPerturbInv R) y₁
  set A₂ := fderiv ℝ (globalPerturbInv R) y₂
  have hu₁ : IsUnit L₁ := isUnit_fderiv_globalPerturb hR_cd hR_lip w₁
  have hu₂ : IsUnit L₂ := isUnit_fderiv_globalPerturb hR_cd hR_lip w₂
  have hA₁_eq : A₁ = Ring.inverse L₁ := fderiv_globalPerturbInv_eq hR_cd hR_lip y₁
  have hA₂_eq : A₂ = Ring.inverse L₂ := fderiv_globalPerturbInv_eq hR_cd hR_lip y₂
  have hdiff_id : A₁ - A₂ = A₁ * (L₂ - L₁) * A₂ := by
    rw [mul_sub, sub_mul, mul_assoc, hA₂_eq, Ring.mul_inverse_cancel L₂ hu₂, mul_one,
      ← hA₂_eq, hA₁_eq, Ring.inverse_mul_cancel L₁ hu₁, one_mul, ← hA₁_eq]
  have hL_diff : L₂ - L₁ = fderiv ℝ R w₂ - fderiv ℝ R w₁ := by
    simp only [L₁, L₂, F, fderiv_globalPerturb_eq hR_cd]; abel
  have hDR_lip : ‖fderiv ℝ R w₂ - fderiv ℝ R w₁‖ ≤ K₂ * ‖w₂ - w₁‖ := by
    have hd : ∀ z ∈ (univ : Set E), DifferentiableAt ℝ (fderiv ℝ R) z :=
      fun z _ ↦ (hR_cd.fderiv_right (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).differentiable
        one_ne_zero z
    exact convex_univ.norm_image_sub_le_of_norm_fderiv_le hd (fun z _ ↦ hR_c2 z)
      (mem_univ w₁) (mem_univ w₂)
  have hw_diff : ‖w₂ - w₁‖ ≤ 2 * ‖y₁ - y₂‖ := by
    rw [norm_sub_rev]; exact norm_globalPerturbInv_sub_le hR_cd hR_lip y₁ y₂
  have hA₁ : ‖A₁‖ ≤ 2 := norm_fderiv_globalPerturbInv_le hR_cd hR_lip y₁
  have hA₂ : ‖A₂‖ ≤ 2 := norm_fderiv_globalPerturbInv_le hR_cd hR_lip y₂
  calc ‖A₁ - A₂‖ = ‖A₁ * (L₂ - L₁) * A₂‖ := by rw [hdiff_id]
    _ ≤ ‖A₁ * (L₂ - L₁)‖ * ‖A₂‖ := norm_mul_le _ _
    _ ≤ (‖A₁‖ * ‖L₂ - L₁‖) * ‖A₂‖ :=
        mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)
    _ ≤ (2 * (K₂ * (2 * ‖y₁ - y₂‖))) * 2 := by
        have hL_le : ‖L₂ - L₁‖ ≤ K₂ * (2 * ‖y₁ - y₂‖) := by
          rw [hL_diff]; exact hDR_lip.trans (mul_le_mul_of_nonneg_left hw_diff hK₂)
        exact mul_le_mul
          (mul_le_mul hA₁ hL_le (norm_nonneg _) (by norm_num)) hA₂ (norm_nonneg _)
          (mul_nonneg (by norm_num) (mul_nonneg hK₂ (mul_nonneg (by norm_num) (norm_nonneg _))))
    _ = 8 * K₂ * ‖y₁ - y₂‖ := by ring

/-- Uniform $C^{2,\delta}$ Hölder bound on the second derivative of `globalPerturbInv R`. -/
theorem norm_fderiv_fderiv_globalPerturbInv_sub_le {R : E → E} (hR_cd : ContDiff ℝ 2 R)
    (hR_lip : ∀ w, ‖fderiv ℝ R w‖ ≤ (1 / 2 : ℝ))
    {δ K₂ K_δ : ℝ} (hδ₀ : 0 ≤ δ) (hδ₁ : δ ≤ 1) (hK₂ : 0 ≤ K₂) (hK_δ : 0 ≤ K_δ)
    (hR_c2 : ∀ w, ‖fderiv ℝ (fderiv ℝ R) w‖ ≤ K₂)
    (hR_hold : ∀ a b, ‖fderiv ℝ (fderiv ℝ R) a - fderiv ℝ (fderiv ℝ R) b‖ ≤ K_δ * ‖a - b‖ ^ δ)
    (y₁ y₂ : E) :
    ‖fderiv ℝ (fderiv ℝ (globalPerturbInv R)) y₁ -
        fderiv ℝ (fderiv ℝ (globalPerturbInv R)) y₂‖ ≤
      (12 * K₂ * (8 * K₂ + 4) + 16 * K_δ) * ‖y₁ - y₂‖ ^ δ := by
  set A₁ := fderiv ℝ (globalPerturbInv R) y₁
  set A₂ := fderiv ℝ (globalPerturbInv R) y₂
  set H₁ := fderiv ℝ (fderiv ℝ R) (globalPerturbInv R y₁)
  set H₂ := fderiv ℝ (fderiv ℝ R) (globalPerturbInv R y₂)
  set M := ContinuousLinearMap.mulLeftRight ℝ (E →L[ℝ] E)
  have hA₁ : ‖A₁‖ ≤ 2 := norm_fderiv_globalPerturbInv_le hR_cd hR_lip y₁
  have hA₂ : ‖A₂‖ ≤ 2 := norm_fderiv_globalPerturbInv_le hR_cd hR_lip y₂
  have hH₁ : ‖H₁‖ ≤ K₂ := hR_c2 _
  have hH₂ : ‖H₂‖ ≤ K₂ := hR_c2 _
  have hA_diff_hold : ‖A₁ - A₂‖ ≤ (8 * K₂ + 4) * ‖y₁ - y₂‖ ^ δ := by
    rcases le_or_gt ‖y₁ - y₂‖ 1 with hle | hgt
    · rcases eq_or_lt_of_le (norm_nonneg (y₁ - y₂)) with hzero | hpos
      · have heq : y₁ = y₂ := sub_eq_zero.mp (norm_eq_zero.mp hzero.symm)
        subst heq; simp only [A₁, A₂, sub_self, norm_zero]
        exact mul_nonneg (by positivity) (Real.rpow_nonneg le_rfl _)
      · calc ‖A₁ - A₂‖ ≤ 8 * K₂ * ‖y₁ - y₂‖ :=
              norm_fderiv_globalPerturbInv_sub_le hR_cd hR_lip hK₂ hR_c2 y₁ y₂
          _ = 8 * K₂ * ‖y₁ - y₂‖ ^ (1 : ℝ) := by rw [Real.rpow_one]
          _ ≤ (8 * K₂ + 4) * ‖y₁ - y₂‖ ^ δ :=
              mul_le_mul (by linarith) (Real.rpow_le_rpow_of_exponent_ge hpos hle hδ₁)
                (Real.rpow_nonneg (norm_nonneg _) _) (by positivity)
    · calc ‖A₁ - A₂‖ ≤ ‖A₁‖ + ‖A₂‖ := norm_sub_le _ _
        _ ≤ 2 + 2 := add_le_add hA₁ hA₂
        _ = 4 * 1 := by ring
        _ ≤ (8 * K₂ + 4) * ‖y₁ - y₂‖ ^ δ :=
            mul_le_mul (by linarith) (Real.one_le_rpow hgt.le hδ₀) zero_le_one (by positivity)
  have hH_diff : ‖H₁ - H₂‖ ≤ 2 * K_δ * ‖y₁ - y₂‖ ^ δ := by
    have h2 : (2 : ℝ) ^ δ ≤ 2 := by
      calc (2 : ℝ) ^ δ ≤ (2 : ℝ) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) hδ₁
        _ = 2 := Real.rpow_one 2
    calc ‖H₁ - H₂‖ ≤ K_δ * ‖globalPerturbInv R y₁ - globalPerturbInv R y₂‖ ^ δ := hR_hold _ _
      _ ≤ K_δ * (2 * ‖y₁ - y₂‖) ^ δ :=
          mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow (norm_nonneg _)
              (norm_globalPerturbInv_sub_le hR_cd hR_lip y₁ y₂) hδ₀) hK_δ
      _ = K_δ * ((2 : ℝ) ^ δ * ‖y₁ - y₂‖ ^ δ) := by
          rw [Real.mul_rpow (by norm_num) (norm_nonneg _)]
      _ ≤ K_δ * (2 * ‖y₁ - y₂‖ ^ δ) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right h2 (Real.rpow_nonneg (norm_nonneg _) _)) hK_δ
      _ = 2 * K_δ * ‖y₁ - y₂‖ ^ δ := by ring
  rw [(hasFDerivAt_fderiv_globalPerturbInv hR_cd hR_lip y₁).fderiv,
    (hasFDerivAt_fderiv_globalPerturbInv hR_cd hR_lip y₂).fderiv]
  have hneg : (-M A₁ A₁).comp (H₁.comp A₁) - (-M A₂ A₂).comp (H₂.comp A₂) =
      -((M A₁ A₁).comp (H₁.comp A₁) - (M A₂ A₂).comp (H₂.comp A₂)) := by
    simp only [ContinuousLinearMap.neg_comp]; abel
  rw [hneg, norm_neg]
  have htele : (M A₁ A₁).comp (H₁.comp A₁) - (M A₂ A₂).comp (H₂.comp A₂) =
      (M (A₁ - A₂) A₁).comp (H₁.comp A₁) + (M A₂ (A₁ - A₂)).comp (H₁.comp A₁) +
      (M A₂ A₂).comp ((H₁ - H₂).comp A₁) + (M A₂ A₂).comp (H₂.comp (A₁ - A₂)) := by
    simp only [map_sub, sub_apply, ContinuousLinearMap.sub_comp,
      ContinuousLinearMap.comp_sub]
    abel
  rw [htele]
  have ht1 : ‖(M (A₁ - A₂) A₁).comp (H₁.comp A₁)‖ ≤ 4 * K₂ * ‖A₁ - A₂‖ := by
    calc ‖(M (A₁ - A₂) A₁).comp (H₁.comp A₁)‖
        ≤ ‖M (A₁ - A₂) A₁‖ * ‖H₁.comp A₁‖ := ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ (‖A₁ - A₂‖ * ‖A₁‖) * (‖H₁‖ * ‖A₁‖) :=
          mul_le_mul (ContinuousLinearMap.opNorm_mulLeftRight_apply_apply_le _ _ _ _)
            (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _) (by positivity)
      _ ≤ (‖A₁ - A₂‖ * 2) * (K₂ * 2) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hA₁ (norm_nonneg _))
            (mul_le_mul hH₁ hA₁ (norm_nonneg _) hK₂) (by positivity) (by positivity)
      _ = 4 * K₂ * ‖A₁ - A₂‖ := by ring
  have ht2 : ‖(M A₂ (A₁ - A₂)).comp (H₁.comp A₁)‖ ≤ 4 * K₂ * ‖A₁ - A₂‖ := by
    calc ‖(M A₂ (A₁ - A₂)).comp (H₁.comp A₁)‖
        ≤ ‖M A₂ (A₁ - A₂)‖ * ‖H₁.comp A₁‖ := ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ (‖A₂‖ * ‖A₁ - A₂‖) * (‖H₁‖ * ‖A₁‖) :=
          mul_le_mul (ContinuousLinearMap.opNorm_mulLeftRight_apply_apply_le _ _ _ _)
            (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _) (by positivity)
      _ ≤ (2 * ‖A₁ - A₂‖) * (K₂ * 2) :=
          mul_le_mul (mul_le_mul_of_nonneg_right hA₂ (norm_nonneg _))
            (mul_le_mul hH₁ hA₁ (norm_nonneg _) hK₂) (by positivity) (by positivity)
      _ = 4 * K₂ * ‖A₁ - A₂‖ := by ring
  have ht3 : ‖(M A₂ A₂).comp ((H₁ - H₂).comp A₁)‖ ≤ 8 * ‖H₁ - H₂‖ := by
    calc ‖(M A₂ A₂).comp ((H₁ - H₂).comp A₁)‖
        ≤ ‖M A₂ A₂‖ * ‖(H₁ - H₂).comp A₁‖ := ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ (‖A₂‖ * ‖A₂‖) * (‖H₁ - H₂‖ * ‖A₁‖) :=
          mul_le_mul (ContinuousLinearMap.opNorm_mulLeftRight_apply_apply_le _ _ _ _)
            (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _) (by positivity)
      _ ≤ (2 * 2) * (‖H₁ - H₂‖ * 2) :=
          mul_le_mul (mul_le_mul hA₂ hA₂ (norm_nonneg _) (by norm_num))
            (mul_le_mul_of_nonneg_left hA₁ (norm_nonneg _)) (by positivity) (by norm_num)
      _ = 8 * ‖H₁ - H₂‖ := by ring
  have ht4 : ‖(M A₂ A₂).comp (H₂.comp (A₁ - A₂))‖ ≤ 4 * K₂ * ‖A₁ - A₂‖ := by
    calc ‖(M A₂ A₂).comp (H₂.comp (A₁ - A₂))‖
        ≤ ‖M A₂ A₂‖ * ‖H₂.comp (A₁ - A₂)‖ := ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ (‖A₂‖ * ‖A₂‖) * (‖H₂‖ * ‖A₁ - A₂‖) :=
          mul_le_mul (ContinuousLinearMap.opNorm_mulLeftRight_apply_apply_le _ _ _ _)
            (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _) (by positivity)
      _ ≤ (2 * 2) * (K₂ * ‖A₁ - A₂‖) :=
          mul_le_mul (mul_le_mul hA₂ hA₂ (norm_nonneg _) (by norm_num))
            (mul_le_mul_of_nonneg_right hH₂ (norm_nonneg _)) (by positivity) (by norm_num)
      _ = 4 * K₂ * ‖A₁ - A₂‖ := by ring
  have htri : ‖(M (A₁ - A₂) A₁).comp (H₁.comp A₁) + (M A₂ (A₁ - A₂)).comp (H₁.comp A₁) +
      (M A₂ A₂).comp ((H₁ - H₂).comp A₁) + (M A₂ A₂).comp (H₂.comp (A₁ - A₂))‖ ≤
      12 * K₂ * ‖A₁ - A₂‖ + 8 * ‖H₁ - H₂‖ := by
    refine ((norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans
      (add_le_add (norm_add_le _ _) le_rfl)) le_rfl)).trans ?_
    linarith
  calc ‖(M (A₁ - A₂) A₁).comp (H₁.comp A₁) + (M A₂ (A₁ - A₂)).comp (H₁.comp A₁) +
        (M A₂ A₂).comp ((H₁ - H₂).comp A₁) + (M A₂ A₂).comp (H₂.comp (A₁ - A₂))‖
      ≤ 12 * K₂ * ‖A₁ - A₂‖ + 8 * ‖H₁ - H₂‖ := htri
    _ ≤ 12 * K₂ * ((8 * K₂ + 4) * ‖y₁ - y₂‖ ^ δ) + 8 * (2 * K_δ * ‖y₁ - y₂‖ ^ δ) :=
        add_le_add (mul_le_mul_of_nonneg_left hA_diff_hold (by positivity))
          (mul_le_mul_of_nonneg_left hH_diff (by norm_num))
    _ = (12 * K₂ * (8 * K₂ + 4) + 16 * K_δ) * ‖y₁ - y₂‖ ^ δ := by ring

end GlobalPerturbInverse

end TauCeti.PDE
