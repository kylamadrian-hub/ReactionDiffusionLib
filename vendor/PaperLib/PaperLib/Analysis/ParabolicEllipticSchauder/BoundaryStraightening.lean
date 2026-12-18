module

public import PaperLib.Analysis.ParabolicEllipticSchauder.DetiltIsometry
public import PaperLib.Analysis.ParabolicEllipticSchauder.GlobalDiffeoInverse
public import PaperLib.Analysis.ParabolicEllipticSchauder.NormalExtension

/-!
# Normal-Preserving $C^{2,\delta}$ Boundary Straightening Diffeomorphisms

Constructs, for every boundary point $z_0 \in \partial\Omega$ of a smooth $C^{2,\delta}$ Neumann
domain `IsSmoothNeumannDomain δ D`, a global $C^{2,\delta}$ diffeomorphism
$\widehat\Psi : \mathbb{R}^n \to \mathbb{R}^n$ with global inverse $\widehat\Psi^{-1}$ such that:

1. $\widehat\Psi(0) = z_0$ and $D\widehat\Psi(0) \in \mathrm{O}(n)$ is an exact orthogonal isometry;
2. $\widehat\Psi$ and $\widehat\Psi^{-1}$ satisfy uniform bi-Lipschitz, $C^2$, and $C^{2,\delta}$
   bounds depending only on the domain parameters $(n, \delta, r_0, M)$;
3. on a uniform ball $B(0, \rho_1)$, $\widehat\Psi$ flattens $\Omega$ to $\{w_n > 0\}$ and
   $\partial\Omega$ to $\{w_n = 0\}$;
4. along $\{w_n = 0\} \cap B(0, \rho_1)$, the vertical derivative $D\widehat\Psi(w', 0)(e_n)$ is a
   strictly negative scalar multiple of `D.outwardNormal (widehatPsi (w', 0))`, giving an exact
   equivalence between the homogeneous Neumann condition $\langle \nabla u, \nu \rangle = 0$ and
   $\partial_{w_n}(u \circ \widehat\Psi)(w', 0) = 0$.

## Main declarations

* `TauCeti.PDE.straightenMap`, `TauCeti.PDE.straightenInv`: global normal-preserving boundary
  straightening diffeomorphism and its inverse.
* `TauCeti.PDE.StraightenedBoundaryChart`, `TauCeti.PDE.exists_uniform_straightened_charts`:
  uniform package of straightened charts over all $z_0 \in \partial\Omega$.
-/

public section

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ContDiff ENNReal Gradient InnerProductSpace NNReal

namespace TauCeti.PDE

section StraightenDiffeo

variable {n : ℕ}

/-- Uniform cutoff radius $\rho(n, r_0, M) > 0$ ensuring $\|D\widetilde R\| \le 1/2$ and
$\|g\|_{C^0} \le \frac{1}{8(M+1)}$. -/
def straightenCutoffRadius (n : ℕ) (r₀ M : ℝ) : ℝ :=
  min (min 1 (r₀ / 4))
    (1 / (8 * (normalExtKernelL1 (n - 1) + 1) * (radialBumpConst (n - 1) + 1) * (M + 1) ^ 2))

theorem straightenCutoffRadius_pos (n : ℕ) {r₀ M : ℝ} (hr₀ : 0 < r₀) (hM : 0 < M) :
    0 < straightenCutoffRadius n r₀ M := by
  have hL := normalExtKernelL1_nonneg (n - 1)
  have hB := one_le_radialBumpConst (n - 1)
  exact lt_min (lt_min one_pos (by linarith)) (by positivity)

theorem straightenCutoffRadius_le_one (n : ℕ) (r₀ M : ℝ) :
    straightenCutoffRadius n r₀ M ≤ 1 :=
  (min_le_left _ _).trans (min_le_left _ _)

/-- Uniform ball radius $\rho_1(n, r_0, M) > 0$ on which $\widehat\Psi$ flattens $\Omega$ and
$\partial\Omega$ cleanly and satisfies exact Neumann equivalence. -/
def straightenBallRadius (n : ℕ) (r₀ M : ℝ) : ℝ :=
  min (straightenCutoffRadius n r₀ M / 4) (min (r₀ / 4) (1 / (8 * (M + 2) ^ 3)))

theorem straightenBallRadius_pos (n : ℕ) {r₀ M : ℝ} (hr₀ : 0 < r₀) (hM : 0 < M) :
    0 < straightenBallRadius n r₀ M :=
  lt_min (div_pos (straightenCutoffRadius_pos n hr₀ hM) (by norm_num))
    (lt_min (by linarith) (by positivity))

/-- Global perturbation $\widetilde R : \mathbb{R}^n \to \mathbb{R}^n$ defining the
normal-preserving straightening diffeomorphism
$\widehat\Psi(w) = C.\mathrm{fromCoord}(Q_0(w + \widetilde R(w)))$. -/
def straightenPerturb (hn : 0 < n) (C : BoundaryGraphChart n) (ρ : ℝ)
    (w : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  let v := gradient C.profile 0
  let ψt := localizedProfile ρ C.profile
  let g : EuclideanSpace ℝ (Fin (n - 1)) → EuclideanSpace ℝ (Fin (n - 1)) :=
    fun z' ↦ -gradient ψt z'
  (detiltOrthogonal hn v).symm
    (@euclideanSplitJoin n
      (normalExtensionMap g (detiltScaleInv hn v w))
      (ψt (detiltTanInv v (tangentialCoord w))))

/-- Global normal-preserving boundary straightening diffeomorphism $\widehat\Psi$. -/
def straightenMap (hn : 0 < n) (C : BoundaryGraphChart n) (ρ : ℝ)
    (w : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  C.fromCoord (detiltOrthogonal hn (gradient C.profile 0) (w + straightenPerturb hn C ρ w))

/-- Global inverse $\widehat\Psi^{-1}$ of `straightenMap`. -/
def straightenInv (hn : 0 < n) (C : BoundaryGraphChart n) (ρ : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  globalPerturbInv (straightenPerturb hn C ρ)
    ((detiltOrthogonal hn (gradient C.profile 0)).symm (C.toCoord x))

private lemma straightenPerturb_eq_sum (hn : 0 < n) (C : BoundaryGraphChart n) (ρ : ℝ)
    (w : EuclideanSpace ℝ (Fin n)) :
    let v := gradient C.profile 0
    let ψt := localizedProfile ρ C.profile
    let g := fun z' ↦ -gradient ψt z'
    straightenPerturb hn C ρ w =
      ((detiltOrthogonal hn v).symm.toLinearIsometry.toContinuousLinearMap.comp (injTanCLM hn))
        (normalExtensionMap g (detiltScaleInv hn v w)) +
      ((detiltOrthogonal hn v).symm.toLinearIsometry.toContinuousLinearMap.comp (injVertCLM hn))
        (ψt (((detiltTanInv v).comp (tanProjCLM n)) w)) := by
  intro v ψt g
  dsimp only [straightenPerturb]
  rw [euclideanSplitJoin_eq_injTan_add_injVert hn, map_add]
  simp only [ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap,
    LinearIsometryEquiv.coe_toLinearIsometry, tanProjCLM_apply]
  rfl

private def straightenTanCLM (hn : 0 < n) (v : EuclideanSpace ℝ (Fin (n - 1))) :
    EuclideanSpace ℝ (Fin (n - 1)) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
  (detiltOrthogonal hn v).symm.toLinearIsometry.toContinuousLinearMap.comp (injTanCLM hn)

private def straightenVertCLM (hn : 0 < n) (v : EuclideanSpace ℝ (Fin (n - 1))) :
    ℝ →L[ℝ] EuclideanSpace ℝ (Fin n) :=
  (detiltOrthogonal hn v).symm.toLinearIsometry.toContinuousLinearMap.comp (injVertCLM hn)

private def straightenTanInputCLM (v : EuclideanSpace ℝ (Fin (n - 1))) :
    EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin (n - 1)) :=
  (detiltTanInv v).comp (tanProjCLM n)

private lemma opNorm_straightenTanCLM_le (hn : 0 < n) (v : EuclideanSpace ℝ (Fin (n - 1))) :
    ‖straightenTanCLM hn v‖ ≤ 1 :=
  opNorm_comp_le_one (opNorm_linearIsometryEquiv_le_one _) (opNorm_injTanCLM_le hn)

private lemma opNorm_straightenVertCLM_le (hn : 0 < n) (v : EuclideanSpace ℝ (Fin (n - 1))) :
    ‖straightenVertCLM hn v‖ ≤ 1 :=
  opNorm_comp_le_one (opNorm_linearIsometryEquiv_le_one _) (opNorm_injVertCLM_le hn)

private lemma opNorm_straightenTanInputCLM_le (v : EuclideanSpace ℝ (Fin (n - 1))) :
    ‖straightenTanInputCLM v‖ ≤ 1 :=
  opNorm_comp_le_one (opNorm_detiltTanInv_le v) (opNorm_tanProjCLM_le n)

private lemma contDiff_two_straightenPerturb (hn : 0 < n) {C : BoundaryGraphChart n} (ρ : ℝ)
    (hψ : ContDiff ℝ 2 C.profile) :
    ContDiff ℝ 2 (straightenPerturb hn C ρ) := by
  let v := gradient C.profile 0
  have heq : straightenPerturb hn C ρ = fun w ↦
      straightenTanCLM hn v (normalExtensionMap
        (fun z' ↦ -gradient (localizedProfile ρ C.profile) z') (detiltScaleInv hn v w)) +
      straightenVertCLM hn v (localizedProfile ρ C.profile (straightenTanInputCLM v w)) :=
    funext fun w ↦ straightenPerturb_eq_sum hn C ρ w
  rw [heq]
  have hψt : ContDiff ℝ 2 (localizedProfile ρ C.profile) := contDiff_two_localizedProfile ρ hψ
  have hg : ContDiff ℝ 1 (fun z' ↦ -gradient (localizedProfile ρ C.profile) z') :=
    (contDiff_gradient (k := 1) hψt).neg
  exact ((straightenTanCLM hn v).contDiff.comp ((contDiff_two_normalExtensionMap hg).comp
    (detiltScaleInv hn v).contDiff)).add
      ((straightenVertCLM hn v).contDiff.comp (hψt.comp (straightenTanInputCLM v).contDiff))

private lemma fderiv_straightenPerturb_eq (hn : 0 < n) {C : BoundaryGraphChart n} (ρ : ℝ)
    (hψ : ContDiff ℝ 2 C.profile) (w : EuclideanSpace ℝ (Fin n)) :
    let v := gradient C.profile 0
    let ψt := localizedProfile ρ C.profile
    let g := fun z' ↦ -gradient ψt z'
    fderiv ℝ (straightenPerturb hn C ρ) w =
      fderiv ℝ (fun z ↦ straightenTanCLM hn v (normalExtensionMap g (detiltScaleInv hn v z))) w +
      fderiv ℝ (fun z ↦ straightenVertCLM hn v (ψt (straightenTanInputCLM v z))) w := by
  intro v ψt g
  have hψt : ContDiff ℝ 2 ψt := contDiff_two_localizedProfile ρ hψ
  have hg : ContDiff ℝ 1 g := (contDiff_gradient (k := 1) hψt).neg
  have hsum : straightenPerturb hn C ρ = fun z ↦
      straightenTanCLM hn v (normalExtensionMap g (detiltScaleInv hn v z)) +
      straightenVertCLM hn v (ψt (straightenTanInputCLM v z)) :=
    funext fun z ↦ straightenPerturb_eq_sum hn C ρ z
  have hcd1 : ContDiff ℝ 2
      (fun z ↦ straightenTanCLM hn v (normalExtensionMap g (detiltScaleInv hn v z))) :=
    (straightenTanCLM hn v).contDiff.comp
      ((contDiff_two_normalExtensionMap hg).comp (detiltScaleInv hn v).contDiff)
  have hcd2 : ContDiff ℝ 2 (fun z ↦ straightenVertCLM hn v (ψt (straightenTanInputCLM v z))) :=
    (straightenVertCLM hn v).contDiff.comp (hψt.comp (straightenTanInputCLM v).contDiff)
  rw [hsum, fderiv_fun_add (hcd1.differentiable (by norm_num) w)
    (hcd2.differentiable (by norm_num) w)]

private lemma fderiv_fderiv_straightenPerturb_eq (hn : 0 < n) {C : BoundaryGraphChart n} (ρ : ℝ)
    (hψ : ContDiff ℝ 2 C.profile) (w : EuclideanSpace ℝ (Fin n)) :
    let v := gradient C.profile 0
    let ψt := localizedProfile ρ C.profile
    let g := fun z' ↦ -gradient ψt z'
    fderiv ℝ (fderiv ℝ (straightenPerturb hn C ρ)) w =
      fderiv ℝ (fderiv ℝ
        (fun z ↦ straightenTanCLM hn v (normalExtensionMap g (detiltScaleInv hn v z)))) w +
      fderiv ℝ (fderiv ℝ (fun z ↦ straightenVertCLM hn v (ψt (straightenTanInputCLM v z)))) w := by
  intro v ψt g
  have hψt : ContDiff ℝ 2 ψt := contDiff_two_localizedProfile ρ hψ
  have hg : ContDiff ℝ 1 g := (contDiff_gradient (k := 1) hψt).neg
  have hcd1 : ContDiff ℝ 2
      (fun z ↦ straightenTanCLM hn v (normalExtensionMap g (detiltScaleInv hn v z))) :=
    (straightenTanCLM hn v).contDiff.comp
      ((contDiff_two_normalExtensionMap hg).comp (detiltScaleInv hn v).contDiff)
  have hcd2 : ContDiff ℝ 2 (fun z ↦ straightenVertCLM hn v (ψt (straightenTanInputCLM v z))) :=
    (straightenVertCLM hn v).contDiff.comp (hψt.comp (straightenTanInputCLM v).contDiff)
  have hfeq : fderiv ℝ (straightenPerturb hn C ρ) = fun z ↦
      fderiv ℝ (fun u ↦ straightenTanCLM hn v (normalExtensionMap g (detiltScaleInv hn v u))) z +
      fderiv ℝ (fun u ↦ straightenVertCLM hn v (ψt (straightenTanInputCLM v u))) z :=
    funext fun z ↦ fderiv_straightenPerturb_eq hn ρ hψ z
  rw [hfeq, fderiv_fun_add
    ((hcd1.fderiv_right (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).differentiable one_ne_zero w)
    ((hcd2.fderiv_right (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).differentiable one_ne_zero w)]

private lemma contDiff_one_neg_gradient_localizedProfile {ρ : ℝ}
    {ψ : EuclideanSpace ℝ (Fin (n - 1)) → ℝ} (hψ : ContDiff ℝ 2 ψ) :
    ContDiff ℝ 1 (fun z' ↦ -gradient (localizedProfile ρ ψ) z') :=
  (contDiff_gradient (k := 1) (contDiff_two_localizedProfile ρ hψ)).neg

private lemma norm_fderiv_straightenPerturb_le (hn : 0 < n) {C : BoundaryGraphChart n}
    {r₀ M : ℝ} (hr₀ : 0 < r₀) (hM : 0 < M) (h0 : C.profile 0 = 0)
    (hψ : ContDiff ℝ 2 C.profile) (hM₂ : ∀ x, ‖iteratedFDeriv ℝ 2 C.profile x‖ ≤ M)
    (w : EuclideanSpace ℝ (Fin n)) :
    ‖fderiv ℝ (straightenPerturb hn C (straightenCutoffRadius n r₀ M)) w‖ ≤ (1 / 2 : ℝ) := by
  set ρ := straightenCutoffRadius n r₀ M
  have hρ : 0 < ρ := straightenCutoffRadius_pos n hr₀ hM
  set v := gradient C.profile 0
  have hψt : ContDiff ℝ 2 (localizedProfile ρ C.profile) := contDiff_two_localizedProfile ρ hψ
  have hg : ContDiff ℝ 1 (fun z' ↦ -gradient (localizedProfile ρ C.profile) z') :=
    contDiff_one_neg_gradient_localizedProfile hψ
  rw [fderiv_straightenPerturb_eq hn ρ hψ w]
  have hg₀ : ∀ z', ‖-gradient (localizedProfile ρ C.profile) z'‖ ≤
      (radialBumpConst (n - 1) + 1) * M * ρ := fun z' ↦ by
    rw [norm_neg, norm_gradient_eq_norm_fderiv]
    exact norm_fderiv_localizedProfile_le hρ hM.le h0 hψ hM₂ z'
  have ht1 : ‖fderiv ℝ (fun z ↦ straightenTanCLM hn v (normalExtensionMap
      (fun z' ↦ -gradient (localizedProfile ρ C.profile) z') (detiltScaleInv hn v z))) w‖ ≤
      normalExtKernelL1 (n - 1) * ((radialBumpConst (n - 1) + 1) * M * ρ) :=
    (norm_fderiv_clm_comp_clm_le (opNorm_straightenTanCLM_le hn v) (opNorm_detiltScaleInv_le hn v)
      (contDiff_two_normalExtensionMap hg) w).trans
      (norm_fderiv_normalExtensionMap_le hg hg₀ (detiltScaleInv hn v w))
  have ht2 : ‖fderiv ℝ (fun z ↦ straightenVertCLM hn v
      (localizedProfile ρ C.profile (straightenTanInputCLM v z))) w‖ ≤
      (radialBumpConst (n - 1) + 1) * M * ρ :=
    (norm_fderiv_clm_comp_clm_le (opNorm_straightenVertCLM_le hn v)
      (opNorm_straightenTanInputCLM_le v) hψt w).trans
      (norm_fderiv_localizedProfile_le hρ hM.le h0 hψ hM₂ (straightenTanInputCLM v w))
  have hρ_le : ρ ≤ 1 / (8 * (normalExtKernelL1 (n - 1) + 1) *
      (radialBumpConst (n - 1) + 1) * (M + 1) ^ 2) := min_le_right _ _
  have hL_nn := normalExtKernelL1_nonneg (n - 1)
  have hB_ge := one_le_radialBumpConst (n - 1)
  have hM_le : M ≤ (M + 1) ^ 2 := by nlinarith
  have hprod : (normalExtKernelL1 (n - 1) + 1) * ((radialBumpConst (n - 1) + 1) * M * ρ) ≤
      (1 / 8 : ℝ) := by
    have hmul := mul_le_mul_of_nonneg_left hρ_le
      (show 0 ≤ (normalExtKernelL1 (n - 1) + 1) * (radialBumpConst (n - 1) + 1) * M by positivity)
    have hden_pos : 0 < 8 * (normalExtKernelL1 (n - 1) + 1) *
        (radialBumpConst (n - 1) + 1) * (M + 1) ^ 2 := by positivity
    have hsimp : (normalExtKernelL1 (n - 1) + 1) * (radialBumpConst (n - 1) + 1) * M *
        (1 / (8 * (normalExtKernelL1 (n - 1) + 1) * (radialBumpConst (n - 1) + 1) *
          (M + 1) ^ 2)) ≤ 1 / 8 := by
      rw [mul_one_div, div_le_div_iff₀ hden_pos (by norm_num)]
      nlinarith [mul_nonneg (show 0 ≤ normalExtKernelL1 (n - 1) + 1 by linarith)
        (show 0 ≤ radialBumpConst (n - 1) + 1 by linarith)]
    linarith
  calc ‖fderiv ℝ (fun z ↦ straightenTanCLM hn v (normalExtensionMap
            (fun z' ↦ -gradient (localizedProfile ρ C.profile) z') (detiltScaleInv hn v z))) w +
          fderiv ℝ (fun z ↦ straightenVertCLM hn v
            (localizedProfile ρ C.profile (straightenTanInputCLM v z))) w‖
      ≤ ‖fderiv ℝ (fun z ↦ straightenTanCLM hn v (normalExtensionMap
            (fun z' ↦ -gradient (localizedProfile ρ C.profile) z') (detiltScaleInv hn v z))) w‖ +
        ‖fderiv ℝ (fun z ↦ straightenVertCLM hn v
            (localizedProfile ρ C.profile (straightenTanInputCLM v z))) w‖ :=
          norm_add_le _ _
    _ ≤ (normalExtKernelL1 (n - 1) + 1) * ((radialBumpConst (n - 1) + 1) * M * ρ) := by linarith
    _ ≤ 1 / 8 := hprod
    _ ≤ 1 / 2 := by norm_num

private lemma norm_fderiv_fderiv_straightenPerturb_le (hn : 0 < n) {C : BoundaryGraphChart n}
    {r₀ M : ℝ} (hr₀ : 0 < r₀) (hM : 0 < M) (h0 : C.profile 0 = 0)
    (hψ : ContDiff ℝ 2 C.profile) (hM₂ : ∀ x, ‖iteratedFDeriv ℝ 2 C.profile x‖ ≤ M)
    (w : EuclideanSpace ℝ (Fin n)) :
    ‖fderiv ℝ (fderiv ℝ (straightenPerturb hn C (straightenCutoffRadius n r₀ M))) w‖ ≤
      (2 * normalExtKernelL1 (n - 1) + 1) * ((3 * radialBumpConst (n - 1) + 1) * M) := by
  set ρ := straightenCutoffRadius n r₀ M
  have hρ : 0 < ρ := straightenCutoffRadius_pos n hr₀ hM
  set v := gradient C.profile 0
  set ψt := localizedProfile ρ C.profile
  have hψt : ContDiff ℝ 2 ψt := contDiff_two_localizedProfile ρ hψ
  have hg : ContDiff ℝ 1 (fun z' ↦ -gradient ψt z') :=
    contDiff_one_neg_gradient_localizedProfile hψ
  rw [fderiv_fderiv_straightenPerturb_eq hn ρ hψ w]
  have hB_ge := one_le_radialBumpConst (n - 1)
  have hM₁_nn : 0 ≤ (3 * radialBumpConst (n - 1) + 1) * M := by positivity
  have hg₁ : ∀ z', ‖fderiv ℝ (fun z' ↦ -gradient ψt z') z'‖ ≤
      (3 * radialBumpConst (n - 1) + 1) * M := fun z' ↦
    (norm_fderiv_neg_gradient_le hψt z').trans
      (norm_fderiv_fderiv_localizedProfile_le hρ hM.le h0 hψ hM₂ z')
  have ht1 : ‖fderiv ℝ (fderiv ℝ (fun u ↦ straightenTanCLM hn v (normalExtensionMap
      (fun z' ↦ -gradient ψt z') (detiltScaleInv hn v u)))) w‖ ≤
      2 * normalExtKernelL1 (n - 1) * ((3 * radialBumpConst (n - 1) + 1) * M) :=
    (norm_fderiv_fderiv_clm_comp_clm_le (opNorm_straightenTanCLM_le hn v)
      (opNorm_detiltScaleInv_le hn v) (contDiff_two_normalExtensionMap hg) w).trans
      (norm_fderiv_fderiv_normalExtensionMap_le hg hM₁_nn hg₁ (detiltScaleInv hn v w))
  have ht2 : ‖fderiv ℝ (fderiv ℝ
      (fun u ↦ straightenVertCLM hn v (ψt (straightenTanInputCLM v u)))) w‖ ≤
      (3 * radialBumpConst (n - 1) + 1) * M :=
    (norm_fderiv_fderiv_clm_comp_clm_le (opNorm_straightenVertCLM_le hn v)
      (opNorm_straightenTanInputCLM_le v) hψt w).trans
      (norm_fderiv_fderiv_localizedProfile_le hρ hM.le h0 hψ hM₂ (straightenTanInputCLM v w))
  refine (norm_add_le _ _).trans ?_
  linarith

private lemma norm_fderiv_fderiv_straightenPerturb_sub_le (hn : 0 < n) {C : BoundaryGraphChart n}
    {δ r₀ M : ℝ} (hδ₀ : 0 ≤ δ) (hδ₁ : δ ≤ 1) (hr₀ : 0 < r₀) (hM : 0 < M)
    (h0 : C.profile 0 = 0) (hψ : ContDiff ℝ 2 C.profile)
    (hM₂ : ∀ x, ‖iteratedFDeriv ℝ 2 C.profile x‖ ≤ M)
    (hM_hold : ∀ a b, ‖iteratedFDeriv ℝ 2 C.profile a - iteratedFDeriv ℝ 2 C.profile b‖ ≤
      M * ‖a - b‖ ^ δ)
    (a b : EuclideanSpace ℝ (Fin n)) :
    ‖fderiv ℝ (fderiv ℝ (straightenPerturb hn C (straightenCutoffRadius n r₀ M))) a -
        fderiv ℝ (fderiv ℝ (straightenPerturb hn C (straightenCutoffRadius n r₀ M))) b‖ ≤
      ((2 : ℝ) ^ (1 + δ) * normalExtKernelL1 (n - 1) + 1) *
        ((15 * radialBumpConst (n - 1) + 3) * M * (straightenCutoffRadius n r₀ M)⁻¹) *
        ‖a - b‖ ^ δ := by
  set ρ := straightenCutoffRadius n r₀ M
  have hρ : 0 < ρ := straightenCutoffRadius_pos n hr₀ hM
  have hρ₁ : ρ ≤ 1 := straightenCutoffRadius_le_one n r₀ M
  set v := gradient C.profile 0
  set ψt := localizedProfile ρ C.profile
  set g := fun z' ↦ -gradient ψt z'
  have hψt : ContDiff ℝ 2 ψt := contDiff_two_localizedProfile ρ hψ
  have hg : ContDiff ℝ 1 g := contDiff_one_neg_gradient_localizedProfile hψ
  rw [fderiv_fderiv_straightenPerturb_eq hn ρ hψ a, fderiv_fderiv_straightenPerturb_eq hn ρ hψ b]
  have hB_ge := one_le_radialBumpConst (n - 1)
  set C_ψ := (15 * radialBumpConst (n - 1) + 3) * M * ρ⁻¹
  have hC_ψ_nn : 0 ≤ C_ψ := by positivity
  have hg_hold : ∀ x y, ‖fderiv ℝ g x - fderiv ℝ g y‖ ≤ C_ψ * ‖x - y‖ ^ δ := fun x y ↦
    (norm_fderiv_neg_gradient_sub_le hψt x y).trans
      (norm_fderiv_fderiv_localizedProfile_sub_le hδ₀ hδ₁ hρ hρ₁ hM.le h0 hψ hM₂ hM_hold x y)
  have hL₂_ab : ‖detiltScaleInv hn v a - detiltScaleInv hn v b‖ ≤ ‖a - b‖ := by
    rw [← map_sub]
    exact ((detiltScaleInv hn v).le_opNorm _).trans
      (mul_le_of_le_one_left (norm_nonneg _) (opNorm_detiltScaleInv_le hn v))
  have hL₄_ab : ‖straightenTanInputCLM v a - straightenTanInputCLM v b‖ ≤ ‖a - b‖ := by
    rw [← map_sub]
    exact ((straightenTanInputCLM v).le_opNorm _).trans
      (mul_le_of_le_one_left (norm_nonneg _) (opNorm_straightenTanInputCLM_le v))
  have ht1 : ‖fderiv ℝ (fderiv ℝ
        (fun u ↦ straightenTanCLM hn v (normalExtensionMap g (detiltScaleInv hn v u)))) a -
      fderiv ℝ (fderiv ℝ
        (fun u ↦ straightenTanCLM hn v (normalExtensionMap g (detiltScaleInv hn v u)))) b‖ ≤
      (2 : ℝ) ^ (1 + δ) * normalExtKernelL1 (n - 1) * C_ψ * ‖a - b‖ ^ δ := by
    refine (norm_fderiv_fderiv_clm_comp_clm_sub_le (opNorm_straightenTanCLM_le hn v)
      (opNorm_detiltScaleInv_le hn v) (contDiff_two_normalExtensionMap hg) a b).trans ?_
    refine (norm_fderiv_fderiv_normalExtensionMap_sub_le hg hδ₀ hC_ψ_nn hg_hold
      (detiltScaleInv hn v a) (detiltScaleInv hn v b)).trans ?_
    have hL_nn := normalExtKernelL1_nonneg (n - 1)
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (norm_nonneg _) hL₂_ab hδ₀) (by positivity)
  have ht2 : ‖fderiv ℝ (fderiv ℝ
        (fun u ↦ straightenVertCLM hn v (ψt (straightenTanInputCLM v u)))) a -
      fderiv ℝ (fderiv ℝ
        (fun u ↦ straightenVertCLM hn v (ψt (straightenTanInputCLM v u)))) b‖ ≤
      C_ψ * ‖a - b‖ ^ δ := by
    refine (norm_fderiv_fderiv_clm_comp_clm_sub_le (opNorm_straightenVertCLM_le hn v)
      (opNorm_straightenTanInputCLM_le v) hψt a b).trans ?_
    refine (norm_fderiv_fderiv_localizedProfile_sub_le hδ₀ hδ₁ hρ hρ₁ hM.le h0 hψ hM₂ hM_hold
      (straightenTanInputCLM v a) (straightenTanInputCLM v b)).trans ?_
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (norm_nonneg _) hL₄_ab hδ₀) hC_ψ_nn
  have hre : (fderiv ℝ (fderiv ℝ
          (fun u ↦ straightenTanCLM hn v (normalExtensionMap g (detiltScaleInv hn v u)))) a +
        fderiv ℝ (fderiv ℝ
          (fun u ↦ straightenVertCLM hn v (ψt (straightenTanInputCLM v u)))) a) -
      (fderiv ℝ (fderiv ℝ
          (fun u ↦ straightenTanCLM hn v (normalExtensionMap g (detiltScaleInv hn v u)))) b +
        fderiv ℝ (fderiv ℝ
          (fun u ↦ straightenVertCLM hn v (ψt (straightenTanInputCLM v u)))) b) =
      (fderiv ℝ (fderiv ℝ
          (fun u ↦ straightenTanCLM hn v (normalExtensionMap g (detiltScaleInv hn v u)))) a -
        fderiv ℝ (fderiv ℝ
          (fun u ↦ straightenTanCLM hn v (normalExtensionMap g (detiltScaleInv hn v u)))) b) +
      (fderiv ℝ (fderiv ℝ
          (fun u ↦ straightenVertCLM hn v (ψt (straightenTanInputCLM v u)))) a -
        fderiv ℝ (fderiv ℝ
          (fun u ↦ straightenVertCLM hn v (ψt (straightenTanInputCLM v u)))) b) := by abel
  rw [hre]
  refine (norm_add_le _ _).trans ?_
  linarith

private lemma straightenPerturb_zero (hn : 0 < n) {C : BoundaryGraphChart n} (ρ : ℝ)
    (h0 : C.profile 0 = 0) : straightenPerturb hn C ρ 0 = 0 := by
  have hsc : detiltScaleInv hn (gradient C.profile 0) 0 = (0, 0) := map_zero _
  have htan : tangentialCoord (0 : EuclideanSpace ℝ (Fin n)) = 0 := by ext i; simp
  simp only [straightenPerturb, hsc, htan, map_zero, normalExtensionMap_zero,
    localizedProfile_zero ρ h0]
  have hjoin : @euclideanSplitJoin n 0 0 = 0 := by ext i; simp
  rw [hjoin, map_zero]

private lemma fderiv_straightenPerturb_zero (hn : 0 < n) {C : BoundaryGraphChart n} (ρ : ℝ)
    (h0 : C.profile 0 = 0) (hψ : ContDiff ℝ 2 C.profile) :
    fderiv ℝ (straightenPerturb hn C ρ) 0 = 0 := by
  have hψt : ContDiff ℝ 2 (localizedProfile ρ C.profile) := contDiff_two_localizedProfile ρ hψ
  have hg : ContDiff ℝ 1 (fun z' ↦ -gradient (localizedProfile ρ C.profile) z') :=
    (contDiff_gradient (k := 1) hψt).neg
  rw [fderiv_straightenPerturb_eq hn ρ hψ 0,
    fderiv_clm_comp_clm (straightenTanCLM hn _) (detiltScaleInv hn _)
      (contDiff_two_normalExtensionMap hg) 0,
    fderiv_clm_comp_clm (straightenVertCLM hn _) (straightenTanInputCLM _) hψt 0]
  have hL₂0 : detiltScaleInv hn (gradient C.profile 0) 0 = (0, 0) := map_zero _
  have hL₄0 : straightenTanInputCLM (gradient C.profile 0) 0 = 0 := map_zero _
  have hg0 : -gradient (localizedProfile ρ C.profile) 0 = 0 := by
    have hnorm : ‖gradient (localizedProfile ρ C.profile) 0‖ = 0 := by
      rw [norm_gradient_eq_norm_fderiv, fderiv_localizedProfile_zero ρ h0 hψ, norm_zero]
    rw [norm_eq_zero.mp hnorm, neg_zero]
  have hDψ0 : fderiv ℝ (localizedProfile ρ C.profile) 0 = 0 :=
    fderiv_localizedProfile_zero ρ h0 hψ
  ext u
  simp only [add_apply, ContinuousLinearMap.comp_apply, hL₂0, hL₄0,
    fderiv_normalExtensionMap_zero hg, hg0, smul_zero, map_zero, hDψ0, zero_apply, add_zero]

/-! ### Geometric Flattening and Exact Neumann Equivalence on $B(0, \rho_1)$ -/

private lemma straightenMap_coord_eq (hn : 0 < n) (C : BoundaryGraphChart n) (ρ : ℝ)
    (w : EuclideanSpace ℝ (Fin n)) :
    let v := gradient C.profile 0
    let s := detiltFactor v
    let z' := detiltTanInv v (tangentialCoord w)
    let zₙ := s⁻¹ * verticalCoord w
    let ψt := localizedProfile ρ C.profile
    let g := fun x ↦ -gradient ψt x
    C.toCoord (straightenMap hn C ρ w) =
      @euclideanSplitJoin n
        (z' - zₙ • v + normalExtensionMap g (z', zₙ))
        (zₙ + ⟪v, z'⟫_ℝ + ψt z') := by
  intro v s z' zₙ ψt g
  dsimp only [straightenMap, straightenPerturb]
  rw [C.toCoord_fromCoord, map_add, LinearIsometryEquiv.apply_symm_apply, detiltOrthogonal_apply,
    detiltScaleInv_apply]
  ext i
  rw [PiLp.add_apply, euclideanSplitJoin_apply, euclideanSplitJoin_apply, euclideanSplitJoin_apply]
  split_ifs <;> rfl

private lemma straightenMap_sign_matching (hn : 0 < n)
    {C : BoundaryGraphChart n} {r₀ M : ℝ} (hr₀ : 0 < r₀) (hM : 0 < M)
    (h0 : C.profile 0 = 0) (hψ : ContDiff ℝ 2 C.profile)
    (hM₁ : ∀ x, ‖iteratedFDeriv ℝ 1 C.profile x‖ ≤ M)
    (hM₂ : ∀ x, ‖iteratedFDeriv ℝ 2 C.profile x‖ ≤ M)
    {w : EuclideanSpace ℝ (Fin n)} (hw : ‖w‖ < straightenBallRadius n r₀ M) :
    let ρ := straightenCutoffRadius n r₀ M
    let y := C.toCoord (straightenMap hn C ρ w)
    y ∈ boundaryCylinder n r₀ M ∧
      (C.profile (tangentialCoord y) < verticalCoord y ↔ 0 < verticalCoord w) ∧
      (verticalCoord y = C.profile (tangentialCoord y) ↔ verticalCoord w = 0) := by
  set ρ := straightenCutoffRadius n r₀ M
  set ρ₁ := straightenBallRadius n r₀ M
  have hρ : 0 < ρ := straightenCutoffRadius_pos n hr₀ hM
  set v := gradient C.profile 0
  set s := detiltFactor v
  have hs : 1 ≤ s := one_le_detiltFactor v
  have hs_pos : 0 < s := detiltFactor_pos v
  set z' := detiltTanInv v (tangentialCoord w)
  set zₙ := s⁻¹ * verticalCoord w
  set ψt := localizedProfile ρ C.profile
  set g := fun x ↦ -gradient ψt x
  have hz'_le : ‖z'‖ ≤ ‖w‖ :=
    ((detiltTanInv v).le_opNorm _).trans
      ((mul_le_of_le_one_left (norm_nonneg _) (opNorm_detiltTanInv_le v)).trans
        (norm_tangentialCoord_le w))
  have hρ₁_le_ρ4 : ρ₁ ≤ ρ / 4 := min_le_left _ _
  have hρ₁_le_r₀4 : ρ₁ ≤ r₀ / 4 := (min_le_right _ _).trans (min_le_left _ _)
  have hρ₁_le_M : ρ₁ ≤ 1 / (8 * (M + 2) ^ 3) := (min_le_right _ _).trans (min_le_right _ _)
  have hR_cd : ContDiff ℝ 2 (straightenPerturb hn C ρ) := contDiff_two_straightenPerturb hn ρ hψ
  have hR_lip : ∀ u, ‖fderiv ℝ (straightenPerturb hn C ρ) u‖ ≤ 1 / 2 :=
    norm_fderiv_straightenPerturb_le hn hr₀ hM h0 hψ hM₂
  have hy_mem : C.toCoord (straightenMap hn C ρ w) ∈ boundaryCylinder n r₀ M := by
    refine C.toCoord_mem_boundaryCylinder_of_mem_ball hr₀ hM.le ?_
    rw [mem_ball, dist_eq_norm]
    have hnorm : ‖straightenMap hn C ρ w - C.center‖ = ‖w + straightenPerturb hn C ρ w‖ := by
      simp only [straightenMap, BoundaryGraphChart.fromCoord_apply, add_sub_cancel_left,
        LinearIsometryEquiv.norm_map]
    rw [hnorm]
    have hF0 : (0 : EuclideanSpace ℝ (Fin n)) + straightenPerturb hn C ρ 0 = 0 := by
      rw [zero_add, straightenPerturb_zero hn ρ h0]
    have hlip := norm_globalPerturb_sub_le hR_cd hR_lip w 0
    rw [hF0, sub_zero, sub_zero] at hlip
    linarith
  have hχ1 : pnsRadCut (n - 1) ρ z' = 1 :=
    pnsRadCut_eq_one_norm_le hρ (by linarith)
  have hψt_eq : ψt z' = detiltedProfile C.profile z' := by
    simp [ψt, localizedProfile_apply, hχ1]
  have hy_eq := straightenMap_coord_eq hn C ρ w
  set y := C.toCoord (straightenMap hn C ρ w)
  set y' := z' - zₙ • v + normalExtensionMap g (z', zₙ)
  set yₙ := zₙ + ⟪v, z'⟫_ℝ + ψt z'
  have hytan : tangentialCoord y = y' := by
    simpa only [y, y', v, s, z', zₙ, ψt, g, tangentialCoord_euclideanSplitJoin] using
      congrArg tangentialCoord hy_eq
  have hyv : verticalCoord y = yₙ := by
    simpa only [y, yₙ, v, s, z', zₙ, ψt, g, verticalCoord_euclideanSplitJoin hn] using
      congrArg verticalCoord hy_eq
  have hv_le : ‖v‖ ≤ M := by
    dsimp only [v]
    rw [norm_gradient_eq_norm_fderiv, ← norm_iteratedFDeriv_one]
    exact hM₁ 0
  have hg₀ : ∀ x, ‖g x‖ ≤ 1 / (8 * (M + 1)) := fun x ↦ by
    have h1 : ‖g x‖ ≤ (radialBumpConst (n - 1) + 1) * M * ρ := by
      dsimp only [g]
      rw [norm_neg, norm_gradient_eq_norm_fderiv]
      exact norm_fderiv_localizedProfile_le hρ hM.le h0 hψ hM₂ x
    have hρ_le : ρ ≤ 1 / (8 * (normalExtKernelL1 (n - 1) + 1) *
        (radialBumpConst (n - 1) + 1) * (M + 1) ^ 2) := min_le_right _ _
    have hL_nn := normalExtKernelL1_nonneg (n - 1)
    have hB_ge := one_le_radialBumpConst (n - 1)
    have hmul := mul_le_mul_of_nonneg_left hρ_le
      (show 0 ≤ (radialBumpConst (n - 1) + 1) * M by positivity)
    have hden_pos : 0 < 8 * (normalExtKernelL1 (n - 1) + 1) *
        (radialBumpConst (n - 1) + 1) * (M + 1) ^ 2 := by positivity
    have hcmp : (radialBumpConst (n - 1) + 1) * M *
        (1 / (8 * (normalExtKernelL1 (n - 1) + 1) * (radialBumpConst (n - 1) + 1) *
          (M + 1) ^ 2)) ≤ 1 / (8 * (M + 1)) := by
      rw [mul_one_div, div_le_div_iff₀ hden_pos (by positivity)]
      have h1L : 1 ≤ normalExtKernelL1 (n - 1) + 1 := by linarith
      have hM1 : M * (M + 1) ≤ (M + 1) ^ 2 := by nlinarith
      have hBnn : 0 ≤ radialBumpConst (n - 1) + 1 := by linarith
      calc (radialBumpConst (n - 1) + 1) * M * (8 * (M + 1))
          = 8 * (radialBumpConst (n - 1) + 1) * (M * (M + 1)) := by ring
        _ ≤ 8 * (radialBumpConst (n - 1) + 1) * (M + 1) ^ 2 := by
            exact mul_le_mul_of_nonneg_left hM1 (by positivity)
        _ ≤ (normalExtKernelL1 (n - 1) + 1) * (8 * (radialBumpConst (n - 1) + 1) * (M + 1) ^ 2) :=
            le_mul_of_one_le_left (by positivity) h1L
        _ = 1 * (8 * (normalExtKernelL1 (n - 1) + 1) * (radialBumpConst (n - 1) + 1) *
              (M + 1) ^ 2) := by ring
    exact h1.trans (hmul.trans hcmp)
  have hHg_bound : ‖normalExtensionMap g (z', zₙ)‖ ≤ |zₙ| * (1 / (8 * (M + 1))) := by
    rw [normalExtensionMap_apply, norm_smul, Real.norm_eq_abs]
    have hker := norm_normalKernelIntegral_le (contDiff_stdMollifier (n - 1)).continuous
      (hasCompactSupport_stdMollifier (n - 1)) hg₀ (z', zₙ)
    have hint1 : ∫ x, |stdMollifier (n - 1) x| = 1 := by
      have : (fun x ↦ |stdMollifier (n - 1) x|) = stdMollifier (n - 1) :=
        funext fun x ↦ abs_of_nonneg (stdMollifier_nonneg (n - 1) x)
      rw [this, integral_stdMollifier]
    rw [hint1, one_mul] at hker
    exact mul_le_mul_of_nonneg_left hker (abs_nonneg _)
  have hterm1 : |⟪v, normalExtensionMap g (z', zₙ)⟫_ℝ| ≤ (1 / 8 : ℝ) * |zₙ| := by
    calc |⟪v, normalExtensionMap g (z', zₙ)⟫_ℝ|
        ≤ ‖v‖ * ‖normalExtensionMap g (z', zₙ)‖ := abs_real_inner_le_norm _ _
      _ ≤ M * (|zₙ| * (1 / (8 * (M + 1)))) :=
          mul_le_mul hv_le hHg_bound (norm_nonneg _) hM.le
      _ ≤ (1 / 8 : ℝ) * |zₙ| := by
          have hMdiv : M / (8 * (M + 1)) ≤ 1 / 8 := by
            rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
          have hEq : M * (|zₙ| * (1 / (8 * (M + 1)))) = (M / (8 * (M + 1))) * |zₙ| := by ring
          rw [hEq]
          exact mul_le_mul_of_nonneg_right hMdiv (abs_nonneg _)
  have hzn_le : |zₙ| ≤ ‖w‖ := by
    have hinv : s⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hs
    have hvw : |verticalCoord w| ≤ ‖w‖ := by
      simpa [vertProjCLM_apply hn] using
        ((vertProjCLM hn).le_opNorm w).trans
          (mul_le_of_le_one_left (norm_nonneg w) (opNorm_vertProjCLM_le hn))
    rw [abs_mul, abs_of_pos (inv_pos.mpr hs_pos)]
    exact (mul_le_of_le_one_left (abs_nonneg _) hinv).trans hvw
  have hdy_le : ‖y' - z'‖ ≤ (M + 1) * |zₙ| := by
    have hdy : y' - z' = -(zₙ • v) + normalExtensionMap g (z', zₙ) := by
      simp only [y']; abel
    rw [hdy]
    refine (norm_add_le _ _).trans ?_
    rw [norm_neg, norm_smul, Real.norm_eq_abs]
    have h1 : |zₙ| * ‖v‖ ≤ M * |zₙ| := by
      rw [mul_comm]; exact mul_le_mul_of_nonneg_right hv_le (abs_nonneg _)
    have h2 : ‖normalExtensionMap g (z', zₙ)‖ ≤ |zₙ| :=
      hHg_bound.trans (mul_le_of_le_one_right (abs_nonneg _) (by
        rw [div_le_one (by positivity)]; linarith))
    linarith
  have hterm2 : |detiltedProfile C.profile y' - detiltedProfile C.profile z'| ≤
      (1 / 8 : ℝ) * |zₙ| := by
    let R := (M + 2) * ρ₁
    have hρ₁_pos : 0 < ρ₁ := lt_of_le_of_lt (norm_nonneg w) hw
    have hz'_mem : z' ∈ closedBall (0 : EuclideanSpace ℝ (Fin (n - 1))) R := by
      rw [mem_closedBall_zero_iff]
      have : ‖w‖ ≤ R := by dsimp only [R]; nlinarith
      exact hz'_le.trans this
    have hy'_mem : y' ∈ closedBall (0 : EuclideanSpace ℝ (Fin (n - 1))) R := by
      rw [mem_closedBall_zero_iff]
      have htri : ‖y'‖ ≤ ‖z'‖ + ‖y' - z'‖ := by
        simpa [add_sub_cancel] using norm_add_le z' (y' - z')
      dsimp only [R]; nlinarith
    have hd : ∀ u ∈ closedBall (0 : EuclideanSpace ℝ (Fin (n - 1))) R,
        DifferentiableAt ℝ (detiltedProfile C.profile) u := fun u _ ↦
      (contDiff_two_detiltedProfile hψ).differentiable (by norm_num) u
    have hbd : ∀ u ∈ closedBall (0 : EuclideanSpace ℝ (Fin (n - 1))) R,
        ‖fderiv ℝ (detiltedProfile C.profile) u‖ ≤ M * R := fun u hu ↦ by
      rw [mem_closedBall_zero_iff] at hu
      exact (norm_fderiv_detiltedProfile_le hψ hM₂ u).trans
        (mul_le_mul_of_nonneg_left hu hM.le)
    have hconv : Convex ℝ (closedBall (0 : EuclideanSpace ℝ (Fin (n - 1))) R) :=
      convex_closedBall 0 R
    have hmv := hconv.norm_image_sub_le_of_norm_fderiv_le hd hbd hz'_mem hy'_mem
    rw [Real.norm_eq_abs] at hmv
    have hcoef : M * R * (M + 1) ≤ 1 / 8 := by
      have h1 : M * (M + 2) * (M + 1) ≤ (M + 2) ^ 3 := by nlinarith
      have h2 : (M + 2) ^ 3 * ρ₁ ≤ 1 / 8 := by
        have := mul_le_mul_of_nonneg_left hρ₁_le_M (show 0 ≤ (M + 2) ^ 3 by positivity)
        have hpos : 0 < (M + 2) ^ 3 := by positivity
        have hsimp : (M + 2) ^ 3 * (1 / (8 * (M + 2) ^ 3)) = 1 / 8 := by field_simp
        linarith
      have hρ₁_nn : 0 ≤ ρ₁ := (straightenBallRadius_pos n hr₀ hM).le
      have : M * R * (M + 1) = (M * (M + 2) * (M + 1)) * ρ₁ := by dsimp only [R]; ring
      rw [this]
      exact (mul_le_mul_of_nonneg_right h1 hρ₁_nn).trans h2
    calc |detiltedProfile C.profile y' - detiltedProfile C.profile z'|
        ≤ M * R * ‖y' - z'‖ := hmv
      _ ≤ M * R * ((M + 1) * |zₙ|) :=
          mul_le_mul_of_nonneg_left hdy_le (by
            have hρ₁_nn : 0 ≤ ρ₁ := (straightenBallRadius_pos n hr₀ hM).le; positivity)
      _ = (M * R * (M + 1)) * |zₙ| := by ring
      _ ≤ (1 / 8 : ℝ) * |zₙ| := mul_le_mul_of_nonneg_right hcoef (abs_nonneg _)
  have hdiff_id : yₙ - C.profile y' =
      zₙ * (1 + ‖v‖ ^ 2) - ⟪v, normalExtensionMap g (z', zₙ)⟫_ℝ -
        (detiltedProfile C.profile y' - detiltedProfile C.profile z') := by
    have hψy' : C.profile y' = detiltedProfile C.profile y' + ⟪v, y'⟫_ℝ := by
      simp [detiltedProfile_apply, v]
    have hvy' : ⟪v, y'⟫_ℝ = ⟪v, z'⟫_ℝ - zₙ * ‖v‖ ^ 2 + ⟪v, normalExtensionMap g (z', zₙ)⟫_ℝ := by
      simp only [y', inner_add_right, inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq]
    rw [hψy', hvy']
    simp only [yₙ, hψt_eq]
    ring
  have herr : |(yₙ - C.profile y') - zₙ * (1 + ‖v‖ ^ 2)| ≤ (1 / 4 : ℝ) * |zₙ| := by
    have hEq : (yₙ - C.profile y') - zₙ * (1 + ‖v‖ ^ 2) =
        -(⟪v, normalExtensionMap g (z', zₙ)⟫_ℝ +
          (detiltedProfile C.profile y' - detiltedProfile C.profile z')) := by
      rw [hdiff_id]; ring
    rw [hEq, abs_neg]
    exact (abs_add_le _ _).trans (by linarith)
  have hzn_pos_iff : 0 < zₙ ↔ 0 < verticalCoord w := by
    simp only [zₙ]; exact mul_pos_iff_of_pos_left (inv_pos.mpr hs_pos)
  have hzn_zero_iff : zₙ = 0 ↔ verticalCoord w = 0 := by
    simp only [zₙ, mul_eq_zero, inv_eq_zero, hs_pos.ne', false_or]
  refine ⟨hy_mem, ?_, ?_⟩
  · rw [hytan, hyv, ← hzn_pos_iff]
    constructor
    · intro hlt
      by_contra hle
      push Not at hle
      have habs : |zₙ| = -zₙ := abs_of_nonpos hle
      have hup := (abs_le.mp herr).2
      rw [habs] at hup
      have : zₙ * (1 + ‖v‖ ^ 2) ≤ zₙ := by nlinarith [sq_nonneg ‖v‖]
      linarith
    · intro hpos
      have habs : |zₙ| = zₙ := abs_of_pos hpos
      have hlo := (abs_le.mp herr).1
      rw [habs] at hlo
      have : zₙ ≤ zₙ * (1 + ‖v‖ ^ 2) := by nlinarith [sq_nonneg ‖v‖]
      linarith
  · rw [hytan, hyv, ← hzn_zero_iff]
    constructor
    · intro heq
      rw [heq, sub_self, zero_sub, abs_neg, abs_mul,
        abs_of_pos (show 0 < 1 + ‖v‖ ^ 2 by positivity)] at herr
      have hge : |zₙ| ≤ |zₙ| * (1 + ‖v‖ ^ 2) := by nlinarith [abs_nonneg zₙ, sq_nonneg ‖v‖]
      have hzero : |zₙ| = 0 := by linarith [abs_nonneg zₙ]
      exact abs_eq_zero.mp hzero
    · intro hz0
      rw [hz0, zero_mul, abs_zero, mul_zero, sub_zero] at herr
      have hzero : |yₙ - C.profile y'| = 0 := le_antisymm herr (abs_nonneg _)
      exact sub_eq_zero.mp (abs_eq_zero.mp hzero)

private lemma fderiv_straightenMap_verticalBasisVec {r₀ M : ℝ} {D : GaussGreenBundle n}
    (hn : 0 < n) {C : BoundaryGraphChart n}
    (hr₀ : 0 < r₀) (hM : 0 < M) (hψ : ContDiff ℝ 2 C.profile)
    (hnorm : ∀ z' : EuclideanSpace ℝ (Fin (n - 1)), ‖z'‖ < r₀ →
      D.outwardNormal (C.fromCoord (@euclideanSplitJoin n z' (C.profile z'))) =
        chartOutwardNormal C z')
    {w : EuclideanSpace ℝ (Fin n)} (hw : ‖w‖ < straightenBallRadius n r₀ M)
    (hw0 : verticalCoord w = 0) :
    let ρ := straightenCutoffRadius n r₀ M
    let v := gradient C.profile 0
    let z' := detiltTanInv v (tangentialCoord w)
    fderiv ℝ (straightenMap hn C ρ) w (verticalBasisVec hn) =
      -(Real.sqrt (1 + ‖gradient C.profile z'‖ ^ 2) / detiltFactor v) •
        D.outwardNormal (straightenMap hn C ρ w) := by
  intro ρ v z'
  have hρ : 0 < ρ := straightenCutoffRadius_pos n hr₀ hM
  have hs_pos : 0 < detiltFactor v := detiltFactor_pos v
  set ψt := localizedProfile ρ C.profile
  set g := fun x ↦ -gradient ψt x
  have hψt : ContDiff ℝ 2 ψt := contDiff_two_localizedProfile ρ hψ
  have hg : ContDiff ℝ 1 g := (contDiff_gradient (k := 1) hψt).neg
  have hz'_le : ‖z'‖ ≤ ‖w‖ :=
    ((detiltTanInv v).le_opNorm _).trans
      ((mul_le_of_le_one_left (norm_nonneg _) (opNorm_detiltTanInv_le v)).trans
        (norm_tangentialCoord_le w))
  have hz'_lt_ρ2 : ‖z'‖ < ρ / 2 :=
    lt_of_le_of_lt hz'_le (lt_of_lt_of_le hw ((min_le_left _ _).trans (by linarith)))
  have hz'_lt_r₀ : ‖z'‖ < r₀ :=
    lt_of_le_of_lt hz'_le (lt_of_lt_of_le hw (((min_le_right _ _).trans (min_le_left _ _)).trans
      (by linarith)))
  have hψt_ev : ψt =ᶠ[𝓝 z'] detiltedProfile C.profile := by
    filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds hz'_lt_ρ2] with u hu
    simp [ψt, localizedProfile_apply, pnsRadCut_eq_one_norm_le hρ hu.le]
  have hgrad_ψt : gradient ψt z' = gradient C.profile z' - v := by
    have hfd : fderiv ℝ ψt z' = fderiv ℝ (detiltedProfile C.profile) z' := hψt_ev.fderiv_eq
    change (InnerProductSpace.toDual ℝ _).symm (fderiv ℝ ψt z') = _
    rw [hfd, fderiv_detiltedProfile_eq hψ z', map_sub, LinearIsometryEquiv.symm_apply_apply]
    rfl
  have hg_val : g z' = v - gradient C.profile z' := by
    simp only [g, hgrad_ψt, neg_sub]
  have hmap_pt : straightenMap hn C ρ w =
      C.fromCoord (@euclideanSplitJoin n z' (C.profile z')) := by
    have hcoord := straightenMap_coord_eq hn C ρ w
    have hzn0 : (detiltFactor v)⁻¹ * verticalCoord w = 0 := by rw [hw0, mul_zero]
    have hψtz' : ψt z' = detiltedProfile C.profile z' := hψt_ev.eq_of_nhds
    have hgraph : C.toCoord (straightenMap hn C ρ w) =
        @euclideanSplitJoin n z' (C.profile z') := by
      rw [hcoord, hzn0, zero_smul, sub_zero, normalExtensionMap_zero, add_zero, zero_add]
      change @euclideanSplitJoin n z' (⟪v, z'⟫_ℝ + ψt z') = _
      rw [hψtz']
      congr 1; simp [detiltedProfile_apply, v]
    rw [← C.fromCoord_toCoord (straightenMap hn C ρ w), hgraph]
  have hnorm_eq : D.outwardNormal (straightenMap hn C ρ w) = chartOutwardNormal C z' := by
    rw [hmap_pt]
    exact hnorm z' hz'_lt_r₀
  let L₁ := (detiltOrthogonal hn v).symm.toLinearIsometry.toContinuousLinearMap.comp (injTanCLM hn)
  let L₂ := detiltScaleInv hn v
  let L₃ :=
    (detiltOrthogonal hn v).symm.toLinearIsometry.toContinuousLinearMap.comp (injVertCLM hn)
  let L₄ := (detiltTanInv v).comp (tanProjCLM n)
  have hsum : straightenPerturb hn C ρ =
      fun u ↦ L₁ (normalExtensionMap g (L₂ u)) + L₃ (ψt (L₄ u)) :=
    funext fun u ↦ straightenPerturb_eq_sum hn C ρ u
  have hcd1 : ContDiff ℝ 2 (fun u ↦ L₁ (normalExtensionMap g (L₂ u))) :=
    L₁.contDiff.comp ((contDiff_two_normalExtensionMap hg).comp L₂.contDiff)
  have hcd2 : ContDiff ℝ 2 (fun u ↦ L₃ (ψt (L₄ u))) := L₃.contDiff.comp (hψt.comp L₄.contDiff)
  have hR_fd : fderiv ℝ (straightenPerturb hn C ρ) w (verticalBasisVec hn) =
      (detiltOrthogonal hn v).symm
        (@euclideanSplitJoin n ((detiltFactor v)⁻¹ • (v - gradient C.profile z')) 0) := by
    rw [hsum, fderiv_fun_add (hcd1.differentiable (by norm_num) w)
      (hcd2.differentiable (by norm_num) w),
      fderiv_clm_comp_clm L₁ L₂ (contDiff_two_normalExtensionMap hg) w,
      fderiv_clm_comp_clm L₃ L₄ hψt w]
    have hL₂w : L₂ w = (z', 0) := by
      simp [L₂, detiltScaleInv_apply, hw0, z']
    have hL₂e : L₂ (verticalBasisVec hn) = (0, (detiltFactor v)⁻¹) := by
      simp [L₂, detiltScaleInv_apply, tangentialCoord_verticalBasisVec,
        verticalCoord_verticalBasisVec]
    have hL₄e : L₄ (verticalBasisVec hn) = 0 := by
      simp [L₄, tanProjCLM_apply, tangentialCoord_verticalBasisVec]
    simp only [add_apply, ContinuousLinearMap.comp_apply, hL₂w, hL₂e, hL₄e,
      map_zero, add_zero, fderiv_normalExtensionMap_zero hg, hg_val,
      L₁, LinearIsometry.coe_toContinuousLinearMap,
      LinearIsometryEquiv.coe_toLinearIsometry, injTanCLM_apply]
  let Q := (detiltOrthogonal hn v).trans C.rotation.symm
  have hΦ_eq : straightenMap hn C ρ = fun u ↦ C.center + Q (u + straightenPerturb hn C ρ u) :=
    funext fun u ↦ by
      simp [straightenMap, Q, v, BoundaryGraphChart.fromCoord_apply,
        LinearIsometryEquiv.trans_apply]
  have hF_fd : HasFDerivAt (fun u ↦ u + straightenPerturb hn C ρ u)
      (ContinuousLinearMap.id ℝ _ + fderiv ℝ (straightenPerturb hn C ρ) w) w :=
    (hasFDerivAt_id w).fun_add
      ((contDiff_two_straightenPerturb hn ρ hψ).differentiable (by norm_num) w).hasFDerivAt
  have hΦ_fd : HasFDerivAt (straightenMap hn C ρ)
      (Q.toLinearIsometry.toContinuousLinearMap.comp
        (ContinuousLinearMap.id ℝ _ + fderiv ℝ (straightenPerturb hn C ρ) w)) w := by
    rw [hΦ_eq]
    simpa using (hasFDerivAt_const C.center w).fun_add
      (Q.toLinearIsometry.toContinuousLinearMap.hasFDerivAt.comp w hF_fd)
  rw [hΦ_fd.fderiv, hnorm_eq]
  simp only [ContinuousLinearMap.comp_apply, add_apply,
    ContinuousLinearMap.id_apply, hR_fd, LinearIsometry.coe_toContinuousLinearMap,
    LinearIsometryEquiv.coe_toLinearIsometry, Q, LinearIsometryEquiv.trans_apply, map_add,
    LinearIsometryEquiv.apply_symm_apply, detiltOrthogonal_apply_verticalBasisVec]
  have hcomb : (-(detiltFactor v)⁻¹) • @euclideanSplitJoin n v (-1) +
      @euclideanSplitJoin n ((detiltFactor v)⁻¹ • (v - gradient C.profile z')) 0 =
      (-(detiltFactor v)⁻¹) • @euclideanSplitJoin n (gradient C.profile z') (-1) := by
    ext i
    rw [PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply, euclideanSplitJoin_apply,
      euclideanSplitJoin_apply, euclideanSplitJoin_apply]
    simp only [PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
    split_ifs <;> ring
  rw [← map_add, hcomb, map_smul, ← chartRawNormal_apply]
  have hraw : chartRawNormal C z' =
      Real.sqrt (1 + ‖gradient C.profile z'‖ ^ 2) • chartOutwardNormal C z' := by
    rw [chartOutwardNormal_apply, smul_smul,
      mul_inv_cancel₀ (Real.sqrt_pos.mpr (by positivity)).ne', one_smul]
  rw [hraw, smul_smul]
  congr 1; ring

/-! ### Uniform Straightened Boundary Chart Package -/

/-- A global normal-preserving $C^{2,\delta}$ boundary straightening chart centered at
$z_0 \in \partial\Omega$, carrying uniform bi-Lipschitz, $C^2$, $C^{2,\delta}$, geometric
flattening, and Neumann equivalence properties. -/
structure StraightenedBoundaryChart (δ : ℝ) (D : GaussGreenBundle n)
    (ρ₁ K₂ K_δ K₂_inv K_δ_inv : ℝ) (z₀ : EuclideanSpace ℝ (Fin n)) where
  /-- Forward global $C^{2,\delta}$ straightening diffeomorphism $\widehat\Psi$. -/
  toFun : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)
  /-- Inverse global $C^{2,\delta}$ straightening diffeomorphism $\widehat\Psi^{-1}$. -/
  invFun : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)
  /-- Exact orthogonal linear isometry $D\widehat\Psi(0) \in \mathrm{O}(n)$. -/
  derivAtZero : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n)
  right_inv : ∀ x, toFun (invFun x) = x
  left_inv : ∀ w, invFun (toFun w) = w
  map_zero : toFun 0 = z₀
  inv_center : invFun z₀ = 0
  contDiff_toFun : ContDiff ℝ 2 toFun
  contDiff_invFun : ContDiff ℝ 2 invFun
  fderiv_toFun_zero : fderiv ℝ toFun 0 = derivAtZero.toLinearIsometry.toContinuousLinearMap
  fderiv_invFun_center :
    fderiv ℝ invFun z₀ = derivAtZero.symm.toLinearIsometry.toContinuousLinearMap
  lip_toFun : ∀ w₁ w₂, ‖toFun w₁ - toFun w₂‖ ≤ (3 / 2 : ℝ) * ‖w₁ - w₂‖
  lip_invFun : ∀ x₁ x₂, ‖invFun x₁ - invFun x₂‖ ≤ 2 * ‖x₁ - x₂‖
  norm_fderiv_toFun : ∀ w, ‖fderiv ℝ toFun w‖ ≤ (3 / 2 : ℝ)
  norm_fderiv_invFun : ∀ x, ‖fderiv ℝ invFun x‖ ≤ 2
  norm_fderiv2_toFun : ∀ w, ‖fderiv ℝ (fderiv ℝ toFun) w‖ ≤ K₂
  hold_fderiv2_toFun : ∀ w₁ w₂,
    ‖fderiv ℝ (fderiv ℝ toFun) w₁ - fderiv ℝ (fderiv ℝ toFun) w₂‖ ≤ K_δ * ‖w₁ - w₂‖ ^ δ
  norm_fderiv2_invFun : ∀ x, ‖fderiv ℝ (fderiv ℝ invFun) x‖ ≤ K₂_inv
  hold_fderiv2_invFun : ∀ x₁ x₂,
    ‖fderiv ℝ (fderiv ℝ invFun) x₁ - fderiv ℝ (fderiv ℝ invFun) x₂‖ ≤ K_δ_inv * ‖x₁ - x₂‖ ^ δ
  mem_interior_iff : ∀ w, ‖w‖ < ρ₁ → (toFun w ∈ D.interiorSet ↔ 0 < verticalCoord w)
  mem_boundary_iff : ∀ w, ‖w‖ < ρ₁ → (toFun w ∈ D.boundarySet ↔ verticalCoord w = 0)
  mem_closure_iff : ∀ w, ‖w‖ < ρ₁ → (toFun w ∈ closure D.interiorSet ↔ 0 ≤ verticalCoord w)
  neumann_iff : ∀ (hn : 0 < n) (w : EuclideanSpace ℝ (Fin n)),
    ‖w‖ < ρ₁ → verticalCoord w = 0 →
    ∀ (u : EuclideanSpace ℝ (Fin n) → ℝ), DifferentiableAt ℝ u (toFun w) →
      (⟪gradient u (toFun w), D.outwardNormal (toFun w)⟫_ℝ = 0 ↔
        fderiv ℝ (u ∘ toFun) w (verticalBasisVec hn) = 0)

@[simp]
theorem StraightenedBoundaryChart.toFun_zero {δ : ℝ} {D : GaussGreenBundle n}
    {ρ₁ K₂ K_δ K₂_inv K_δ_inv : ℝ} {z₀ : EuclideanSpace ℝ (Fin n)}
    (Φ : StraightenedBoundaryChart δ D ρ₁ K₂ K_δ K₂_inv K_δ_inv z₀) :
    Φ.toFun 0 = z₀ := Φ.map_zero

@[simp]
theorem StraightenedBoundaryChart.invFun_center {δ : ℝ} {D : GaussGreenBundle n}
    {ρ₁ K₂ K_δ K₂_inv K_δ_inv : ℝ} {z₀ : EuclideanSpace ℝ (Fin n)}
    (Φ : StraightenedBoundaryChart δ D ρ₁ K₂ K_δ K₂_inv K_δ_inv z₀) :
    Φ.invFun z₀ = 0 := Φ.inv_center

/-! ### Factored Helpers for Constructing `StraightenedBoundaryChart` -/

private lemma affinePerturb_diffeo_basic {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {R : E → E} (hR_cd : ContDiff ℝ 2 R)
    (hR_lip : ∀ w, ‖fderiv ℝ R w‖ ≤ 1 / 2) (hR0 : R 0 = 0) (hDR0 : fderiv ℝ R 0 = 0)
    (Q : E ≃ₗᵢ[ℝ] E) (z₀ : E) :
    let Φ := fun w ↦ z₀ + Q (w + R w)
    let Φinv := fun x ↦ globalPerturbInv R (Q.symm (x - z₀))
    (∀ x, Φ (Φinv x) = x) ∧ (∀ w, Φinv (Φ w) = w) ∧
    Φ 0 = z₀ ∧ Φinv z₀ = 0 ∧
    ContDiff ℝ 2 Φ ∧ ContDiff ℝ 2 Φinv ∧
    fderiv ℝ Φ 0 = Q.toLinearIsometry.toContinuousLinearMap ∧
    fderiv ℝ Φinv z₀ = Q.symm.toLinearIsometry.toContinuousLinearMap := by
  intro Φ Φinv
  have hF_cd : ContDiff ℝ 2 (fun w ↦ w + R w) := contDiff_id.add hR_cd
  have hG_cd : ContDiff ℝ 2 (globalPerturbInv R) := contDiff_two_globalPerturbInv hR_cd hR_lip
  have hG0 : globalPerturbInv R 0 = 0 := by
    have h0eq : (0 : E) + R 0 = 0 := by rw [zero_add, hR0]
    simpa [h0eq] using globalPerturbInv_left hR_cd hR_lip 0
  refine ⟨fun x ↦ ?_, fun w ↦ ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · dsimp only [Φ, Φinv]
    rw [globalPerturbInv_right hR_cd hR_lip, LinearIsometryEquiv.apply_symm_apply, add_sub_cancel]
  · dsimp only [Φ, Φinv]
    rw [add_sub_cancel_left, LinearIsometryEquiv.symm_apply_apply,
      globalPerturbInv_left hR_cd hR_lip]
  · simp [Φ, hR0]
  · simp [Φinv, hG0]
  · exact contDiff_const.add (Q.toLinearIsometry.toContinuousLinearMap.contDiff.comp hF_cd)
  · exact hG_cd.comp
      (Q.symm.toLinearIsometry.toContinuousLinearMap.contDiff.comp (contDiff_id.sub contDiff_const))
  · have hF_fd : HasFDerivAt (fun z ↦ z + R z) (ContinuousLinearMap.id ℝ E + fderiv ℝ R 0) 0 :=
      (hasFDerivAt_id 0).fun_add (hR_cd.differentiable (by norm_num) 0).hasFDerivAt
    have hΦ_fd : HasFDerivAt Φ
        (Q.toLinearIsometry.toContinuousLinearMap.comp
          (ContinuousLinearMap.id ℝ E + fderiv ℝ R 0)) 0 := by
      simpa [Φ] using (hasFDerivAt_const z₀ 0).fun_add
        (Q.toLinearIsometry.toContinuousLinearMap.hasFDerivAt.comp 0 hF_fd)
    rw [hΦ_fd.fderiv, hDR0, add_zero, ContinuousLinearMap.comp_id]
  · have haff : HasFDerivAt (fun z ↦ Q.symm (z - z₀))
        Q.symm.toLinearIsometry.toContinuousLinearMap z₀ := by
      have hsub : HasFDerivAt (fun z ↦ z - z₀) (ContinuousLinearMap.id ℝ E) z₀ :=
        (hasFDerivAt_id z₀).sub_const z₀
      simpa [Function.comp_def] using
        Q.symm.toLinearIsometry.toContinuousLinearMap.hasFDerivAt.comp z₀ hsub
    have hΦinv_fd : HasFDerivAt Φinv
        ((fderiv ℝ (globalPerturbInv R) (Q.symm (z₀ - z₀))).comp
          Q.symm.toLinearIsometry.toContinuousLinearMap) z₀ :=
      (hG_cd.differentiable (by norm_num) _).hasFDerivAt.comp z₀ haff
    rw [hΦinv_fd.fderiv, sub_self, map_zero, fderiv_globalPerturbInv_eq hR_cd hR_lip 0, hG0]
    have hDF0 : fderiv ℝ (fun z ↦ z + R z) 0 = 1 := by
      have hfd : HasFDerivAt (fun z ↦ z + R z) (ContinuousLinearMap.id ℝ E + fderiv ℝ R 0) 0 :=
        (hasFDerivAt_id (0 : E)).fun_add (hR_cd.differentiable (by norm_num) 0).hasFDerivAt
      rw [hfd.fderiv, hDR0, add_zero]; rfl
    rw [hDF0, Ring.inverse_one]
    exact ContinuousLinearMap.id_comp _

private lemma affinePerturb_lip_c1 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {R : E → E} (hR_cd : ContDiff ℝ 2 R)
    (hR_lip : ∀ w, ‖fderiv ℝ R w‖ ≤ 1 / 2) (Q : E ≃ₗᵢ[ℝ] E) (z₀ : E) :
    let Φ := fun w ↦ z₀ + Q (w + R w)
    let Φinv := fun x ↦ globalPerturbInv R (Q.symm (x - z₀))
    (∀ w₁ w₂, ‖Φ w₁ - Φ w₂‖ ≤ (3 / 2 : ℝ) * ‖w₁ - w₂‖) ∧
    (∀ x₁ x₂, ‖Φinv x₁ - Φinv x₂‖ ≤ 2 * ‖x₁ - x₂‖) ∧
    (∀ w, ‖fderiv ℝ Φ w‖ ≤ (3 / 2 : ℝ)) ∧
    (∀ x, ‖fderiv ℝ Φinv x‖ ≤ 2) := by
  intro Φ Φinv
  have hG_cd : ContDiff ℝ 2 (globalPerturbInv R) := contDiff_two_globalPerturbInv hR_cd hR_lip
  have hQ_le : ‖Q.toLinearIsometry.toContinuousLinearMap‖ ≤ 1 := opNorm_linearIsometryEquiv_le_one Q
  have hQs_le : ‖Q.symm.toLinearIsometry.toContinuousLinearMap‖ ≤ 1 :=
    opNorm_linearIsometryEquiv_le_one Q.symm
  have hid_le : ‖ContinuousLinearMap.id ℝ E‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ by simp
  refine ⟨fun w₁ w₂ ↦ ?_, fun x₁ x₂ ↦ ?_, fun w ↦ ?_, fun x ↦ ?_⟩
  · have hsub : Φ w₁ - Φ w₂ = Q ((w₁ + R w₁) - (w₂ + R w₂)) := by
      dsimp only [Φ]; rw [add_sub_add_left_eq_sub, map_sub]
    rw [hsub, Q.norm_map]
    exact norm_globalPerturb_sub_le hR_cd hR_lip w₁ w₂
  · refine (norm_globalPerturbInv_sub_le hR_cd hR_lip _ _).trans_eq ?_
    rw [← map_sub, Q.symm.norm_map, sub_sub_sub_cancel_right]
  · have hF_fd : HasFDerivAt (fun z ↦ z + R z) (ContinuousLinearMap.id ℝ E + fderiv ℝ R w) w :=
      (hasFDerivAt_id w).fun_add (hR_cd.differentiable (by norm_num) w).hasFDerivAt
    have hDΦ : fderiv ℝ Φ w =
        Q.toLinearIsometry.toContinuousLinearMap.comp
          (ContinuousLinearMap.id ℝ E + fderiv ℝ R w) :=
      ((hasFDerivAt_const z₀ w).fun_add
        (Q.toLinearIsometry.toContinuousLinearMap.hasFDerivAt.comp w hF_fd)).fderiv.trans
          (zero_add _)
    rw [hDΦ]
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
    have hsum : ‖ContinuousLinearMap.id ℝ E + fderiv ℝ R w‖ ≤ 3 / 2 :=
      (norm_add_le _ _).trans (by linarith [hid_le, hR_lip w])
    exact (mul_le_mul hQ_le hsum (norm_nonneg _) zero_le_one).trans (by rw [one_mul])
  · have haff : HasFDerivAt (fun z ↦ Q.symm (z - z₀))
        Q.symm.toLinearIsometry.toContinuousLinearMap x := by
      have hsub : HasFDerivAt (fun z ↦ z - z₀) (ContinuousLinearMap.id ℝ E) x :=
        (hasFDerivAt_id x).sub_const z₀
      simpa [Function.comp_def] using
        Q.symm.toLinearIsometry.toContinuousLinearMap.hasFDerivAt.comp x hsub
    have hDΦinv : fderiv ℝ Φinv x =
        (fderiv ℝ (globalPerturbInv R) (Q.symm (x - z₀))).comp
          Q.symm.toLinearIsometry.toContinuousLinearMap :=
      ((hG_cd.differentiable (by norm_num) _).hasFDerivAt.comp x haff).fderiv
    rw [hDΦinv]
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
    exact (mul_le_mul (norm_fderiv_globalPerturbInv_le hR_cd hR_lip _) hQs_le
      (norm_nonneg _) (by norm_num)).trans (by rw [mul_one])

private lemma affinePerturb_c2_holder {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {δ K₂ K_δ : ℝ} (hδ₀ : 0 ≤ δ) (hδ₁ : δ ≤ 1) (hK₂ : 0 ≤ K₂) (hK_δ : 0 ≤ K_δ)
    {R : E → E} (hR_cd : ContDiff ℝ 2 R) (hR_lip : ∀ w, ‖fderiv ℝ R w‖ ≤ 1 / 2)
    (hR_c2 : ∀ w, ‖fderiv ℝ (fderiv ℝ R) w‖ ≤ K₂)
    (hR_hold : ∀ a b, ‖fderiv ℝ (fderiv ℝ R) a - fderiv ℝ (fderiv ℝ R) b‖ ≤ K_δ * ‖a - b‖ ^ δ)
    (Q : E ≃ₗᵢ[ℝ] E) (z₀ : E) :
    let Φ := fun w ↦ z₀ + Q (w + R w)
    let Φinv := fun x ↦ globalPerturbInv R (Q.symm (x - z₀))
    (∀ w, ‖fderiv ℝ (fderiv ℝ Φ) w‖ ≤ K₂) ∧
    (∀ w₁ w₂, ‖fderiv ℝ (fderiv ℝ Φ) w₁ - fderiv ℝ (fderiv ℝ Φ) w₂‖ ≤ K_δ * ‖w₁ - w₂‖ ^ δ) ∧
    (∀ x, ‖fderiv ℝ (fderiv ℝ Φinv) x‖ ≤ 8 * K₂) ∧
    (∀ x₁ x₂, ‖fderiv ℝ (fderiv ℝ Φinv) x₁ - fderiv ℝ (fderiv ℝ Φinv) x₂‖ ≤
      (12 * K₂ * (8 * K₂ + 4) + 16 * K_δ) * ‖x₁ - x₂‖ ^ δ) := by
  intro Φ Φinv
  have hG_cd : ContDiff ℝ 2 (globalPerturbInv R) := contDiff_two_globalPerturbInv hR_cd hR_lip
  have hQ_le : ‖Q.toLinearIsometry.toContinuousLinearMap‖ ≤ 1 := opNorm_linearIsometryEquiv_le_one Q
  have hQs_le : ‖Q.symm.toLinearIsometry.toContinuousLinearMap‖ ≤ 1 :=
    opNorm_linearIsometryEquiv_le_one Q.symm
  have hid_le : ‖ContinuousLinearMap.id ℝ E‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ by simp
  have hD2Φ_eq : ∀ w, fderiv ℝ (fderiv ℝ Φ) w =
      fderiv ℝ (fderiv ℝ (fun z ↦ Q.toLinearIsometry.toContinuousLinearMap
        (R (ContinuousLinearMap.id ℝ E z)))) w := fun w ↦ by
    have hDΦ : ∀ z, fderiv ℝ Φ z =
        Q.toLinearIsometry.toContinuousLinearMap +
        Q.toLinearIsometry.toContinuousLinearMap.comp (fderiv ℝ R z) := fun z ↦ by
      have hF_fd : HasFDerivAt (fun u ↦ u + R u) (ContinuousLinearMap.id ℝ E + fderiv ℝ R z) z :=
        (hasFDerivAt_id z).fun_add (hR_cd.differentiable (by norm_num) z).hasFDerivAt
      have h0 : HasFDerivAt Φ
          (Q.toLinearIsometry.toContinuousLinearMap.comp
            (ContinuousLinearMap.id ℝ E + fderiv ℝ R z)) z := by
        simpa [Φ, Function.comp_def] using (hasFDerivAt_const z₀ z).fun_add
          (Q.toLinearIsometry.toContinuousLinearMap.hasFDerivAt.comp z hF_fd)
      rw [h0.fderiv, ContinuousLinearMap.comp_add, ContinuousLinearMap.comp_id]
    have h2 : fderiv ℝ (fun z ↦ Q.toLinearIsometry.toContinuousLinearMap
        (R (ContinuousLinearMap.id ℝ E z))) =
        fun z ↦ Q.toLinearIsometry.toContinuousLinearMap.comp (fderiv ℝ R z) := funext fun z ↦ by
      rw [fderiv_clm_comp_clm Q.toLinearIsometry.toContinuousLinearMap (ContinuousLinearMap.id ℝ E)
        hR_cd z, ContinuousLinearMap.comp_id]; rfl
    rw [funext hDΦ, h2]
    have hd : DifferentiableAt ℝ
        (fun z ↦ Q.toLinearIsometry.toContinuousLinearMap.comp (fderiv ℝ R z)) w := by
      have hcd : ContDiff ℝ 1
          (fun z ↦ Q.toLinearIsometry.toContinuousLinearMap.comp (fderiv ℝ R z)) := by
        rw [← h2]
        exact (Q.toLinearIsometry.toContinuousLinearMap.contDiff.comp hR_cd).fderiv_right
          (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)
      exact hcd.differentiable one_ne_zero w
    exact ((hasFDerivAt_const Q.toLinearIsometry.toContinuousLinearMap w).fun_add
      hd.hasFDerivAt).fderiv.trans (zero_add _)
  have hD2Φinv_eq : ∀ x, fderiv ℝ (fderiv ℝ Φinv) x =
      fderiv ℝ (fderiv ℝ (fun z ↦ (ContinuousLinearMap.id ℝ E)
        ((fun u ↦ globalPerturbInv R (u - Q.symm z₀))
          (Q.symm.toLinearIsometry.toContinuousLinearMap z)))) x := fun x ↦ by
    have hfun : Φinv = fun z ↦ (ContinuousLinearMap.id ℝ E)
        ((fun u ↦ globalPerturbInv R (u - Q.symm z₀))
          (Q.symm.toLinearIsometry.toContinuousLinearMap z)) :=
      funext fun z ↦ by simp [Φinv, map_sub]
    rw [hfun]
  have hshift_cd : ContDiff ℝ 2 (fun u ↦ globalPerturbInv R (u - Q.symm z₀)) :=
    hG_cd.comp (contDiff_id.sub contDiff_const)
  have hshift_D2 : ∀ u, fderiv ℝ (fderiv ℝ (fun t ↦ globalPerturbInv R (t - Q.symm z₀))) u =
      fderiv ℝ (fderiv ℝ (globalPerturbInv R)) (u - Q.symm z₀) := fun u ↦ by
    have h1 : fderiv ℝ (fun t ↦ globalPerturbInv R (t - Q.symm z₀)) =
        fun t ↦ fderiv ℝ (globalPerturbInv R) (t - Q.symm z₀) := funext fun t ↦ by
      have hd := (hG_cd.differentiable (by norm_num) (t - Q.symm z₀)).hasFDerivAt
      have hcomp : HasFDerivAt (fun s ↦ globalPerturbInv R (s - Q.symm z₀))
          (fderiv ℝ (globalPerturbInv R) (t - Q.symm z₀)) t := by
        simpa [Function.comp_def] using hd.comp t ((hasFDerivAt_id t).sub_const (Q.symm z₀))
      exact hcomp.fderiv
    rw [h1]
    have hd := ((hG_cd.fderiv_right (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).differentiable
      one_ne_zero (u - Q.symm z₀)).hasFDerivAt
    have hcomp : HasFDerivAt (fun s ↦ fderiv ℝ (globalPerturbInv R) (s - Q.symm z₀))
        (fderiv ℝ (fderiv ℝ (globalPerturbInv R)) (u - Q.symm z₀)) u := by
      simpa [Function.comp_def] using hd.comp u ((hasFDerivAt_id u).sub_const (Q.symm z₀))
    exact hcomp.fderiv
  refine ⟨fun w ↦ ?_, fun w₁ w₂ ↦ ?_, fun x ↦ ?_, fun x₁ x₂ ↦ ?_⟩
  · rw [hD2Φ_eq w]
    exact (norm_fderiv_fderiv_clm_comp_clm_le hQ_le hid_le hR_cd w).trans (hR_c2 w)
  · rw [hD2Φ_eq w₁, hD2Φ_eq w₂]
    exact (norm_fderiv_fderiv_clm_comp_clm_sub_le hQ_le hid_le hR_cd w₁ w₂).trans (hR_hold w₁ w₂)
  · rw [hD2Φinv_eq x]
    refine (norm_fderiv_fderiv_clm_comp_clm_le hid_le hQs_le hshift_cd x).trans ?_
    rw [hshift_D2]
    exact norm_fderiv_fderiv_globalPerturbInv_le hR_cd hR_lip hK₂ hR_c2 _
  · rw [hD2Φinv_eq x₁, hD2Φinv_eq x₂]
    refine (norm_fderiv_fderiv_clm_comp_clm_sub_le hid_le hQs_le hshift_cd x₁ x₂).trans ?_
    rw [hshift_D2, hshift_D2]
    refine (norm_fderiv_fderiv_globalPerturbInv_sub_le hR_cd hR_lip hδ₀ hδ₁ hK₂ hK_δ
      hR_c2 hR_hold _ _).trans_eq ?_
    congr 2
    have hsub : (Q.symm x₁ - Q.symm z₀) - (Q.symm x₂ - Q.symm z₀) = Q.symm (x₁ - x₂) := by
      rw [sub_sub_sub_cancel_right, ← map_sub]
    change ‖(Q.symm x₁ - Q.symm z₀) - (Q.symm x₂ - Q.symm z₀)‖ = ‖x₁ - x₂‖
    rw [hsub, Q.symm.norm_map]

private lemma straightenMap_geom_props {r₀ M : ℝ} {D : GaussGreenBundle n}
    (hopen : IsOpen D.interiorSet) (hbdry : D.boundarySet = frontier D.interiorSet)
    (hn : 0 < n) {C : BoundaryGraphChart n}
    (hr₀ : 0 < r₀) (hM : 0 < M) (h0 : C.profile 0 = 0) (hψ : ContDiff ℝ 2 C.profile)
    (hM₁ : ∀ x, ‖iteratedFDeriv ℝ 1 C.profile x‖ ≤ M)
    (hM₂ : ∀ x, ‖iteratedFDeriv ℝ 2 C.profile x‖ ≤ M)
    (hmatch : C.MatchesCylinder r₀ M D.interiorSet)
    (hnorm : ∀ z' : EuclideanSpace ℝ (Fin (n - 1)), ‖z'‖ < r₀ →
      D.outwardNormal (C.fromCoord (@euclideanSplitJoin n z' (C.profile z'))) =
        chartOutwardNormal C z') :
    let ρ := straightenCutoffRadius n r₀ M
    let ρ₁ := straightenBallRadius n r₀ M
    (∀ w, ‖w‖ < ρ₁ → (straightenMap hn C ρ w ∈ D.interiorSet ↔ 0 < verticalCoord w)) ∧
    (∀ w, ‖w‖ < ρ₁ → (straightenMap hn C ρ w ∈ D.boundarySet ↔ verticalCoord w = 0)) ∧
    (∀ w, ‖w‖ < ρ₁ → (straightenMap hn C ρ w ∈ closure D.interiorSet ↔ 0 ≤ verticalCoord w)) ∧
    (∀ (hn' : 0 < n) (w : EuclideanSpace ℝ (Fin n)), ‖w‖ < ρ₁ → verticalCoord w = 0 →
      ∀ (u : EuclideanSpace ℝ (Fin n) → ℝ), DifferentiableAt ℝ u (straightenMap hn C ρ w) →
        (⟪gradient u (straightenMap hn C ρ w), D.outwardNormal (straightenMap hn C ρ w)⟫_ℝ = 0 ↔
          fderiv ℝ (u ∘ straightenMap hn C ρ) w (verticalBasisVec hn') = 0)) := by
  intro ρ ρ₁
  have h1 := (BoundaryGraphChart.matchesCylinder_iff.mp hmatch).1
  have h2 := (BoundaryGraphChart.matchesCylinder_iff.mp hmatch).2
  have hint_iff : ∀ w, ‖w‖ < ρ₁ →
      (straightenMap hn C ρ w ∈ D.interiorSet ↔ 0 < verticalCoord w) := fun w hw ↦ by
    obtain ⟨hcyl, hlt_iff, _⟩ := straightenMap_sign_matching hn hr₀ hM h0 hψ hM₁ hM₂ hw
    rw [← hlt_iff]
    constructor
    · intro hmem
      have hm : C.toCoord (straightenMap hn C ρ w) ∈
          C.toCoord '' D.interiorSet ∩ boundaryCylinder n r₀ M := ⟨⟨_, hmem, rfl⟩, hcyl⟩
      rw [h1, mem_ofPred_eq] at hm; exact hm.2
    · intro hlt
      have hm : C.toCoord (straightenMap hn C ρ w) ∈
          {y | y ∈ boundaryCylinder n r₀ M ∧ C.profile (tangentialCoord y) < verticalCoord y} :=
        ⟨hcyl, hlt⟩
      rw [← h1, mem_inter_iff, C.mem_image_toCoord, C.fromCoord_toCoord] at hm; exact hm.1
  have hbdry_iff : ∀ w, ‖w‖ < ρ₁ →
      (straightenMap hn C ρ w ∈ D.boundarySet ↔ verticalCoord w = 0) := fun w hw ↦ by
    obtain ⟨hcyl, _, heq_iff⟩ := straightenMap_sign_matching hn hr₀ hM h0 hψ hM₁ hM₂ hw
    rw [hbdry, ← heq_iff]
    constructor
    · intro hmem
      have hm : C.toCoord (straightenMap hn C ρ w) ∈
          C.toCoord '' frontier D.interiorSet ∩ boundaryCylinder n r₀ M := ⟨⟨_, hmem, rfl⟩, hcyl⟩
      rw [h2, mem_ofPred_eq] at hm; exact hm.2
    · intro heq
      have hm : C.toCoord (straightenMap hn C ρ w) ∈
          {y | y ∈ boundaryCylinder n r₀ M ∧ verticalCoord y = C.profile (tangentialCoord y)} :=
        ⟨hcyl, heq⟩
      rw [← h2, mem_inter_iff, C.mem_image_toCoord, C.fromCoord_toCoord] at hm; exact hm.1
  refine ⟨hint_iff, hbdry_iff, fun w hw ↦ ?_, fun hn' w hw hw0 u hu ↦ ?_⟩
  · have hcl : closure D.interiorSet = D.interiorSet ∪ D.boundarySet := by
      rw [hbdry, frontier, hopen.interior_eq,
        union_sdiff_cancel subset_closure]
    rw [hcl, mem_union, hint_iff w hw, hbdry_iff w hw, le_iff_lt_or_eq, eq_comm]
  · have hΦ_cd : ContDiff ℝ 2 (straightenMap hn C ρ) := by
      let hQ := (detiltOrthogonal hn (gradient C.profile 0)).trans C.rotation.symm
      have heq : straightenMap hn C ρ =
          fun z ↦ C.center + hQ (z + straightenPerturb hn C ρ z) :=
        funext fun z ↦ by
          simp [straightenMap, hQ, BoundaryGraphChart.fromCoord_apply,
            LinearIsometryEquiv.trans_apply]
      rw [heq]
      exact contDiff_const.add (hQ.toLinearIsometry.toContinuousLinearMap.contDiff.comp
        (contDiff_id.add (contDiff_two_straightenPerturb hn ρ hψ)))
    have hcomp := (hu.hasFDerivAt.comp w (hΦ_cd.differentiable (by norm_num) w).hasFDerivAt).fderiv
    have hderiv := fderiv_straightenMap_verticalBasisVec hn hr₀ hM hψ hnorm hw hw0
    have hc_ne : -(Real.sqrt (1 + ‖gradient C.profile
        (detiltTanInv (gradient C.profile 0) (tangentialCoord w))‖ ^ 2) /
        detiltFactor (gradient C.profile 0)) ≠ 0 := by
      have h1' : 0 < Real.sqrt (1 + ‖gradient C.profile
          (detiltTanInv (gradient C.profile 0) (tangentialCoord w))‖ ^ 2) :=
        Real.sqrt_pos.mpr (by positivity)
      have h2' : 0 < detiltFactor (gradient C.profile 0) := detiltFactor_pos _
      exact neg_ne_zero.mpr (div_pos h1' h2').ne'
    rw [inner_gradient_eq_fderiv, hcomp, ContinuousLinearMap.comp_apply, hderiv, map_smul,
      smul_eq_mul, mul_eq_zero]
    simp [hc_ne, ρ]

/-- Every (possibly unbounded) open domain in $\mathbb{R}^n$ ($n \ge 1$) with uniformly
$C^{2,\delta}$ boundary and geometric outward normal matching `chartOutwardNormal` admits a
uniform family of global normal-preserving $C^{2,\delta}$ boundary straightening charts. -/
theorem exists_uniform_straightened_charts_of_boundary {δ r₀ M : ℝ} {D : GaussGreenBundle n}
    (hδpos : 0 < δ) (hck : HasCkHolderBoundary 2 δ r₀ M D.interiorSet)
    (hbdry : D.boundarySet = frontier D.interiorSet)
    (hnorm : ∀ C : BoundaryGraphChart n, C.center ∈ frontier D.interiorSet →
      C.profile 0 = 0 → ContDiff ℝ 2 C.profile →
      (∀ x, ‖iteratedFDeriv ℝ 1 C.profile x‖ ≤ M) →
      C.MatchesCylinder r₀ M D.interiorSet →
      ∀ z' : EuclideanSpace ℝ (Fin (n - 1)), ‖z'‖ < r₀ →
        D.outwardNormal (C.fromCoord (@euclideanSplitJoin n z' (C.profile z'))) =
          chartOutwardNormal C z') :
    ∃ ρ₁ K₂ K_δ K₂_inv K_δ_inv : ℝ,
      0 < ρ₁ ∧ 0 ≤ K₂ ∧ 0 ≤ K_δ ∧ 0 ≤ K₂_inv ∧ 0 ≤ K_δ_inv ∧
      ∀ z₀ ∈ D.boundarySet,
        Nonempty (StraightenedBoundaryChart δ D ρ₁ K₂ K_δ K₂_inv K_δ_inv z₀) := by
  obtain ⟨hn, _, hδ₀, hδ₁, hr₀, hM, hopen, hcharts⟩ := hasCkHolderBoundary_iff.mp hck
  set ρ := straightenCutoffRadius n r₀ M
  set ρ₁ := straightenBallRadius n r₀ M
  have hρ : 0 < ρ := straightenCutoffRadius_pos n hr₀ hM
  have hρ₁ : 0 < ρ₁ := straightenBallRadius_pos n hr₀ hM
  have hL_nn := normalExtKernelL1_nonneg (n - 1)
  have hB_ge := one_le_radialBumpConst (n - 1)
  set K₂ := (2 * normalExtKernelL1 (n - 1) + 1) * ((3 * radialBumpConst (n - 1) + 1) * M)
  set K_δ := ((2 : ℝ) ^ (1 + δ) * normalExtKernelL1 (n - 1) + 1) *
    ((15 * radialBumpConst (n - 1) + 3) * M * ρ⁻¹)
  set K₂_inv := 8 * K₂
  set K_δ_inv := 12 * K₂ * (8 * K₂ + 4) + 16 * K_δ
  have hK₂ : 0 ≤ K₂ := by positivity
  have hK_δ : 0 ≤ K_δ := by positivity
  refine ⟨ρ₁, K₂, K_δ, K₂_inv, K_δ_inv, hρ₁, hK₂, hK_δ, by positivity, by positivity,
    fun z₀ hz₀ ↦ ?_⟩
  have hz₀_fr : z₀ ∈ frontier D.interiorSet := by rwa [← hbdry]
  obtain ⟨C, hcent, h0, hψ, hbd, hhold, hmatch⟩ := hcharts z₀ hz₀_fr
  have hM₁ : ∀ x, ‖iteratedFDeriv ℝ 1 C.profile x‖ ≤ M := fun x ↦ hbd 1 (by norm_num) x
  have hM₂ : ∀ x, ‖iteratedFDeriv ℝ 2 C.profile x‖ ≤ M := fun x ↦ hbd 2 le_rfl x
  have hM_hold : ∀ a b, ‖iteratedFDeriv ℝ 2 C.profile a - iteratedFDeriv ℝ 2 C.profile b‖ ≤
      M * ‖a - b‖ ^ δ := hhold hδpos
  let R := straightenPerturb hn C ρ
  let Q := (detiltOrthogonal hn (gradient C.profile 0)).trans C.rotation.symm
  have hR_cd : ContDiff ℝ 2 R := contDiff_two_straightenPerturb hn ρ hψ
  have hR_lip : ∀ w, ‖fderiv ℝ R w‖ ≤ 1 / 2 := norm_fderiv_straightenPerturb_le hn hr₀ hM h0 hψ hM₂
  have hR_c2 : ∀ w, ‖fderiv ℝ (fderiv ℝ R) w‖ ≤ K₂ :=
    norm_fderiv_fderiv_straightenPerturb_le hn hr₀ hM h0 hψ hM₂
  have hR_hold : ∀ a b, ‖fderiv ℝ (fderiv ℝ R) a - fderiv ℝ (fderiv ℝ R) b‖ ≤
      K_δ * ‖a - b‖ ^ δ :=
    norm_fderiv_fderiv_straightenPerturb_sub_le hn hδ₀ hδ₁ hr₀ hM h0 hψ hM₂ hM_hold
  have hR0 : R 0 = 0 := straightenPerturb_zero hn ρ h0
  have hDR0 : fderiv ℝ R 0 = 0 := fderiv_straightenPerturb_zero hn ρ h0 hψ
  have hΦ_eq : straightenMap hn C ρ = fun w ↦ z₀ + Q (w + R w) :=
    funext fun w ↦ by
      simp [straightenMap, Q, R, BoundaryGraphChart.fromCoord_apply, hcent,
        LinearIsometryEquiv.trans_apply]
  have hΦinv_eq : straightenInv hn C ρ = fun x ↦ globalPerturbInv R (Q.symm (x - z₀)) :=
    funext fun x ↦ by
      simp [straightenInv, Q, R, BoundaryGraphChart.toCoord_apply, hcent,
        LinearIsometryEquiv.trans_apply]
  obtain ⟨hri, hli, hm0, hic, hcdF, hcdI, hDF0, hDIz⟩ :=
    affinePerturb_diffeo_basic hR_cd hR_lip hR0 hDR0 Q z₀
  obtain ⟨hlipF, hlipI, hDF, hDI⟩ := affinePerturb_lip_c1 hR_cd hR_lip Q z₀
  obtain ⟨hD2F, hH2F, hD2I, hH2I⟩ :=
    affinePerturb_c2_holder hδ₀ hδ₁ hK₂ hK_δ hR_cd hR_lip hR_c2 hR_hold Q z₀
  obtain ⟨hint, hbdry', hcl, hneum⟩ :=
    straightenMap_geom_props hopen hbdry hn hr₀ hM h0 hψ hM₁ hM₂ hmatch
      (hnorm C (hcent.symm ▸ hz₀_fr) h0 hψ hM₁ hmatch)
  rw [← hΦ_eq] at hri hli hm0 hcdF hDF0 hlipF hDF hD2F hH2F
  rw [← hΦinv_eq] at hri hli hic hcdI hDIz hlipI hDI hD2I hH2I
  exact ⟨{
    toFun := straightenMap hn C ρ
    invFun := straightenInv hn C ρ
    derivAtZero := Q
    right_inv := hri
    left_inv := hli
    map_zero := hm0
    inv_center := hic
    contDiff_toFun := hcdF
    contDiff_invFun := hcdI
    fderiv_toFun_zero := hDF0
    fderiv_invFun_center := hDIz
    lip_toFun := hlipF
    lip_invFun := hlipI
    norm_fderiv_toFun := hDF
    norm_fderiv_invFun := hDI
    norm_fderiv2_toFun := hD2F
    hold_fderiv2_toFun := hH2F
    norm_fderiv2_invFun := hD2I
    hold_fderiv2_invFun := hH2I
    mem_interior_iff := hint
    mem_boundary_iff := hbdry'
    mem_closure_iff := hcl
    neumann_iff := hneum
  }⟩

/-- Every smooth $C^{2,\delta}$ Neumann domain admits a uniform family of global normal-preserving
$C^{2,\delta}$ boundary straightening charts with constants independent of $z_0 \in \partial\Omega$.
-/
theorem exists_uniform_straightened_charts {δ : ℝ} {D : GaussGreenBundle n}
    (hD : IsSmoothNeumannDomain δ D) :
    ∃ ρ₁ K₂ K_δ K₂_inv K_δ_inv : ℝ,
      0 < ρ₁ ∧ 0 ≤ K₂ ∧ 0 ≤ K_δ ∧ 0 ≤ K₂_inv ∧ 0 ≤ K_δ_inv ∧
      ∀ z₀ ∈ D.boundarySet,
        Nonempty (StraightenedBoundaryChart δ D ρ₁ K₂ K_δ K₂_inv K_δ_inv z₀) := by
  obtain ⟨r₀, M, hck⟩ := hD.hasCkHolderBoundary
  obtain ⟨_, _, _, _, hr₀, hM, _, _⟩ := hasCkHolderBoundary_iff.mp hck
  refine exists_uniform_straightened_charts_of_boundary hD.theta_pos hck hD.boundarySet_eq
    fun C _ h0 hψ hM₁ hmatch z' hz' ↦ ?_
  have hLip : ∀ a b, |C.profile a - C.profile b| ≤ M * ‖a - b‖ := fun a b ↦ by
    have hd : ∀ x ∈ (univ : Set (EuclideanSpace ℝ (Fin (n - 1)))),
        DifferentiableAt ℝ C.profile x := fun x _ ↦ hψ.differentiable (by norm_num) x
    have hbd : ∀ x ∈ (univ : Set (EuclideanSpace ℝ (Fin (n - 1)))),
        ‖fderiv ℝ C.profile x‖ ≤ M := fun x _ ↦ by
      rw [← norm_iteratedFDeriv_one]; exact hM₁ x
    simpa [Real.norm_eq_abs] using convex_univ.norm_image_sub_le_of_norm_fderiv_le hd hbd
      (mem_univ b) (mem_univ a)
  exact hD.outwardNormal_eq_chartOutwardNormal hr₀ hM h0 hψ hLip hmatch hz'

end StraightenDiffeo

end TauCeti.PDE
