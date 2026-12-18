module

public import Mathlib.Analysis.InnerProductSpace.Harmonic.Basic
public import Mathlib.Geometry.Euclidean.Inversion.Basic

import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Analysis.InnerProductSpace.Dual
import TauCeti.Analysis.InnerProductSpace.Harmonic.Decay
import TauCeti.Analysis.InnerProductSpace.Harmonic.Deriv
import TauCeti.Analysis.InnerProductSpace.NormPow
import TauCeti.Analysis.PDE.Harnack.PoissonKernel
import TauCeti.Geometry.Euclidean.Inversion

/-!
# The Kelvin Transform, Conformal Laplacian Covariance, and Harmonic Liouville Rigidity

In dimension $n = \dim_{\mathbb{R}} E$, precomposing a function $u : E \to F$ with unit-sphere
inversion $\iota(x) = \|x\|^{-2} x$ does not commute with the Euclidean Laplacian when $n \neq 2$:
conformal rescaling stretches metric lengths by $\|x\|^{-2}$ while the trace of the Hessian
acquires a first-order radial drift proportional to $n - 2$. Multiplying by the Newtonian factor
$\|x\|^{2 - n}$ produces the **Kelvin transform**
$\mathcal{K}[u](x) = \|x\|^{2 - n} \bullet u(\iota(x)) \quad (x \neq 0),
  \qquad \mathcal{K}[u](0) = 0,$
whose first-order gradient cross-term cancels the Laplacian drift of $\iota$ identically across
every finite dimension. Consequently $\Delta(\mathcal{K}[u])(x) = \|x\|^{-(n + 2)} \bullet
(\Delta u)(\iota(x))$ for every Banach-valued $C^2$ map near $\iota(x)$, turning exterior harmonic
problems on $\{y \in E : R < \|y\|\}$ into punctured interior harmonic problems on
$B(0, R^{-1}) \setminus \{0\}$.

Alongside conformal inversion, this module develops the multi-dimensional harmonic Liouville,
Picard, and linear-growth rigidity theorems on finite-dimensional real inner product spaces:
1. **Sublinear Banach-valued Liouville theorem**: every entire harmonic map $u : E \to F$ into a
   complete real normed space satisfying $\|u(x)\| = o(\|x\|)$ as $\|x\| \to \infty$ (and in
   particular every bounded entire harmonic map) is constant;
2. **One-sided real-valued harmonic Liouville / Picard theorem**: every entire real-valued harmonic
   function bounded below or bounded above on $E$ is constant, proved by passing the sharp
   Poisson-kernel Harnack inequality on $\overline{B(0, \|x\|)} \subset B(0, R)$ to the limit
   $R \to \infty$;
3. **Affine harmonic classification under linear growth**: every entire normed-space-valued
   harmonic map
   satisfying $\|u(x)\| \le A + B \|x\|$ on $E$ equals its first-order Taylor affine map
   $x \mapsto u(0) + Du(0)(x)$.

## Main declarations

* `InnerProductSpace.kelvinTransform`: unit-sphere Kelvin transform of a map $u : E \to F$, defined
  by $\|x\|^{2 - \dim_{\mathbb{R}} E} \bullet u(\iota(x))$ for $x \neq 0$ and $0$ at the origin.
* `InnerProductSpace.kelvinTransform_def`, `InnerProductSpace.kelvinTransform_zero`,
  `InnerProductSpace.kelvinTransform_of_ne_zero`,
  `InnerProductSpace.kelvinTransform_eq_smul_inv_norm_sq`: evaluation and radial inversion formulas.
* `InnerProductSpace.kelvinTransform_add`, `InnerProductSpace.kelvinTransform_sub`,
  `InnerProductSpace.kelvinTransform_neg`, `InnerProductSpace.kelvinTransform_smul`,
  `InnerProductSpace.kelvinTransform_comp_CLM`,
  `InnerProductSpace.kelvinTransform_of_norm_eq_one`,
  `InnerProductSpace.eqOn_kelvinTransform_sphere`: algebraic linearity, continuous linear map
  commutation, and fixed boundary values on the unit sphere.
* `InnerProductSpace.kelvinTransform_kelvinTransform_of_ne_zero`,
  `InnerProductSpace.eqOn_kelvinTransform_kelvinTransform_compl_zero`,
  `InnerProductSpace.kelvinTransform_const_of_ne_zero`,
  `InnerProductSpace.kelvinTransform_norm_rpow_two_sub_finrank_smul_of_ne_zero`,
  `InnerProductSpace.kelvinTransform_comp_linearIsometryEquiv`: involutivity on $E \setminus \{0\}$,
  constant-to-Newtonian-power duality, and orthogonal equivariance.
* `InnerProductSpace.ContDiffAt.kelvinTransform`,
  `InnerProductSpace.ContDiffAt.laplacian_kelvinTransform`: smoothness preservation and the exact
  conformal Laplacian identity $\Delta(\mathcal{K}[u])(x) = \|x\|^{-(n + 2)} \bullet
  (\Delta u)(\iota(x))$ away from the origin.
* `InnerProductSpace.harmonicAt_kelvinTransform_iff`,
  `InnerProductSpace.harmonicOnNhd_kelvinTransform_iff_image`,
  `InnerProductSpace.harmonicOnNhd_exterior_iff_kelvinTransform_punctured_ball`: pointwise,
  punctured-set, and exterior-to-punctured-ball harmonicity equivalences.
* `InnerProductSpace.exists_nonconst_harmonicOnNhd_kelvinTransform_compl_zero`,
  `InnerProductSpace.exists_contDiff_not_harmonicAt_and_not_harmonicAt_kelvinTransform`:
  three-dimensional positive and negative non-vacuity witnesses for punctured harmonicity and the
  Kelvin transform.
* `InnerProductSpace.HarmonicOnNhd.eq_of_forall_pos_exists_norm_le_mul_norm`,
  `InnerProductSpace.HarmonicOnNhd.eq_of_isLittleO_norm`,
  `InnerProductSpace.HarmonicOnNhd.eq_of_norm_le_const`,
  `InnerProductSpace.HarmonicOnNhd.eq_of_isBounded_range`: sublinear and bounded Banach-valued
  harmonic Liouville theorems.
* `InnerProductSpace.HarmonicOnNhd.eq_of_bddBelow`,
  `InnerProductSpace.HarmonicOnNhd.eq_of_bddAbove`: one-sided real-valued harmonic Liouville /
  Picard theorems.
* `InnerProductSpace.HarmonicOnNhd.eq_add_fderiv_zero_of_norm_le_add_mul`: affine
  classification of entire normed-space-valued harmonic maps of at most linear growth.

## Source correspondence

* `subsec:harmonic-kelvin-liouville` — module overview, conformal Laplacian scaling, and global
  harmonic rigidity on finite-dimensional real inner product spaces.
* `def:harmonic-kelvin-transform` — `InnerProductSpace.kelvinTransform`,
  `InnerProductSpace.kelvinTransform_def`, `InnerProductSpace.kelvinTransform_zero`,
  `InnerProductSpace.kelvinTransform_of_ne_zero`,
  `InnerProductSpace.kelvinTransform_eq_smul_inv_norm_sq`.
* `prop:harmonic-kelvin-symmetries` — `InnerProductSpace.kelvinTransform_add`,
  `InnerProductSpace.kelvinTransform_sub`, `InnerProductSpace.kelvinTransform_neg`,
  `InnerProductSpace.kelvinTransform_smul`, `InnerProductSpace.kelvinTransform_zero_fun`,
  `InnerProductSpace.kelvinTransform_comp_CLM`, `InnerProductSpace.kelvinTransform_of_norm_eq_one`,
  `InnerProductSpace.eqOn_kelvinTransform_sphere`,
  `InnerProductSpace.kelvinTransform_kelvinTransform_of_ne_zero`,
  `InnerProductSpace.eqOn_kelvinTransform_kelvinTransform_compl_zero`,
  `InnerProductSpace.kelvinTransform_const_of_ne_zero`,
  `InnerProductSpace.kelvinTransform_norm_rpow_two_sub_finrank_smul_of_ne_zero`,
  `InnerProductSpace.kelvinTransform_comp_linearIsometryEquiv`.
* `thm:harmonic-kelvin-laplacian` — `InnerProductSpace.ContDiffAt.kelvinTransform`,
  `InnerProductSpace.ContDiffAt.laplacian_kelvinTransform`,
  `InnerProductSpace.harmonicAt_kelvinTransform_iff`,
  `InnerProductSpace.harmonicOnNhd_kelvinTransform_iff_image`,
  `InnerProductSpace.harmonicOnNhd_exterior_iff_kelvinTransform_punctured_ball`,
  `InnerProductSpace.exists_nonconst_harmonicOnNhd_kelvinTransform_compl_zero`,
  `InnerProductSpace.exists_contDiff_not_harmonicAt_and_not_harmonicAt_kelvinTransform`.
* `thm:harmonic-liouville-rigidity` —
  `InnerProductSpace.HarmonicOnNhd.eq_of_forall_pos_exists_norm_le_mul_norm`,
  `InnerProductSpace.HarmonicOnNhd.eq_of_isLittleO_norm`,
  `InnerProductSpace.HarmonicOnNhd.eq_of_norm_le_const`,
  `InnerProductSpace.HarmonicOnNhd.eq_of_isBounded_range`,
  `InnerProductSpace.HarmonicOnNhd.eq_of_bddBelow`,
  `InnerProductSpace.HarmonicOnNhd.eq_of_bddAbove`,
  `InnerProductSpace.HarmonicOnNhd.eq_add_fderiv_zero_of_norm_le_add_mul`.
-/

public section

noncomputable section

open Asymptotics EuclideanGeometry Filter Laplacian Metric Set
open scoped ContDiff Gradient RealInnerProductSpace Topology

namespace InnerProductSpace

/-! ### 1. Definition and Evaluation API of the Unit-Sphere Kelvin Transform -/

section KelvinDefs

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- The **unit-sphere Kelvin transform** $\mathcal{K}[u] : E \to F$ of a map $u : E \to F$ on a
real inner product space $E$, sending $0$ to $0$ and $x \neq 0$ to
$\|x\|^{2 - \mathrm{finrank}_{\mathbb{R}} E} \bullet u(\iota(x))$, where
$\iota = \mathrm{inversion}(0, 1)$ is inversion in the unit sphere centered at the origin. -/
def kelvinTransform (u : E → F) (x : E) : F :=
  if ‖x‖ = 0 then 0
  else ‖x‖ ^ (2 - (Module.finrank ℝ E : ℝ)) • u (inversion (0 : E) 1 x)

/-- Explicit defining formula for `kelvinTransform`. -/
theorem kelvinTransform_def (u : E → F) (x : E) :
    kelvinTransform u x =
      if ‖x‖ = 0 then 0
      else ‖x‖ ^ (2 - (Module.finrank ℝ E : ℝ)) • u (inversion (0 : E) 1 x) := by
  rw [kelvinTransform]

/-- By convention, the Kelvin transform vanishes at the origin. -/
@[simp, grind =]
theorem kelvinTransform_zero (u : E → F) : kelvinTransform u (0 : E) = 0 := by
  simp [kelvinTransform]

/-- Away from the origin, the Kelvin transform evaluates to
$\|x\|^{2 - \dim_{\mathbb{R}} E} \bullet u(\mathrm{inversion}(0, 1)(x))$. -/
theorem kelvinTransform_of_ne_zero (u : E → F) {x : E} (hx : x ≠ 0) :
    kelvinTransform u x =
      ‖x‖ ^ (2 - (Module.finrank ℝ E : ℝ)) • u (inversion (0 : E) 1 x) := by
  simp [kelvinTransform, hx]

/-- Away from the origin, unit-sphere inversion equals `(‖x‖ ^ 2)⁻¹ • x`, giving the explicit
coordinate-free radial formula for `kelvinTransform`. -/
theorem kelvinTransform_eq_smul_inv_norm_sq (u : E → F) {x : E} (hx : x ≠ 0) :
    kelvinTransform u x =
      ‖x‖ ^ (2 - (Module.finrank ℝ E : ℝ)) • u ((‖x‖ ^ 2)⁻¹ • x) := by
  rw [kelvinTransform_of_ne_zero u hx]
  congr 2
  simp [inversion, dist_zero_right, inv_pow]

/-- Two functions agreeing in a neighborhood of $\mathrm{inversion}(0, 1)(x)$ ($x \neq 0$) have
Kelvin transforms agreeing in a neighborhood of $x$. -/
theorem kelvinTransform_eventuallyEq_of_ne_zero {u v : E → F} {x : E} (hx : x ≠ 0)
    (huv : u =ᶠ[𝓝 (inversion (0 : E) 1 x)] v) :
    kelvinTransform u =ᶠ[𝓝 x] kelvinTransform v := by
  have hcont : ContinuousAt (inversion (0 : E) 1) x :=
    continuousAt_const.inversion continuousAt_const continuousAt_id hx
  filter_upwards [eventually_ne_nhds hx, hcont.eventually huv] with y hy hy_eq
  rw [kelvinTransform_of_ne_zero u hy, kelvinTransform_of_ne_zero v hy, hy_eq]

/-! ### 2. Algebraic, Involutive, Radial, and Isometric Symmetries -/

/-- Pointwise additivity of the Kelvin transform: $\mathcal{K}[u + v] = \mathcal{K}[u] +
\mathcal{K}[v]$. -/
@[simp, grind =]
theorem kelvinTransform_add (u v : E → F) :
    kelvinTransform (u + v) = kelvinTransform u + kelvinTransform v := by
  ext x
  by_cases hx : x = 0
  · subst hx; simp
  · simp [kelvinTransform_of_ne_zero _ hx, smul_add]

/-- Pointwise negation symmetry of the Kelvin transform: $\mathcal{K}[-u] = -\mathcal{K}[u]$. -/
@[simp, grind =]
theorem kelvinTransform_neg (u : E → F) :
    kelvinTransform (-u) = -kelvinTransform u := by
  ext x
  by_cases hx : x = 0
  · subst hx; simp
  · simp [kelvinTransform_of_ne_zero _ hx]

/-- Pointwise subtractivity of the Kelvin transform: $\mathcal{K}[u - v] = \mathcal{K}[u] -
\mathcal{K}[v]$. -/
@[simp, grind =]
theorem kelvinTransform_sub (u v : E → F) :
    kelvinTransform (u - v) = kelvinTransform u - kelvinTransform v := by
  rw [sub_eq_add_neg, kelvinTransform_add, kelvinTransform_neg, ← sub_eq_add_neg]

/-- Pointwise scalar homogeneity of the Kelvin transform: $\mathcal{K}[c \bullet u] = c \bullet
\mathcal{K}[u]$. -/
@[simp, grind =]
theorem kelvinTransform_smul (c : ℝ) (u : E → F) :
    kelvinTransform (c • u) = c • kelvinTransform u := by
  ext x
  by_cases hx : x = 0
  · subst hx; simp
  · rw [Pi.smul_apply, kelvinTransform_of_ne_zero (c • u) hx, kelvinTransform_of_ne_zero u hx,
      Pi.smul_apply, smul_comm]

/-- The Kelvin transform of the zero function is the zero function. -/
@[simp, grind =]
theorem kelvinTransform_zero_fun :
    kelvinTransform (0 : E → F) = 0 := by
  ext x
  by_cases hx : x = 0
  · subst hx; simp
  · simp [kelvinTransform_of_ne_zero _ hx]

/-- The Kelvin transform commutes with post-composition by any continuous linear map
$L : F \to G$. -/
theorem kelvinTransform_comp_CLM (L : F →L[ℝ] G) (u : E → F) :
    kelvinTransform (L ∘ u) = L ∘ kelvinTransform u := by
  ext x
  by_cases hx : x = 0
  · subst hx; simp
  · simp [kelvinTransform_of_ne_zero _ hx]

/-- Every point on the unit sphere $\|x\| = 1$ is fixed pointwise in value by the Kelvin transform:
$\mathcal{K}[u](x) = u(x)$. -/
theorem kelvinTransform_of_norm_eq_one (u : E → F) {x : E} (hx : ‖x‖ = 1) :
    kelvinTransform u x = u x := by
  have hx0 : x ≠ 0 := norm_ne_zero_iff.mp (by rw [hx]; exact one_ne_zero)
  have hmem : x ∈ sphere (0 : E) 1 := by simp [hx]
  rw [kelvinTransform_of_ne_zero u hx0, hx, Real.one_rpow, one_smul, inversion_of_mem_sphere hmem]

/-- The Kelvin transform agrees with the original function on the unit sphere $S(0, 1)$. -/
theorem eqOn_kelvinTransform_sphere (u : E → F) :
    EqOn (kelvinTransform u) u (sphere (0 : E) 1) :=
  fun _ hx ↦ kelvinTransform_of_norm_eq_one u (by simpa using hx)

/-- **Exact involution on $E \setminus \{0\}$**: applying the Kelvin transform twice recovers
$u(x)$ at every nonzero point $x \in E \setminus \{0\}$. -/
theorem kelvinTransform_kelvinTransform_of_ne_zero (u : E → F) {x : E} (hx : x ≠ 0) :
    kelvinTransform (kelvinTransform u) x = u x := by
  set n := (Module.finrank ℝ E : ℝ)
  have hι0 : inversion (0 : E) 1 x ≠ 0 := by simp [hx]
  have hxpos : 0 < ‖x‖ := norm_pos_iff.mpr hx
  rw [kelvinTransform_of_ne_zero _ hx, kelvinTransform_of_ne_zero u hι0, norm_inversion_zero_one,
    inversion_inversion (0 : E) one_ne_zero x, smul_smul, Real.inv_rpow hxpos.le,
    mul_inv_cancel₀ (Real.rpow_pos_of_pos hxpos (2 - n)).ne', one_smul]

/-- Set-level involutivity of `kelvinTransform` on the punctured space $\{0\}^c$. -/
theorem eqOn_kelvinTransform_kelvinTransform_compl_zero (u : E → F) :
    EqOn (kelvinTransform (kelvinTransform u)) u ({0}ᶜ : Set E) :=
  fun _ hx ↦ kelvinTransform_kelvinTransform_of_ne_zero u hx

/-- **Constant-to-Newtonian-power duality (forward direction)**: away from the origin, the Kelvin
transform carries a constant vector $v_0 \in F$ to the fundamental radial power
$x \mapsto \|x\|^{2 - \dim_{\mathbb{R}} E} \bullet v_0$. -/
theorem kelvinTransform_const_of_ne_zero (v₀ : F) {x : E} (hx : x ≠ 0) :
    kelvinTransform (fun _ : E ↦ v₀) x = ‖x‖ ^ (2 - (Module.finrank ℝ E : ℝ)) • v₀ :=
  kelvinTransform_of_ne_zero (fun _ ↦ v₀) hx

/-- **Constant-to-Newtonian-power duality (inverse direction)**: away from the origin, the Kelvin
transform carries $y \mapsto \|y\|^{2 - \dim_{\mathbb{R}} E} \bullet v_0$ back to the constant
value $v_0$. -/
theorem kelvinTransform_norm_rpow_two_sub_finrank_smul_of_ne_zero (v₀ : F) {x : E} (hx : x ≠ 0) :
    kelvinTransform (fun y : E ↦ ‖y‖ ^ (2 - (Module.finrank ℝ E : ℝ)) • v₀) x = v₀ := by
  have heq : kelvinTransform (fun y : E ↦ ‖y‖ ^ (2 - (Module.finrank ℝ E : ℝ)) • v₀) x =
      kelvinTransform (kelvinTransform (fun _ : E ↦ v₀)) x := by
    have hι0 : inversion (0 : E) 1 x ≠ 0 := by simp [hx]
    rw [kelvinTransform_of_ne_zero _ hx, kelvinTransform_of_ne_zero _ hx,
      kelvinTransform_const_of_ne_zero v₀ hι0]
  rw [heq, kelvinTransform_kelvinTransform_of_ne_zero _ hx]

/-- **Orthogonal equivariance**: $\mathcal{K}[u \circ U] = \mathcal{K}[u] \circ U$ for every
linear isometric equivalence $U : E \simeq_{\ell i} E'$ between real inner product spaces. -/
theorem kelvinTransform_comp_linearIsometryEquiv
    {E' : Type*} [NormedAddCommGroup E'] [InnerProductSpace ℝ E']
    (U : E ≃ₗᵢ[ℝ] E') (u : E' → F) :
    kelvinTransform (u ∘ U) = kelvinTransform u ∘ U := by
  ext x
  by_cases hx : x = 0
  · subst hx; simp
  · have hUx : U x ≠ 0 := U.map_ne_zero_iff.mpr hx
    rw [Function.comp_apply, kelvinTransform_of_ne_zero (u ∘ U) hx,
      kelvinTransform_of_ne_zero u hUx, Function.comp_apply, U.norm_map,
      U.toLinearEquiv.finrank_eq, U.map_inversion_zero 1 x]

/-- **Smoothness of the Kelvin transform**: if $u$ is $C^k$ (for any
$k \in \mathbb{N}_\infty^\omega$,
including finite, smooth, or analytic regularity) at $\mathrm{inversion}(0, 1)(x)$ for $x \neq 0$,
then $\mathcal{K}[u]$ is $C^k$ at $x$. -/
theorem ContDiffAt.kelvinTransform {k : ℕ∞ω} {u : E → F} {x : E} (hx : x ≠ 0)
    (hu : ContDiffAt ℝ k u (inversion (0 : E) 1 x)) :
    ContDiffAt ℝ k (InnerProductSpace.kelvinTransform u) x := by
  have hw : ContDiffAt ℝ k (fun y : E ↦ ‖y‖ ^ (2 - (Module.finrank ℝ E : ℝ))) x :=
    (contDiffAt_norm ℝ hx).rpow_const_of_ne (norm_ne_zero_iff.mpr hx)
  have hg : ContDiffAt ℝ k (u ∘ inversion (0 : E) 1) x := hu.comp x (contDiffAt_inversion hx)
  refine (hw.smul hg).congr_of_eventuallyEq ?_
  filter_upwards [eventually_ne_nhds hx] with y hy
  exact kelvinTransform_of_ne_zero u hy

end KelvinDefs

/-! ### 3. Conformal Laplacian Identity and Punctured Harmonicity Equivalence -/

section KelvinLaplacian

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Pointwise Laplacian of unit-sphere inversion away from the origin:
$\Delta(\mathrm{inversion}(0, 1))(x) = 2(2 - \dim_{\mathbb{R}} E)\|x\|^{-4} \bullet x$. -/
private lemma laplacian_inversion_zero_one {x : E} (hx : x ≠ 0) :
    Δ (inversion (0 : E) 1) x =
      (2 * (2 - (Module.finrank ℝ E : ℝ)) * ‖x‖ ^ (-4 : ℝ)) • x := by
  have heq : inversion (0 : E) 1 =ᶠ[𝓝 x] fun y : E ↦ ‖y‖ ^ (-2 : ℝ) • y := by
    filter_upwards [eventually_ne_nhds hx] with y hy
    simp [inversion, dist_zero_right, div_eq_inv_mul, inv_pow, Real.rpow_neg (norm_nonneg y)]
  rw [(laplacian_congr_nhds heq).eq_of_nhds]
  have hf : ContDiffAt ℝ 2 (fun y : E ↦ ‖y‖ ^ (-2 : ℝ)) x :=
    (contDiffAt_norm ℝ hx).rpow_const_of_ne (norm_ne_zero_iff.mpr hx)
  have hg : ContDiffAt ℝ 2 (fun y : E ↦ y) x := contDiffAt_id
  have hΔid : Δ (fun y : E ↦ y) x = 0 := by
    rw [TauCeti.laplacian_eq_traceL,
      show fderiv ℝ (fun y : E ↦ y) = fun _ ↦ ContinuousLinearMap.id ℝ E from
        funext fun _ ↦ fderiv_fun_id]
    simp
  rw [hf.laplacian_fun_smul hg, TauCeti.laplacian_norm_rpow_of_ne (-2) hx, gradient,
    TauCeti.fderiv_norm_rpow_of_ne (-2) hx, map_smul, toDual_symm_innerSL, hΔid, fderiv_fun_id]
  have hrpow : (-2 : ℝ) - 2 = -4 := by norm_num
  rw [hrpow]
  simp only [smul_zero, zero_add, ContinuousLinearMap.id_apply, smul_smul, ← add_smul]
  congr 1
  ring

/-- Pointwise $C^2$ chain rule for the Laplacian of a map precomposed with unit-sphere inversion:
$\Delta(u \circ \iota)(x) = \|x\|^{-4} \bullet (\Delta u)(\iota(x)) +
  2(2 - \dim_{\mathbb{R}} E)\|x\|^{-4} \bullet Du(\iota(x))(x).$ -/
private lemma laplacian_comp_inversion_zero_one {u : E → F} {x : E} (hx : x ≠ 0)
    (hu : ContDiffAt ℝ 2 u (inversion (0 : E) 1 x)) :
    Δ (u ∘ inversion (0 : E) 1) x =
      ‖x‖ ^ (-4 : ℝ) • Δ u (inversion (0 : E) 1 x) +
        (2 * (2 - (Module.finrank ℝ E : ℝ)) * ‖x‖ ^ (-4 : ℝ)) •
          fderiv ℝ u (inversion (0 : E) 1 x) x := by
  set ι := inversion (0 : E) 1
  have hι2 : ContDiffAt ℝ 2 ι x := contDiffAt_inversion hx
  have hg2 : ContDiffAt ℝ 2 (u ∘ ι) x := hu.comp x hι2
  have hg' : DifferentiableAt ℝ (fderiv ℝ (u ∘ ι)) x :=
    (hg2.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hu' : DifferentiableAt ℝ (fderiv ℝ u) (ι x) :=
    (hu.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hι' : DifferentiableAt ℝ (fderiv ℝ ι) x :=
    (hι2.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hιd : DifferentiableAt ℝ ι x := hι2.differentiableAt (by norm_num)
  set b := stdOrthonormalBasis ℝ E
  rw [TauCeti.laplacian_eq_sum_fderiv_fderiv_apply b hg']
  have hterm : ∀ i, fderiv ℝ (fun y ↦ fderiv ℝ (u ∘ ι) y (b i)) x (b i) =
      iteratedFDeriv ℝ 2 u (ι x) ![fderiv ℝ ι x (b i), fderiv ℝ ι x (b i)] +
        fderiv ℝ u (ι x) (iteratedFDeriv ℝ 2 ι x ![b i, b i]) := by
    intro i
    have hfd : (fun y ↦ fderiv ℝ (u ∘ ι) y (b i)) =ᶠ[𝓝 x]
        fun y ↦ fderiv ℝ u (ι y) (fderiv ℝ ι y (b i)) := by
      filter_upwards [(eventually_ne_nhds hx).mono fun y hy ↦
        (contDiffAt_inversion (R := 1) (n := (2 : WithTop ℕ∞)) hy).differentiableAt (by norm_num),
        hι2.continuousAt.eventually (hu.eventually (by simp))] with y hιy huy
      rw [fderiv_comp y (huy.differentiableAt (by norm_num)) hιy, ContinuousLinearMap.comp_apply]
    rw [hfd.fderiv_eq]
    have hd1 : DifferentiableAt ℝ ((fderiv ℝ u) ∘ ι) x := hu'.comp x hιd
    have hd2 : DifferentiableAt ℝ (fun y ↦ fderiv ℝ ι y (b i)) x :=
      hι'.clm_apply (differentiableAt_const (b i))
    rw [show (fun y ↦ fderiv ℝ u (ι y) (fderiv ℝ ι y (b i))) =
      fun y ↦ ((fderiv ℝ u ∘ ι) y) (fderiv ℝ ι y (b i)) from rfl,
      fderiv_clm_apply hd1 hd2, fderiv_comp x hu' hιd,
      fderiv_clm_apply hι' (differentiableAt_const (b i))]
    simp [iteratedFDeriv_two_apply, add_comm]
  simp_rw [hterm, Finset.sum_add_distrib, ← map_sum]
  have h2 : ∑ i, iteratedFDeriv ℝ 2 ι x ![b i, b i] = Δ ι x := by
    rw [congrFun (laplacian_eq_iteratedFDeriv_orthonormalBasis ι b) x]
  rw [h2, laplacian_inversion_zero_one hx, map_smul]
  congr 1
  let R_x := (ℝ ∙ x)ᗮ.reflection
  have hR : ∀ v, fderiv ℝ ι x v = ‖x‖ ^ (-2 : ℝ) • R_x v := by
    intro v
    rw [fderiv_inversion]
    simp [R_x, dist_zero_right, div_eq_inv_mul, inv_pow, Real.rpow_neg (norm_nonneg x)]
  simp_rw [hR]
  have hbilin : ∀ i,
      iteratedFDeriv ℝ 2 u (ι x) ![‖x‖ ^ (-2 : ℝ) • R_x (b i), ‖x‖ ^ (-2 : ℝ) • R_x (b i)] =
        ‖x‖ ^ (-4 : ℝ) • iteratedFDeriv ℝ 2 u (ι x) ![R_x (b i), R_x (b i)] := by
    intro i
    let M := iteratedFDeriv ℝ 2 u (ι x)
    let w : Fin 2 → E := ![R_x (b i), R_x (b i)]
    have hsmul : ![‖x‖ ^ (-2 : ℝ) • R_x (b i), ‖x‖ ^ (-2 : ℝ) • R_x (b i)] =
        fun j ↦ ‖x‖ ^ (-2 : ℝ) • w j := by
      ext j; fin_cases j <;> rfl
    rw [hsmul]
    change M (fun j ↦ ‖x‖ ^ (-2 : ℝ) • w j) = _
    rw [M.map_smul_univ]
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    congr 1
    rw [← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg x)]
    norm_num
  simp_rw [hbilin, ← Finset.smul_sum]
  congr 1
  rw [congrFun (laplacian_eq_iteratedFDeriv_orthonormalBasis u (b.map R_x)) (ι x)]
  simp [OrthonormalBasis.map_apply]

/-- **Exact conformal Laplacian identity for the Kelvin transform**: if $x \neq 0$ and
$u : E \to F$ is $C^2$ at $\mathrm{inversion}(0, 1)(x)$, then
$\Delta\bigl(\mathcal{K}[u]\bigr)(x) =
  \|x\|^{-(\dim_{\mathbb{R}} E + 2)} \bullet (\Delta u)\bigl(\mathrm{inversion}(0, 1)(x)\bigr).$ -/
theorem ContDiffAt.laplacian_kelvinTransform {u : E → F} {x : E} (hx : x ≠ 0)
    (hu : ContDiffAt ℝ 2 u (inversion (0 : E) 1 x)) :
    Δ (InnerProductSpace.kelvinTransform u) x =
      ‖x‖ ^ (-((Module.finrank ℝ E : ℝ) + 2)) • Δ u (inversion (0 : E) 1 x) := by
  set n := (Module.finrank ℝ E : ℝ)
  set ι := inversion (0 : E) 1
  have heq : InnerProductSpace.kelvinTransform u =ᶠ[𝓝 x]
      fun y : E ↦ ‖y‖ ^ (2 - n) • (u ∘ ι) y := by
    filter_upwards [eventually_ne_nhds hx] with y hy
    exact kelvinTransform_of_ne_zero u hy
  rw [(laplacian_congr_nhds heq).eq_of_nhds]
  have hw : ContDiffAt ℝ 2 (fun y : E ↦ ‖y‖ ^ (2 - n)) x :=
    (contDiffAt_norm ℝ hx).rpow_const_of_ne (norm_ne_zero_iff.mpr hx)
  have hg : ContDiffAt ℝ 2 (u ∘ ι) x := hu.comp x (contDiffAt_inversion hx)
  rw [hw.laplacian_fun_smul hg, laplacian_comp_inversion_zero_one hx hu,
    TauCeti.laplacian_norm_rpow_of_ne (2 - n) hx, gradient,
    TauCeti.fderiv_norm_rpow_of_ne (2 - n) hx, map_smul, toDual_symm_innerSL]
  have hΔw : (2 - n) * (2 - n + n - 2) * ‖x‖ ^ (2 - n - 2) = 0 := by ring
  rw [hΔw, zero_smul, add_zero]
  have hgu : fderiv ℝ (u ∘ ι) x = (fderiv ℝ u (ι x)).comp (fderiv ℝ ι x) :=
    fderiv_comp x (hu.differentiableAt (by norm_num))
      ((contDiffAt_inversion (R := 1) (n := (2 : WithTop ℕ∞)) hx).differentiableAt (by norm_num))
  have hιx : fderiv ℝ ι x x = -(‖x‖ ^ (-2 : ℝ) • x) := by
    rw [fderiv_inversion]
    simp [dist_zero_right, div_eq_inv_mul, inv_pow, Real.rpow_neg (norm_nonneg x),
      Submodule.reflection_orthogonalComplement_singleton_eq_neg]
  rw [hgu]
  simp only [ContinuousLinearMap.comp_apply, map_smul, hιx, map_neg, smul_add, smul_smul, smul_neg]
  have hpos : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hr1 : ‖x‖ ^ (2 - n) * ‖x‖ ^ (-4 : ℝ) = ‖x‖ ^ (-(n + 2)) := by
    rw [← Real.rpow_add hpos]; ring_nf
  have hr2 : ‖x‖ ^ (2 - n) * (2 * (2 - n) * ‖x‖ ^ (-4 : ℝ)) = 2 * (2 - n) * ‖x‖ ^ (-(n + 2)) := by
    calc ‖x‖ ^ (2 - n) * (2 * (2 - n) * ‖x‖ ^ (-4 : ℝ))
        = 2 * (2 - n) * (‖x‖ ^ (2 - n) * ‖x‖ ^ (-4 : ℝ)) := by ring
      _ = 2 * (2 - n) * ‖x‖ ^ (-(n + 2)) := by rw [hr1]
  have hr3 : 2 * ((2 - n) * ‖x‖ ^ (2 - n - 2) * ‖x‖ ^ (-2 : ℝ)) =
      2 * (2 - n) * ‖x‖ ^ (-(n + 2)) := by
    have hr' : ‖x‖ ^ (2 - n - 2) * ‖x‖ ^ (-2 : ℝ) = ‖x‖ ^ (-(n + 2)) := by
      rw [← Real.rpow_add hpos]; ring_nf
    calc 2 * ((2 - n) * ‖x‖ ^ (2 - n - 2) * ‖x‖ ^ (-2 : ℝ))
        = 2 * (2 - n) * (‖x‖ ^ (2 - n - 2) * ‖x‖ ^ (-2 : ℝ)) := by ring
      _ = 2 * (2 - n) * ‖x‖ ^ (-(n + 2)) := by rw [hr']
  rw [hr1, hr2, hr3]
  abel

/-- Forward implication of punctured harmonicity: if $u$ is harmonic at
$\mathrm{inversion}(0, 1)(x)$
($x \neq 0$), then $\mathcal{K}[u]$ is harmonic at $x$. -/
theorem HarmonicAt.kelvinTransform {u : E → F} {x : E} (hx : x ≠ 0)
    (hu : HarmonicAt u (inversion (0 : E) 1 x)) :
    HarmonicAt (InnerProductSpace.kelvinTransform u) x := by
  refine ⟨ContDiffAt.kelvinTransform hx hu.1, ?_⟩
  have hcont : ContinuousAt (inversion (0 : E) 1) x :=
    continuousAt_const.inversion continuousAt_const continuousAt_id hx
  filter_upwards [eventually_ne_nhds hx, hcont.eventually (hu.1.eventually (by simp)),
    hcont.eventually hu.2] with y hy huy hΔy
  rw [ContDiffAt.laplacian_kelvinTransform hy huy, hΔy, Pi.zero_apply, smul_zero, Pi.zero_apply]

/-- **Pointwise punctured harmonicity equivalence**: for every $x \neq 0$, the Kelvin transform
$\mathcal{K}[u]$ is harmonic at $x$ if and only if $u$ is harmonic at
$\mathrm{inversion}(0, 1)(x)$. -/
theorem harmonicAt_kelvinTransform_iff {u : E → F} {x : E} (hx : x ≠ 0) :
    HarmonicAt (kelvinTransform u) x ↔ HarmonicAt u (inversion (0 : E) 1 x) := by
  refine ⟨fun hK ↦ ?_, HarmonicAt.kelvinTransform hx⟩
  have hι0 : inversion (0 : E) 1 x ≠ 0 := by simp [hx]
  have hKK : HarmonicAt (kelvinTransform (kelvinTransform u)) (inversion (0 : E) 1 x) := by
    refine HarmonicAt.kelvinTransform hι0 ?_
    rwa [inversion_inversion (0 : E) one_ne_zero x]
  have heq : kelvinTransform (kelvinTransform u) =ᶠ[𝓝 (inversion (0 : E) 1 x)] u := by
    filter_upwards [eventually_ne_nhds hι0] with y hy
    exact kelvinTransform_kelvinTransform_of_ne_zero u hy
  exact (harmonicAt_congr_nhds heq).mp hKK

/-- **Set-level punctured harmonicity equivalence**: for any subset $s \subseteq E \setminus \{0\}$,
$\mathcal{K}[u]$ is harmonic in a neighborhood of $s$ if and only if $u$ is harmonic in a
neighborhood of $\mathrm{inversion}(0, 1)'' s$. -/
theorem harmonicOnNhd_kelvinTransform_iff_image {u : E → F} {s : Set E}
    (hs : s ⊆ ({0}ᶜ : Set E)) :
    HarmonicOnNhd (kelvinTransform u) s ↔ HarmonicOnNhd u (inversion (0 : E) 1 '' s) := by
  constructor
  · rintro hK _ ⟨x, hx, rfl⟩
    exact (harmonicAt_kelvinTransform_iff (hs hx)).mp (hK x hx)
  · intro hu x hx
    exact (harmonicAt_kelvinTransform_iff (hs hx)).mpr (hu _ (mem_image_of_mem _ hx))

/-- **Exterior-to-punctured-ball harmonicity equivalence**: for any radius $R > 0$, a map
$u : E \to F$ is harmonic on the exterior $\{y \in E : R < \|y\|\}$ if and only if its Kelvin
transform $\mathcal{K}[u]$ is harmonic on the punctured ball $B(0, R^{-1}) \setminus \{0\}$. -/
theorem harmonicOnNhd_exterior_iff_kelvinTransform_punctured_ball {u : E → F} {R : ℝ}
    (hR : 0 < R) :
    HarmonicOnNhd u {y : E | R < ‖y‖} ↔
      HarmonicOnNhd (kelvinTransform u) (ball (0 : E) R⁻¹ \ {0}) := by
  have hs : ball (0 : E) R⁻¹ \ {0} ⊆ ({0}ᶜ : Set E) := fun _ hx ↦ hx.2
  rw [harmonicOnNhd_kelvinTransform_iff_image hs]
  suffices himg : inversion (0 : E) 1 '' (ball (0 : E) R⁻¹ \ {0}) = {y : E | R < ‖y‖} by
    rw [himg]
  ext y
  constructor
  · rintro ⟨x, ⟨hx_ball, hx0⟩, rfl⟩
    have hx_norm : ‖x‖ < R⁻¹ := by simpa using hx_ball
    have hRinv : 0 < R⁻¹ := inv_pos.mpr hR
    have hy_norm : (R⁻¹)⁻¹ < ‖inversion (0 : E) 1 x‖ :=
      (inv_lt_norm_inversion_iff hRinv hx0).mpr hx_norm
    simpa using hy_norm
  · intro hy
    have hyR : R < ‖y‖ := hy
    have hy0 : y ≠ 0 := norm_pos_iff.mp (hR.trans hyR)
    refine ⟨inversion (0 : E) 1 y, ⟨?_, by simp [hy0]⟩,
      inversion_inversion (0 : E) one_ne_zero y⟩
    simp only [mem_ball, dist_zero_right]
    exact (norm_inversion_lt_inv_iff hR hy0).mpr hyR

end KelvinLaplacian

/-! ### 4. Non-Vacuity and Separation Witnesses on Three-Dimensional Euclidean Space -/

section Witnesses

/-- **Positive non-vacuity witness on $\mathbb{R}^3$**: the Kelvin transform of the constant
function $1$ on `EuclideanSpace ℝ (Fin 3)` equals $\|x\|^{-1}$ away from the origin, is harmonic on
the punctured space $\{0\}^c$, and is nonconstant. -/
theorem exists_nonconst_harmonicOnNhd_kelvinTransform_compl_zero :
    ∃ u : EuclideanSpace ℝ (Fin 3) → ℝ,
      HarmonicOnNhd (kelvinTransform u) ({0}ᶜ : Set (EuclideanSpace ℝ (Fin 3))) ∧
      ∃ x y : EuclideanSpace ℝ (Fin 3), x ≠ 0 ∧ y ≠ 0 ∧
        kelvinTransform u x ≠ kelvinTransform u y := by
  refine ⟨fun _ ↦ 1, ?_, EuclideanSpace.single 0 1, EuclideanSpace.single 0 2, ?_, ?_, ?_⟩
  · rw [harmonicOnNhd_kelvinTransform_iff_image Subset.rfl]
    exact harmonicOnNhd_const 1
  · intro h0
    have := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 0) h0
    norm_num at this
  · intro h0
    have := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 0) h0
    norm_num at this
  · have he1 : ‖(EuclideanSpace.single 0 (1 : ℝ) : EuclideanSpace ℝ (Fin 3))‖ = 1 := by
      simp [PiLp.norm_single]
    have he2 : ‖(EuclideanSpace.single 0 (2 : ℝ) : EuclideanSpace ℝ (Fin 3))‖ = 2 := by
      simp [PiLp.norm_single]
    have hne2 : (EuclideanSpace.single 0 (2 : ℝ) : EuclideanSpace ℝ (Fin 3)) ≠ 0 :=
      norm_ne_zero_iff.mp (by rw [he2]; norm_num)
    rw [kelvinTransform_of_norm_eq_one _ he1, kelvinTransform_const_of_ne_zero 1 hne2, he2,
      finrank_euclideanSpace_fin]
    norm_num

/-- **Negative separation witness on $\mathbb{R}^3$**: the smooth radial quadratic
$u(x) = \|x\|^2$ on `EuclideanSpace ℝ (Fin 3)` satisfies $\Delta u = 6 \neq 0$ everywhere, so at
every nonzero point $x \in \mathbb{R}^3 \setminus \{0\}$ neither $u$ nor its Kelvin transform
$\mathcal{K}[u]$ is harmonic. -/
theorem exists_contDiff_not_harmonicAt_and_not_harmonicAt_kelvinTransform :
    ∃ u : EuclideanSpace ℝ (Fin 3) → ℝ, ContDiff ℝ ∞ u ∧
      ∀ x : EuclideanSpace ℝ (Fin 3), x ≠ 0 →
        ¬ HarmonicAt u x ∧ ¬ HarmonicAt (kelvinTransform u) x := by
  refine ⟨fun x ↦ ‖x‖ ^ 2, contDiff_norm_sq ℝ, fun x hx ↦ ?_⟩
  have hnot : ∀ z : EuclideanSpace ℝ (Fin 3), ¬ HarmonicAt (fun y ↦ ‖y‖ ^ 2) z := by
    intro z hz
    have h0 : Δ (fun y : EuclideanSpace ℝ (Fin 3) ↦ ‖y‖ ^ 2) z = 0 := hz.2.eq_of_nhds
    rw [TauCeti.laplacian_norm_sq, finrank_euclideanSpace_fin] at h0
    norm_num at h0
  exact ⟨hnot x, fun hK ↦ hnot _ ((harmonicAt_kelvinTransform_iff hx).mp hK)⟩

end Witnesses

/-! ### 5. Multi-Dimensional Harmonic Liouville, Picard, and Sublinear Rigidity -/

section LiouvilleRigidity

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

section BanachValued

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

/-- **Sublinear Banach-valued harmonic Liouville theorem ($\varepsilon$–$R_0$ form)**: if
$u : E \to F$ is harmonic on all of $E$ and for every $\varepsilon > 0$ there exists $R_0 > 0$ such
that $\|u(x)\| \le \varepsilon \|x\|$ whenever $\|x\| \ge R_0$, then $u$ is constant on $E$. -/
theorem HarmonicOnNhd.eq_of_forall_pos_exists_norm_le_mul_norm {u : E → F}
    (hu : HarmonicOnNhd u univ)
    (hsub : ∀ ε > 0, ∃ R₀ > 0, ∀ x : E, R₀ ≤ ‖x‖ → ‖u x‖ ≤ ε * ‖x‖) (x y : E) :
    u x = u y := by
  have hdiff : Differentiable ℝ u := fun z ↦ (hu z (mem_univ z)).1.differentiableAt two_ne_zero
  have hfderiv : ∀ z : E, fderiv ℝ u z = 0 := fun z ↦ by
    rw [← norm_le_zero_iff]
    refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
    rw [zero_add]
    let C : ℝ := 2 ^ Module.finrank ℝ E * (Module.finrank ℝ E : ℝ)
    have hC0 : 0 ≤ C := by positivity
    let ε : ℝ := δ / (6 * (C + 1))
    have hε : 0 < ε := by positivity
    obtain ⟨R₀, hR₀, hR₀_le⟩ := hsub ε hε
    have huc : ContinuousOn (fun w : E ↦ ‖u w‖) (closedBall (0 : E) R₀) :=
      (hu.continuousOn.mono (subset_univ _)).norm
    obtain ⟨M₀, hM₀⟩ := (isCompact_closedBall (0 : E) R₀).bddAbove_image huc
    let M : ℝ := max M₀ 0
    have hM_nn : 0 ≤ M := le_max_right _ _
    have hM_ball : ∀ w : E, ‖w‖ ≤ R₀ → ‖u w‖ ≤ M := fun w hw ↦
      (hM₀ (mem_image_of_mem _ (mem_closedBall_zero_iff.mpr hw))).trans (le_max_left _ _)
    let ρ : ℝ := max (max ‖z‖ R₀ + 1) (2 * (C + 1) * (M + 1) / δ)
    have hρ : 0 < ρ := lt_of_lt_of_le (by positivity) (le_max_left _ _)
    have hbound : ∀ w ∈ ball z (2 * ρ), ‖u w‖ ≤ M + 3 * ε * ρ := by
      intro w hw
      by_cases hwR : R₀ ≤ ‖w‖
      · have hwn : ‖w‖ ≤ 3 * ρ := by
          have hwz : ‖w - z‖ < 2 * ρ := by simpa [mem_ball, dist_eq_norm] using hw
          have hzρ : ‖z‖ ≤ ρ :=
            ((le_max_left ‖z‖ R₀).trans (by linarith)).trans (le_max_left _ _)
          have htri : ‖w‖ ≤ ‖z‖ + ‖w - z‖ := norm_le_insert' w z
          linarith
        have hw_le : ‖u w‖ ≤ ε * (3 * ρ) :=
          (hR₀_le w hwR).trans (mul_le_mul_of_nonneg_left hwn hε.le)
        linarith
      · have hw_le : ‖u w‖ ≤ M := hM_ball w (le_of_not_ge hwR)
        have h3 : 0 ≤ 3 * ε * ρ := by positivity
        linarith
    have hgrad := (hu.mono (subset_univ (ball z (2 * ρ)))).norm_fderiv_le_of_norm_le hbound hρ
    have h1 : C / ρ * M ≤ δ / 2 := by
      have hρ2 : 2 * (C + 1) * (M + 1) / δ ≤ ρ := le_max_right _ _
      rw [div_le_iff₀ hδ] at hρ2
      rw [div_mul_eq_mul_div, div_le_div_iff₀ hρ (by norm_num)]
      nlinarith
    have h2 : C / ρ * (3 * ε * ρ) ≤ δ / 2 := by
      have hcancel : C / ρ * (3 * ε * ρ) = 3 * C * ε := by field_simp
      rw [hcancel]
      dsimp [ε]
      rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith
    have hsplit : C / ρ * (M + 3 * ε * ρ) = C / ρ * M + C / ρ * (3 * ε * ρ) := by ring
    exact hgrad.trans ((le_of_eq hsplit).trans (by linarith))
  exact is_const_of_fderiv_eq_zero hdiff hfderiv x y

/-- **Sublinear Banach-valued harmonic Liouville theorem (`=o[cobounded]` form)**: if
$u : E \to F$ is harmonic on all of $E$ and $u(x) = o(\|x\|)$ along `Bornology.cobounded E`, then
$u$ is constant on $E$. -/
theorem HarmonicOnNhd.eq_of_isLittleO_norm {u : E → F} (hu : HarmonicOnNhd u univ)
    (ho : u =o[Bornology.cobounded E] fun x ↦ ‖x‖) (x y : E) :
    u x = u y := by
  refine hu.eq_of_forall_pos_exists_norm_le_mul_norm (fun ε hε ↦ ?_) x y
  obtain ⟨R, -, hR⟩ := (Filter.hasBasis_cobounded_norm (E := E)).eventually_iff.mp (ho.bound hε)
  refine ⟨max R 1, by positivity, fun z hz ↦ ?_⟩
  simpa [Real.norm_of_nonneg (norm_nonneg z)] using hR ((le_max_left R 1).trans hz)

/-- **Bounded Banach-valued harmonic Liouville theorem (norm bound form)**: if $u : E \to F$ is
harmonic on all of $E$ and uniformly bounded in norm by $M$, then $u$ is constant on $E$. -/
theorem HarmonicOnNhd.eq_of_norm_le_const {u : E → F} (hu : HarmonicOnNhd u univ) {M : ℝ}
    (hM : ∀ x : E, ‖u x‖ ≤ M) (x y : E) :
    u x = u y := by
  refine hu.eq_of_forall_pos_exists_norm_le_mul_norm (fun ε hε ↦ ?_) x y
  refine ⟨max (M / ε) 1, by positivity, fun z hz ↦ ?_⟩
  have hMz : M / ε ≤ ‖z‖ := (le_max_left _ _).trans hz
  exact (hM z).trans ((div_le_iff₀' hε).mp hMz)

/-- **Bounded Banach-valued harmonic Liouville theorem (`Bornology.IsBounded` form)**: every entire
harmonic map $u : E \to F$ with bounded range is constant on $E$. -/
theorem HarmonicOnNhd.eq_of_isBounded_range {u : E → F} (hu : HarmonicOnNhd u univ)
    (hbdd : Bornology.IsBounded (range u)) (x y : E) :
    u x = u y := by
  obtain ⟨M, hM⟩ := hbdd.exists_norm_le
  exact hu.eq_of_norm_le_const (fun z ↦ hM (u z) (mem_range_self z)) x y

end BanachValued

section AffineGrowth

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- **Affine harmonic classification under linear growth**: if $u : E \to F$ is harmonic on all of
$E$ and satisfies $\|u(x)\| \le A + B \|x\|$ for all $x \in E$, then $u$ is affine and equals its
first-order Taylor expansion $u(x) = u(0) + Du(0)(x)$ everywhere on $E$. -/
theorem HarmonicOnNhd.eq_add_fderiv_zero_of_norm_le_add_mul {u : E → F}
    (hu : HarmonicOnNhd u univ) {A B : ℝ}
    (hlin : ∀ x : E, ‖u x‖ ≤ A + B * ‖x‖) (x : E) :
    u x = u 0 + fderiv ℝ u 0 x := by
  let B' : ℝ := max B 0
  have hB' : 0 ≤ B' := le_max_right _ _
  have hlin' : ∀ z : E, ‖u z‖ ≤ A + B' * ‖z‖ := fun z ↦
    (hlin z).trans (add_le_add le_rfl
      (mul_le_mul_of_nonneg_right (le_max_left B 0) (norm_nonneg z)))
  have hdiff : Differentiable ℝ u := fun z ↦ (hu z (mem_univ z)).1.differentiableAt two_ne_zero
  have hfderiv_eq : ∀ z : E, fderiv ℝ u z = fderiv ℝ u 0 := fun z ↦ by
    ext v
    refine (SeparatingDual.eq_iff_forall_dual_eq (R := ℝ)).2 fun ℓ ↦ ?_
    have hℓu_harm : HarmonicOnNhd (ℓ ∘ u) univ := hu.comp_CLM ℓ
    have hdir_harm : HarmonicOnNhd (fun y ↦ fderiv ℝ (ℓ ∘ u) y v) univ :=
      hℓu_harm.fderiv_apply v
    let C : ℝ := 2 ^ Module.finrank ℝ E * (Module.finrank ℝ E : ℝ)
    have hdir_bdd : ∀ y : E, ‖fderiv ℝ (ℓ ∘ u) y v‖ ≤ C * 2 * B' * ‖ℓ‖ * ‖v‖ := fun y ↦ by
      have hseq : ∀ m : ℕ, ‖fderiv ℝ (ℓ ∘ u) y v‖ ≤
          (C * (A + B' * ‖y‖) * ‖ℓ‖ * ‖v‖) * ((m : ℝ) + 1)⁻¹ + C * 2 * B' * ‖ℓ‖ * ‖v‖ :=
        fun m ↦ by
          let ρ : ℝ := (m : ℝ) + 1
          have hρ : 0 < ρ := by positivity
          have hball_bd : ∀ w ∈ ball y (2 * ρ), ‖(ℓ ∘ u) w‖ ≤ ‖ℓ‖ * (A + B' * (‖y‖ + 2 * ρ)) := by
            intro w hw
            have hwy : ‖w - y‖ < 2 * ρ := by simpa [mem_ball, dist_eq_norm] using hw
            have hwn : ‖w‖ ≤ ‖y‖ + 2 * ρ := by linarith [norm_le_insert' w y]
            calc ‖ℓ (u w)‖ ≤ ‖ℓ‖ * ‖u w‖ := ℓ.le_opNorm (u w)
              _ ≤ ‖ℓ‖ * (A + B' * ‖w‖) :=
                mul_le_mul_of_nonneg_left (hlin' w) (norm_nonneg ℓ)
              _ ≤ ‖ℓ‖ * (A + B' * (‖y‖ + 2 * ρ)) := by gcongr
          have hgrad := (hℓu_harm.mono (subset_univ (ball y (2 * ρ)))).norm_fderiv_le_of_norm_le
            hball_bd hρ
          calc ‖fderiv ℝ (ℓ ∘ u) y v‖
              ≤ ‖fderiv ℝ (ℓ ∘ u) y‖ * ‖v‖ := (fderiv ℝ (ℓ ∘ u) y).le_opNorm v
            _ ≤ (C / ρ * (‖ℓ‖ * (A + B' * (‖y‖ + 2 * ρ)))) * ‖v‖ :=
              mul_le_mul_of_nonneg_right hgrad (norm_nonneg v)
            _ = (C * (A + B' * ‖y‖) * ‖ℓ‖ * ‖v‖) * ρ⁻¹ + C * 2 * B' * ‖ℓ‖ * ‖v‖ := by
              dsimp [ρ]; field_simp; ring
      have h0 : Tendsto (fun m : ℕ ↦ (C * (A + B' * ‖y‖) * ‖ℓ‖ * ‖v‖) * ((m : ℝ) + 1)⁻¹)
          atTop (𝓝 0) := by
        have hinv : Tendsto (fun m : ℕ ↦ ((m : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
          tendsto_inv_atTop_zero.comp
            (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (1 : ℝ))))
        simpa using hinv.const_mul (C * (A + B' * ‖y‖) * ‖ℓ‖ * ‖v‖)
      have hlim : Tendsto (fun m : ℕ ↦
          (C * (A + B' * ‖y‖) * ‖ℓ‖ * ‖v‖) * ((m : ℝ) + 1)⁻¹ + C * 2 * B' * ‖ℓ‖ * ‖v‖)
          atTop (𝓝 (C * 2 * B' * ‖ℓ‖ * ‖v‖)) := by
        simpa using h0.add (tendsto_const_nhds (x := C * 2 * B' * ‖ℓ‖ * ‖v‖))
      exact ge_of_tendsto hlim (Eventually.of_forall hseq)
    have hconst := hdir_harm.eq_of_norm_le_const hdir_bdd z 0
    have hd_z : fderiv ℝ (ℓ ∘ u) z = ℓ.comp (fderiv ℝ u z) :=
      (ℓ.hasFDerivAt.comp z (hdiff z).hasFDerivAt).fderiv
    have hd_0 : fderiv ℝ (ℓ ∘ u) 0 = ℓ.comp (fderiv ℝ u 0) :=
      (ℓ.hasFDerivAt.comp 0 (hdiff 0).hasFDerivAt).fderiv
    simpa [hd_z, hd_0] using hconst
  let g : E → F := fun y ↦ u y - fderiv ℝ u 0 y
  have hg_diff : Differentiable ℝ g := hdiff.sub (fderiv ℝ u 0).differentiable
  have hg_fderiv : ∀ y : E, fderiv ℝ g y = 0 := fun y ↦ by
    rw [show g = u - ⇑(fderiv ℝ u 0) from rfl,
      fderiv_sub (hdiff y) (fderiv ℝ u 0).differentiableAt, (fderiv ℝ u 0).fderiv,
      hfderiv_eq y, sub_self]
  have hgx := is_const_of_fderiv_eq_zero hg_diff hg_fderiv x 0
  dsimp [g] at hgx
  simp only [map_zero, sub_zero] at hgx
  exact eq_add_of_sub_eq hgx

end AffineGrowth

/-! ### 6. One-Sided Real-Valued Harmonic Liouville / Picard Theorem -/

section OneSidedReal

/-- **One-sided harmonic Liouville / Picard theorem (lower-bounded `BddBelow` form)**: every
real-valued function $u : E \to \mathbb{R}$ harmonic on all of $E$ whose range is bounded below is
constant on $E$. -/
theorem HarmonicOnNhd.eq_of_bddBelow {u : E → ℝ} (hu : HarmonicOnNhd u univ)
    (hbdd : BddBelow (range u)) (x y : E) :
    u x = u y := by
  obtain ⟨m, hm⟩ := hbdd
  have hv : HarmonicOnNhd (fun z ↦ u z - m) univ := hu.sub (harmonicOnNhd_const m)
  have hv_nn : ∀ z : E, 0 ≤ u z - m := fun z ↦ sub_nonneg.mpr (hm (mem_range_self z))
  suffices h0 : ∀ w : E, u w - m = u 0 - m by linarith [h0 x, h0 y]
  intro w
  let r : ℝ := ‖w‖
  have hr : 0 ≤ r := norm_nonneg w
  have hw_cb : w ∈ closedBall (0 : E) r := by simp [r]
  have h0_cb : (0 : E) ∈ closedBall (0 : E) r := mem_closedBall_self hr
  let n := Module.finrank ℝ E
  have hupper : ∀ᶠ R in atTop, u w - m ≤ ((R + r) / (R - r)) ^ n * (u 0 - m) := by
    filter_upwards [eventually_gt_atTop r] with R hR
    exact (hv.mono (subset_univ (ball 0 R))).le_add_div_sub_pow_mul_of_nonneg
      (fun z _ ↦ hv_nn z) hR hw_cb h0_cb
  have hlower : ∀ᶠ R in atTop, u 0 - m ≤ ((R + r) / (R - r)) ^ n * (u w - m) := by
    filter_upwards [eventually_gt_atTop r] with R hR
    exact (hv.mono (subset_univ (ball 0 R))).le_add_div_sub_pow_mul_of_nonneg
      (fun z _ ↦ hv_nn z) hR h0_cb hw_cb
  have hlim_base : Tendsto (fun R : ℝ ↦ (R + r) / (R - r)) atTop (𝓝 1) := by
    have heq : (fun R : ℝ ↦ (R + r) / (R - r)) =ᶠ[atTop]
        fun R : ℝ ↦ (1 + r * R⁻¹) / (1 - r * R⁻¹) := by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
      field_simp
    refine Tendsto.congr' heq.symm ?_
    have h0' : Tendsto (fun R : ℝ ↦ r * R⁻¹) atTop (𝓝 0) := by
      simpa using tendsto_inv_atTop_zero.const_mul r
    have h11 : Tendsto (fun R : ℝ ↦ (1 + r * R⁻¹) / (1 - r * R⁻¹))
        atTop (𝓝 ((1 + 0) / (1 - 0))) :=
      (tendsto_const_nhds.add h0').div (tendsto_const_nhds.sub h0') (by norm_num)
    simpa using h11
  have hlim_pow : Tendsto (fun R : ℝ ↦ ((R + r) / (R - r)) ^ n) atTop (𝓝 1) := by
    simpa using hlim_base.pow n
  have hle1 : u w - m ≤ u 0 - m := by
    simpa using ge_of_tendsto (hlim_pow.mul_const (u 0 - m)) hupper
  have hle2 : u 0 - m ≤ u w - m := by
    simpa using ge_of_tendsto (hlim_pow.mul_const (u w - m)) hlower
  linarith

/-- **One-sided harmonic Liouville / Picard theorem (upper-bounded `BddAbove` form)**: every
real-valued function $u : E \to \mathbb{R}$ harmonic on all of $E$ whose range is bounded above is
constant on $E$. -/
theorem HarmonicOnNhd.eq_of_bddAbove {u : E → ℝ} (hu : HarmonicOnNhd u univ)
    (hbdd : BddAbove (range u)) (x y : E) :
    u x = u y := by
  obtain ⟨M, hM⟩ := hbdd
  have hbdd' : BddBelow (range (-u)) :=
    ⟨-M, forall_mem_range.mpr fun z ↦ neg_le_neg (hM (mem_range_self z))⟩
  exact neg_inj.mp (hu.neg.eq_of_bddBelow hbdd' x y)

end OneSidedReal

end LiouvilleRigidity

end InnerProductSpace

end
