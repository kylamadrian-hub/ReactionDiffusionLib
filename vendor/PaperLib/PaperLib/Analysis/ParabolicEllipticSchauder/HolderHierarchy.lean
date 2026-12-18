module

public import PaperLib.Analysis.ParabolicEllipticSchauder.NeumannSpaces

import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Spatial and Parabolic Hölder Hierarchy, Slice Estimates, and Smooth Schauder Embeddings

This module establishes exponent monotonicity, component inclusions, time-translation restriction,
and quantitative spatial-slice and temporal-difference estimates for the spatial
$C^\theta(\overline{\Omega})$ / $C^{2,\theta}(\overline{\Omega})$ and anisotropic parabolic
$C^{\delta,\delta/2}(\overline{Q_T})$ / $C^{2+\delta,1+\delta/2}(\overline{Q_T})$ /
$C^{2+\theta,\theta/2}(\overline{Q_T})$ Schauder spaces defined in `NeumannSpaces.lean`, together
with smooth-to-Schauder embeddings on bounded Euclidean domains.

## Main declarations

* `TauCeti.PDE.abs_le_spatialC0Norm_of_lt_top`, `TauCeti.PDE.abs_le_spatialHolderNorm`,
  `TauCeti.PDE.abs_sub_le_spatialHolderNorm`, `TauCeti.PDE.abs_sub_le_of_memSpatialHolder_mono`,
  `TauCeti.PDE.MemSpatialHolder.mono_exponent`, `TauCeti.PDE.MemSpatialC2Holder.memSpatialHolder`,
  `TauCeti.PDE.MemSpatialC2Holder.spatialHolderNorm_le`,
  `TauCeti.PDE.MemSpatialC2Holder.memSpatialHolder_grad`,
  `TauCeti.PDE.MemSpatialC2Holder.spatialHolderNorm_grad_le`,
  `TauCeti.PDE.abs_le_spatialC2HolderNorm`, `TauCeti.PDE.abs_gradient_le_spatialC2HolderNorm`,
  `TauCeti.PDE.MemSpatialC2Holder.memSpatialHolder_secondPartial`,
  `TauCeti.PDE.MemSpatialC2Holder.spatialHolderNorm_secondPartial_le`,
  `TauCeti.PDE.MemSpatialC2Holder.mono_exponent`: pointwise bounds, component inclusions, and
  exponent monotonicity for spatial Hölder and $C^{2,\theta}$ spaces.
* `TauCeti.PDE.abs_le_parabolicHolderNorm`, `TauCeti.PDE.abs_sub_le_parabolicHolderNorm`,
  `TauCeti.PDE.parabolicHolderENorm_zero`, `TauCeti.PDE.parabolicHolderNorm_zero`,
  `TauCeti.PDE.parabolicHolderENorm_le_of_bounds`,
  `TauCeti.PDE.MemParabolicC21Holder.memParabolicHolder`,
  `TauCeti.PDE.MemParabolicC21Holder.memParabolicHolder_grad`,
  `TauCeti.PDE.MemParabolicC21Holder.memParabolicHolder_secondPartial`,
  `TauCeti.PDE.MemParabolicC21Holder.memParabolicHolder_timeDeriv`,
  `TauCeti.PDE.MemParabolicC21Holder.memParabolicInteriorC21Holder`: parabolic Hölder bounds,
  component inclusions, and isometric time-shift restriction.
* `TauCeti.PDE.memSpatialHolder_slice_of_memParabolicHolder`,
  `TauCeti.PDE.spatialHolderNorm_slice_le_of_memParabolicHolder`,
  `TauCeti.PDE.memSpatialHolder_sub_slice_of_memParabolicHolder`,
  `TauCeti.PDE.spatialHolderNorm_sub_slice_le_of_memParabolicHolder`,
  `TauCeti.PDE.memParabolicHolder_of_spatial_and_time_rpow`,
  `TauCeti.PDE.parabolicHolderNorm_le_of_spatial_and_time_rpow`: spatial slice estimates,
  quantitative temporal-difference interpolation, and separate-variable parabolic Hölder criteria.
* `TauCeti.PDE.MemSpatialHolder.of_contDiff`, `TauCeti.PDE.MemSpatialC2Holder.of_contDiff`,
  `TauCeti.PDE.MemParabolicHolder.of_contDiff`, `TauCeti.PDE.MemParabolicC21Holder.of_contDiff`,
  `TauCeti.PDE.MemParametricEllipticC2Holder.of_contDiff`: smooth-to-Schauder embeddings on bounded
  Euclidean domains.
-/

public section

noncomputable section

open Set TauCeti ParabolicSpaceTime
open scoped ENNReal

namespace TauCeti.PDE

/-! ### Spatial Hölder Hierarchy -/

section SpatialHolderHierarchy

variable {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}

/-- Pointwise bound $|f(x)| \le \|f\|_{C^0(\overline{\Omega})}$ for $x \in \overline{\Omega}$
when `spatialC0ENorm Ω f < ⊤`. -/
theorem abs_le_spatialC0Norm_of_lt_top {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : spatialC0ENorm Ω f < ⊤) {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ closure Ω) :
    |f x| ≤ spatialC0Norm Ω f := by
  rw [spatialC0Norm_apply]
  refine (ENNReal.ofReal_le_iff_le_toReal hf.ne).mp ?_
  rw [spatialC0ENorm_apply]; exact le_biSup (fun y ↦ ENNReal.ofReal |f y|) hx

/-- Pointwise bound $|f(x)| \le \|f\|_{C^\theta(\overline{\Omega})}$ for
$f \in C^\theta(\overline{\Omega})$ and $x \in \overline{\Omega}$. -/
theorem abs_le_spatialHolderNorm {θ : ℝ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : MemSpatialHolder θ Ω f) {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ closure Ω) :
    |f x| ≤ spatialHolderNorm θ Ω f := by
  obtain ⟨_, _, _, hlt⟩ := memSpatialHolder_iff.mp hf
  rw [spatialHolderNorm_apply]
  refine (ENNReal.ofReal_le_iff_le_toReal hlt.ne).mp ?_
  rw [spatialHolderENorm_apply, spatialC0ENorm_apply]
  exact (le_biSup (fun y ↦ ENNReal.ofReal |f y|) hx).trans le_self_add

/-- Difference bound $|f(x) - f(y)| \le \|f\|_{C^\theta(\overline{\Omega})} \|x - y\|^\theta$
for $f \in C^\theta(\overline{\Omega})$ and $x, y \in \overline{\Omega}$. -/
theorem abs_sub_le_spatialHolderNorm {θ : ℝ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : MemSpatialHolder θ Ω f) {x y : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ closure Ω) (hy : y ∈ closure Ω) :
    |f x - f y| ≤ spatialHolderNorm θ Ω f * ‖x - y‖ ^ θ := by
  obtain ⟨_, _, _, hlt⟩ := memSpatialHolder_iff.mp hf
  by_cases hxy : y = x
  · subst hxy; rw [sub_self, abs_zero, sub_self, norm_zero, spatialHolderNorm_apply]
    exact mul_nonneg ENNReal.toReal_nonneg (Real.rpow_nonneg le_rfl θ)
  · have h1 := le_biSup (fun y' ↦ ENNReal.ofReal (|f x - f y'| / ‖x - y'‖ ^ θ))
      (s := closure Ω \ {x}) ⟨hy, hxy⟩
    have h2 : ENNReal.ofReal (|f x - f y| / ‖x - y‖ ^ θ) ≤ spatialHolderENorm θ Ω f := by
      rw [spatialHolderENorm_apply]
      exact (h1.trans (le_biSup (fun x' ↦ ⨆ y' ∈ closure Ω \ {x'},
        ENNReal.ofReal (|f x' - f y'| / ‖x' - y'‖ ^ θ)) hx)).trans le_add_self
    have hpos : 0 < ‖x - y‖ ^ θ :=
      Real.rpow_pos_of_pos (norm_sub_pos_iff.mpr (Ne.symm hxy)) θ
    rw [spatialHolderNorm_apply]
    exact (div_le_iff₀ hpos).mp ((ENNReal.ofReal_le_iff_le_toReal hlt.ne).mp h2)

private lemma rpow_le_max_rpow_mul_rpow {d B α β : ℝ} (hd : 0 < d) (hdB : d ≤ B) (hαβ : α ≤ β) :
    d ^ β ≤ max 1 (B ^ (β - α)) * d ^ α := by
  have hpos_α : 0 < d ^ α := Real.rpow_pos_of_pos hd α
  rcases le_or_gt d 1 with hle1 | hgt1
  · exact (Real.rpow_le_rpow_of_exponent_ge hd hle1 hαβ).trans
      ((one_mul _).symm.trans_le (mul_le_mul_of_nonneg_right (le_max_left _ _) hpos_α.le))
  · rw [show d ^ β = d ^ (β - α) * d ^ α by rw [← Real.rpow_add hd, sub_add_cancel]]
    exact mul_le_mul_of_nonneg_right
      ((Real.rpow_le_rpow hd.le hdB (sub_nonneg.mpr hαβ)).trans (le_max_right _ _)) hpos_α.le

/-- Quantitative exponent-lowering difference estimate on $\overline{\Omega} \subseteq
\overline{B(0, R)}$ ($\alpha \le \beta$): for $f \in C^\beta(\overline{\Omega})$ and
$x, y \in \overline{\Omega}$,
$|f(x) - f(y)| \le \|f\|_{C^\beta(\overline{\Omega})} \max(1, (2R)^{\beta - \alpha})
\|x - y\|^\alpha$. -/
theorem abs_sub_le_of_memSpatialHolder_mono {α β R : ℝ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hαβ : α ≤ β) (hΩ_R : ∀ x ∈ closure Ω, ‖x‖ ≤ R) (hf : MemSpatialHolder β Ω f)
    {x y : EuclideanSpace ℝ (Fin n)} (hx : x ∈ closure Ω) (hy : y ∈ closure Ω) :
    |f x - f y| ≤ (spatialHolderNorm β Ω f * max 1 ((2 * R) ^ (β - α))) * ‖x - y‖ ^ α := by
  have hnorm_nn : 0 ≤ spatialHolderNorm β Ω f := by
    rw [spatialHolderNorm_apply]; exact ENNReal.toReal_nonneg
  by_cases hxy : x = y
  · subst hxy; rw [sub_self, abs_zero, sub_self, norm_zero]
    exact mul_nonneg (mul_nonneg hnorm_nn (le_max_of_le_left zero_le_one))
      (Real.rpow_nonneg le_rfl α)
  · have hxy_pos : 0 < ‖x - y‖ := norm_sub_pos_iff.mpr hxy
    have hdiam : ‖x - y‖ ≤ 2 * R := by linarith [norm_sub_le x y, hΩ_R x hx, hΩ_R y hy]
    calc |f x - f y|
      _ ≤ spatialHolderNorm β Ω f * ‖x - y‖ ^ β := abs_sub_le_spatialHolderNorm hf hx hy
      _ ≤ spatialHolderNorm β Ω f * (max 1 ((2 * R) ^ (β - α)) * ‖x - y‖ ^ α) :=
          mul_le_mul_of_nonneg_left (rpow_le_max_rpow_mul_rpow hxy_pos hdiam hαβ) hnorm_nn
      _ = (spatialHolderNorm β Ω f * max 1 ((2 * R) ^ (β - α))) * ‖x - y‖ ^ α := by ring

/-- On any bounded set $\Omega \subseteq \mathbb{R}^n$, spatial Hölder spaces are monotone in
the exponent: if $0 < \delta \le \theta < 1$, then
$C^\theta(\overline{\Omega}) \subseteq C^\delta(\overline{\Omega})$. -/
theorem MemSpatialHolder.mono_exponent {δ θ : ℝ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hδ0 : 0 < δ) (hδθ : δ ≤ θ) (hΩ : Bornology.IsBounded Ω) (hf : MemSpatialHolder θ Ω f) :
    MemSpatialHolder δ Ω f := by
  obtain ⟨_, hθ1, hcont, hlt⟩ := memSpatialHolder_iff.mp hf
  rw [memSpatialHolder_iff]; refine ⟨hδ0, lt_of_le_of_lt hδθ hθ1, hcont, ?_⟩
  rw [spatialHolderENorm_apply] at hlt ⊢
  obtain ⟨R, _, hR⟩ := hΩ.closure.exists_pos_norm_le
  set C := spatialHolderNorm θ Ω f * max 1 ((2 * R) ^ (θ - δ))
  refine ENNReal.add_lt_top.mpr ⟨le_self_add.trans_lt hlt,
    lt_of_le_of_lt (iSup₂_le fun x hx ↦ iSup₂_le fun y hy ↦ ENNReal.ofReal_le_ofReal ?_)
      (ENNReal.ofReal_lt_top (r := C))⟩
  have hpos : 0 < ‖x - y‖ ^ δ :=
    Real.rpow_pos_of_pos (norm_sub_pos_iff.mpr (Ne.symm hy.2)) δ
  exact (div_le_iff₀ hpos).mpr (abs_sub_le_of_memSpatialHolder_mono hδθ hR hf hx hy.1)

private lemma spatialHolderENorm_le_spatialC2HolderENorm (θ : ℝ)
    (v : EuclideanSpace ℝ (Fin n) → ℝ) :
    spatialHolderENorm θ Ω v ≤ spatialC2HolderENorm θ Ω v := by
  rw [spatialC2HolderENorm_apply]; exact le_self_add.trans le_self_add

/-- Every $v \in C^{2,\theta}(\overline{\Omega})$ belongs to $C^\theta(\overline{\Omega})$. -/
theorem MemSpatialC2Holder.memSpatialHolder {θ : ℝ} {v : EuclideanSpace ℝ (Fin n) → ℝ}
    (hv : MemSpatialC2Holder θ Ω v) : MemSpatialHolder θ Ω v := by
  obtain ⟨hθ0, hθ1, hv2, hlt⟩ := memSpatialC2Holder_iff.mp hv
  exact memSpatialHolder_iff.mpr ⟨hθ0, hθ1, hv2.continuous.continuousOn,
    (spatialHolderENorm_le_spatialC2HolderENorm θ v).trans_lt hlt⟩

/-- For every $v \in C^{2,\theta}(\overline{\Omega})$,
$\|v\|_{C^\theta(\overline{\Omega})} \le \|v\|_{C^{2,\theta}(\overline{\Omega})}$. -/
theorem MemSpatialC2Holder.spatialHolderNorm_le {θ : ℝ} {v : EuclideanSpace ℝ (Fin n) → ℝ}
    (hv : MemSpatialC2Holder θ Ω v) :
    spatialHolderNorm θ Ω v ≤ spatialC2HolderNorm θ Ω v := by
  obtain ⟨_, _, _, hlt⟩ := memSpatialC2Holder_iff.mp hv
  rw [spatialHolderNorm_apply, spatialC2HolderNorm_apply]
  exact ENNReal.toReal_mono hlt.ne (spatialHolderENorm_le_spatialC2HolderENorm θ v)

private lemma spatialHolderENorm_grad_le_spatialC2HolderENorm (θ : ℝ)
    (v : EuclideanSpace ℝ (Fin n) → ℝ) (i : Fin n) :
    spatialHolderENorm θ Ω (fun x ↦ gradient v x i) ≤ spatialC2HolderENorm θ Ω v := by
  rw [spatialC2HolderENorm_apply]
  exact ((Finset.single_le_sum (f := fun k ↦ spatialHolderENorm θ Ω (fun x ↦ gradient v x k))
    (fun _ _ ↦ bot_le) (Finset.mem_univ i)).trans le_add_self).trans le_self_add

/-- Every first-order partial $\partial_{x_i} v$ of $v \in C^{2,\theta}(\overline{\Omega})$
belongs to $C^\theta(\overline{\Omega})$. -/
theorem MemSpatialC2Holder.memSpatialHolder_grad {θ : ℝ} {v : EuclideanSpace ℝ (Fin n) → ℝ}
    (hv : MemSpatialC2Holder θ Ω v) (i : Fin n) :
    MemSpatialHolder θ Ω (fun x ↦ gradient v x i) := by
  obtain ⟨hθ0, hθ1, hv2, hlt⟩ := memSpatialC2Holder_iff.mp hv
  have hcont : Continuous (fun x ↦ gradient v x i) :=
    ((EuclideanSpace.proj i : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ).contDiff.comp
      (contDiff_gradient (k := 1) hv2)).continuous
  exact memSpatialHolder_iff.mpr ⟨hθ0, hθ1, hcont.continuousOn,
    (spatialHolderENorm_grad_le_spatialC2HolderENorm θ v i).trans_lt hlt⟩

/-- For every $v \in C^{2,\theta}(\overline{\Omega})$ and index $i$,
$\|\partial_{x_i} v\|_{C^\theta(\overline{\Omega})} \le
\|v\|_{C^{2,\theta}(\overline{\Omega})}$. -/
theorem MemSpatialC2Holder.spatialHolderNorm_grad_le {θ : ℝ} {v : EuclideanSpace ℝ (Fin n) → ℝ}
    (hv : MemSpatialC2Holder θ Ω v) (i : Fin n) :
    spatialHolderNorm θ Ω (fun x ↦ gradient v x i) ≤ spatialC2HolderNorm θ Ω v := by
  obtain ⟨_, _, _, hlt⟩ := memSpatialC2Holder_iff.mp hv
  rw [spatialHolderNorm_apply, spatialC2HolderNorm_apply]
  exact ENNReal.toReal_mono hlt.ne (spatialHolderENorm_grad_le_spatialC2HolderENorm θ v i)

/-- Pointwise bound $|v(x)| \le \|v\|_{C^{2,\theta}(\overline{\Omega})}$ for
$v \in C^{2,\theta}(\overline{\Omega})$ and $x \in \overline{\Omega}$. -/
theorem abs_le_spatialC2HolderNorm {θ : ℝ} {v : EuclideanSpace ℝ (Fin n) → ℝ}
    (hv : MemSpatialC2Holder θ Ω v) {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ closure Ω) :
    |v x| ≤ spatialC2HolderNorm θ Ω v :=
  (abs_le_spatialHolderNorm hv.memSpatialHolder hx).trans hv.spatialHolderNorm_le

/-- Pointwise bound $|\partial_{x_i} v(x)| \le \|v\|_{C^{2,\theta}(\overline{\Omega})}$ for
$v \in C^{2,\theta}(\overline{\Omega})$ and $x \in \overline{\Omega}$. -/
theorem abs_gradient_le_spatialC2HolderNorm {θ : ℝ} {v : EuclideanSpace ℝ (Fin n) → ℝ}
    (hv : MemSpatialC2Holder θ Ω v) (i : Fin n)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ closure Ω) :
    |gradient v x i| ≤ spatialC2HolderNorm θ Ω v :=
  (abs_le_spatialHolderNorm (hv.memSpatialHolder_grad i) hx).trans (hv.spatialHolderNorm_grad_le i)

private lemma spatialHolderENorm_secondPartial_le_spatialC2HolderENorm (θ : ℝ)
    (v : EuclideanSpace ℝ (Fin n) → ℝ) (i j : Fin n) :
    spatialHolderENorm θ Ω (spatialSecondPartial i j v) ≤ spatialC2HolderENorm θ Ω v := by
  rw [spatialC2HolderENorm_apply]
  exact ((Finset.single_le_sum (f := fun l ↦ spatialHolderENorm θ Ω (spatialSecondPartial i l v))
    (fun _ _ ↦ bot_le) (Finset.mem_univ j)).trans (Finset.single_le_sum
      (f := fun k ↦ ∑ l : Fin n, spatialHolderENorm θ Ω (spatialSecondPartial k l v))
      (fun _ _ ↦ bot_le) (Finset.mem_univ i))).trans le_add_self

/-- Every second-order spatial partial derivative $\partial_{x_i}\partial_{x_j} v$ of
$v \in C^{2,\theta}(\overline{\Omega})$ belongs to $C^\theta(\overline{\Omega})$. -/
theorem MemSpatialC2Holder.memSpatialHolder_secondPartial {θ : ℝ} {v : EuclideanSpace ℝ (Fin n) → ℝ}
    (hv : MemSpatialC2Holder θ Ω v) (i j : Fin n) :
    MemSpatialHolder θ Ω (spatialSecondPartial i j v) := by
  obtain ⟨hθ0, hθ1, hv2, hlt⟩ := memSpatialC2Holder_iff.mp hv
  have hgrad_c1 : ContDiff ℝ 1 (fun y ↦ gradient v y j) :=
    (EuclideanSpace.proj j : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ).contDiff.comp
      (contDiff_gradient (k := 1) hv2)
  have hsec_cont : Continuous (spatialSecondPartial i j v) := by
    rw [spatialSecondPartial_def]
    exact (hgrad_c1.continuous_fderiv one_ne_zero).clm_apply continuous_const
  exact memSpatialHolder_iff.mpr ⟨hθ0, hθ1, hsec_cont.continuousOn,
    (spatialHolderENorm_secondPartial_le_spatialC2HolderENorm θ v i j).trans_lt hlt⟩

/-- For every $v \in C^{2,\theta}(\overline{\Omega})$ and indices $i, j$,
$\|\partial_{x_i}\partial_{x_j} v\|_{C^\theta(\overline{\Omega})} \le
\|v\|_{C^{2,\theta}(\overline{\Omega})}$. -/
theorem MemSpatialC2Holder.spatialHolderNorm_secondPartial_le {θ : ℝ}
    {v : EuclideanSpace ℝ (Fin n) → ℝ} (hv : MemSpatialC2Holder θ Ω v) (i j : Fin n) :
    spatialHolderNorm θ Ω (spatialSecondPartial i j v) ≤ spatialC2HolderNorm θ Ω v := by
  obtain ⟨_, _, _, hlt⟩ := memSpatialC2Holder_iff.mp hv
  rw [spatialHolderNorm_apply, spatialC2HolderNorm_apply]
  exact ENNReal.toReal_mono hlt.ne
    (spatialHolderENorm_secondPartial_le_spatialC2HolderENorm θ v i j)

/-- On any bounded set $\Omega \subseteq \mathbb{R}^n$, spatial
$C^{2,\theta}(\overline{\Omega})$ Schauder spaces are monotone in the exponent: if
$0 < \delta \le \theta < 1$, then
$C^{2,\theta}(\overline{\Omega}) \subseteq C^{2,\delta}(\overline{\Omega})$. -/
theorem MemSpatialC2Holder.mono_exponent {δ θ : ℝ} {v : EuclideanSpace ℝ (Fin n) → ℝ}
    (hδ0 : 0 < δ) (hδθ : δ ≤ θ) (hΩ : Bornology.IsBounded Ω) (hv : MemSpatialC2Holder θ Ω v) :
    MemSpatialC2Holder δ Ω v := by
  obtain ⟨_, hθ1, hv2, _⟩ := memSpatialC2Holder_iff.mp hv
  rw [memSpatialC2Holder_iff]; refine ⟨hδ0, lt_of_le_of_lt hδθ hθ1, hv2, ?_⟩
  rw [spatialC2HolderENorm_apply]
  exact ENNReal.add_lt_top.mpr
    ⟨ENNReal.add_lt_top.mpr
      ⟨(memSpatialHolder_iff.mp (hv.memSpatialHolder.mono_exponent hδ0 hδθ hΩ)).2.2.2,
        ENNReal.sum_lt_top.mpr fun i _ ↦
          (memSpatialHolder_iff.mp ((hv.memSpatialHolder_grad i).mono_exponent hδ0 hδθ hΩ)).2.2.2⟩,
      ENNReal.sum_lt_top.mpr fun i _ ↦ ENNReal.sum_lt_top.mpr fun j _ ↦
        (memSpatialHolder_iff.mp
          ((hv.memSpatialHolder_secondPartial i j).mono_exponent hδ0 hδθ hΩ)).2.2.2⟩

end SpatialHolderHierarchy

/-! ### Parabolic Hölder Bounds, Components, and Time-Shift Invariance -/

section ParabolicHolderHierarchy

variable {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}

/-- Pointwise bound $|u(p)| \le \|u\|_{C^{\delta,\delta/2}(\overline{Q_T})}$ for
$u \in C^{\delta,\delta/2}(\overline{Q_T})$ and $p \in \overline{Q_T}$. -/
theorem abs_le_parabolicHolderNorm {δ T : ℝ}
    {u : ParabolicSpaceTime (EuclideanSpace ℝ (Fin n)) → ℝ}
    (hu : MemParabolicHolder δ Ω T u) {p : ParabolicSpaceTime (EuclideanSpace ℝ (Fin n))}
    (hp : p ∈ closure (parabolicCylinder Ω T)) :
    |u p| ≤ parabolicHolderNorm δ Ω T u := by
  obtain ⟨_, _, _, hlt⟩ := memParabolicHolder_iff.mp hu
  rw [parabolicHolderNorm_apply]
  refine (ENNReal.ofReal_le_iff_le_toReal hlt.ne).mp ?_
  rw [parabolicHolderENorm_apply]
  exact (le_biSup (fun q ↦ ENNReal.ofReal |u q|) hp).trans le_self_add

/-- Parabolic difference bound
$|u(p) - u(q)| \le \|u\|_{C^{\delta,\delta/2}(\overline{Q_T})} d_{\mathrm{par}}(p, q)^\delta$
for $u \in C^{\delta,\delta/2}(\overline{Q_T})$ and $p, q \in \overline{Q_T}$. -/
theorem abs_sub_le_parabolicHolderNorm {δ T : ℝ}
    {u : ParabolicSpaceTime (EuclideanSpace ℝ (Fin n)) → ℝ}
    (hu : MemParabolicHolder δ Ω T u) {p q : ParabolicSpaceTime (EuclideanSpace ℝ (Fin n))}
    (hp : p ∈ closure (parabolicCylinder Ω T)) (hq : q ∈ closure (parabolicCylinder Ω T)) :
    |u p - u q| ≤ parabolicHolderNorm δ Ω T u * dist p q ^ δ := by
  obtain ⟨_, _, _, hlt⟩ := memParabolicHolder_iff.mp hu
  by_cases hpq : q = p
  · subst hpq; rw [sub_self, abs_zero, dist_self, parabolicHolderNorm_apply]
    exact mul_nonneg ENNReal.toReal_nonneg (Real.rpow_nonneg le_rfl δ)
  · have h1 := le_biSup (fun q' ↦ ENNReal.ofReal (|u p - u q'| / dist p q' ^ δ))
      (s := closure (parabolicCylinder Ω T) \ {p}) ⟨hq, hpq⟩
    have h2 : ENNReal.ofReal (|u p - u q| / dist p q ^ δ) ≤ parabolicHolderENorm δ Ω T u := by
      rw [parabolicHolderENorm_apply]
      exact (h1.trans (le_biSup (fun p' ↦ ⨆ q' ∈ closure (parabolicCylinder Ω T) \ {p'},
        ENNReal.ofReal (|u p' - u q'| / dist p' q' ^ δ)) hp)).trans le_add_self
    have hpos : 0 < dist p q ^ δ := Real.rpow_pos_of_pos (dist_pos.mpr (Ne.symm hpq)) δ
    rw [parabolicHolderNorm_apply]
    exact (div_le_iff₀ hpos).mp ((ENNReal.ofReal_le_iff_le_toReal hlt.ne).mp h2)

/-- The extended parabolic Hölder norm of the zero function vanishes. -/
theorem parabolicHolderENorm_zero (δ : ℝ) (Ω : Set (EuclideanSpace ℝ (Fin n))) (T : ℝ) :
    parabolicHolderENorm δ Ω T 0 = 0 := by
  rw [parabolicHolderENorm_apply]; simp

/-- The real-valued parabolic Hölder norm of the zero function vanishes. -/
theorem parabolicHolderNorm_zero (δ : ℝ) (Ω : Set (EuclideanSpace ℝ (Fin n))) (T : ℝ) :
    parabolicHolderNorm δ Ω T 0 = 0 := by
  rw [parabolicHolderNorm_apply, parabolicHolderENorm_zero, ENNReal.toReal_zero]

/-- Upper bound for `parabolicHolderENorm` from pointwise supremum and parabolic-distance
difference bounds on $\overline{Q_T}$. -/
theorem parabolicHolderENorm_le_of_bounds {δ T C₀ C₁ : ℝ}
    {u : ParabolicSpaceTime (EuclideanSpace ℝ (Fin n)) → ℝ}
    (hbdd : ∀ p ∈ closure (parabolicCylinder Ω T), |u p| ≤ C₀)
    (hdiff : ∀ p ∈ closure (parabolicCylinder Ω T),
      ∀ q ∈ closure (parabolicCylinder Ω T) \ {p}, |u p - u q| ≤ C₁ * dist p q ^ δ) :
    parabolicHolderENorm δ Ω T u ≤ ENNReal.ofReal C₀ + ENNReal.ofReal C₁ := by
  rw [parabolicHolderENorm_apply]
  refine add_le_add (iSup₂_le fun p hp ↦ ENNReal.ofReal_le_ofReal (hbdd p hp))
    (iSup₂_le fun p hp ↦ iSup₂_le fun q hq ↦ ENNReal.ofReal_le_ofReal ?_)
  have hpos : 0 < dist p q ^ δ := Real.rpow_pos_of_pos (dist_pos.mpr (Ne.symm hq.2)) δ
  exact (div_le_iff₀ hpos).mpr (hdiff p hp q hq)

/-- Every $u \in C^{2+\delta, 1+\delta/2}(\overline{Q_T})$ belongs to
$C^{\delta, \delta/2}(\overline{Q_T})$. -/
theorem MemParabolicC21Holder.memParabolicHolder {δ T : ℝ}
    {u : ParabolicSpaceTime (EuclideanSpace ℝ (Fin n)) → ℝ}
    (hu : MemParabolicC21Holder δ Ω T u) : MemParabolicHolder δ Ω T u := by
  obtain ⟨hδ0, hδ1, _, _, _, hcont, _, _, _, hlt⟩ := memParabolicC21Holder_iff.mp hu
  rw [parabolicC21HolderENorm_apply] at hlt
  exact memParabolicHolder_iff.mpr
    ⟨hδ0, hδ1, hcont, ((le_self_add.trans le_self_add).trans le_self_add).trans_lt hlt⟩

/-- Every spatial partial derivative $\partial_{x_i} u$ of
$u \in C^{2+\delta, 1+\delta/2}(\overline{Q_T})$ belongs to
$C^{\delta, \delta/2}(\overline{Q_T})$. -/
theorem MemParabolicC21Holder.memParabolicHolder_grad {δ T : ℝ}
    {u : ParabolicSpaceTime (EuclideanSpace ℝ (Fin n)) → ℝ}
    (hu : MemParabolicC21Holder δ Ω T u) (i : Fin n) :
    MemParabolicHolder δ Ω T (fun p ↦ parabolicSpatialGrad u p i) := by
  obtain ⟨hδ0, hδ1, _, _, _, _, hcont_g, _, _, hlt⟩ := memParabolicC21Holder_iff.mp hu
  rw [parabolicC21HolderENorm_apply] at hlt
  have h1 := le_self_add.trans (Finset.single_le_sum
    (f := fun k ↦ parabolicHolderENorm δ Ω T (fun p ↦ parabolicSpatialGrad u p k) +
      parabolicGradTimeENorm δ Ω T k u) (fun _ _ ↦ bot_le) (Finset.mem_univ i))
  exact memParabolicHolder_iff.mpr ⟨hδ0, hδ1, hcont_g i,
    ((h1.trans le_add_self).trans (le_self_add.trans le_self_add)).trans_lt hlt⟩

/-- Every second-order spatial partial derivative $\partial_{x_i}\partial_{x_j} u$ of
$u \in C^{2+\delta, 1+\delta/2}(\overline{Q_T})$ belongs to
$C^{\delta, \delta/2}(\overline{Q_T})$. -/
theorem MemParabolicC21Holder.memParabolicHolder_secondPartial {δ T : ℝ}
    {u : ParabolicSpaceTime (EuclideanSpace ℝ (Fin n)) → ℝ}
    (hu : MemParabolicC21Holder δ Ω T u) (i j : Fin n) :
    MemParabolicHolder δ Ω T (parabolicSpatialSecondPartial i j u) := by
  obtain ⟨hδ0, hδ1, _, _, _, _, _, hcont_s, _, hlt⟩ := memParabolicC21Holder_iff.mp hu
  rw [parabolicC21HolderENorm_apply] at hlt
  have h1 := (Finset.single_le_sum
    (f := fun l ↦ parabolicHolderENorm δ Ω T (parabolicSpatialSecondPartial i l u))
    (fun _ _ ↦ bot_le) (Finset.mem_univ j)).trans (Finset.single_le_sum
      (f := fun k ↦ ∑ l : Fin n, parabolicHolderENorm δ Ω T (parabolicSpatialSecondPartial k l u))
      (fun _ _ ↦ bot_le) (Finset.mem_univ i))
  exact memParabolicHolder_iff.mpr
    ⟨hδ0, hδ1, hcont_s i j, ((h1.trans le_add_self).trans le_self_add).trans_lt hlt⟩

/-- The time partial derivative $\partial_t u$ of
$u \in C^{2+\delta, 1+\delta/2}(\overline{Q_T})$ belongs to
$C^{\delta, \delta/2}(\overline{Q_T})$. -/
theorem MemParabolicC21Holder.memParabolicHolder_timeDeriv {δ T : ℝ}
    {u : ParabolicSpaceTime (EuclideanSpace ℝ (Fin n)) → ℝ}
    (hu : MemParabolicC21Holder δ Ω T u) :
    MemParabolicHolder δ Ω T (parabolicTimeDeriv u) := by
  obtain ⟨hδ0, hδ1, _, _, _, _, _, _, hcont_t, hlt⟩ := memParabolicC21Holder_iff.mp hu
  rw [parabolicC21HolderENorm_apply] at hlt
  exact memParabolicHolder_iff.mpr ⟨hδ0, hδ1, hcont_t, le_add_self.trans_lt hlt⟩

private lemma parabolicSpatialGrad_comp_timeShift (τ : ℝ)
    (u : ParabolicSpaceTime (EuclideanSpace ℝ (Fin n)) → ℝ)
    (p : ParabolicSpaceTime (EuclideanSpace ℝ (Fin n))) :
    parabolicSpatialGrad (fun q ↦ u (timeShift τ q)) p =
      parabolicSpatialGrad u (timeShift τ p) := by
  simp only [parabolicSpatialGrad_apply, timeShift_ofCoords, space_timeShift, time_timeShift]

private lemma parabolicSpatialSecondPartial_comp_timeShift (τ : ℝ) (i j : Fin n)
    (u : ParabolicSpaceTime (EuclideanSpace ℝ (Fin n)) → ℝ)
    (p : ParabolicSpaceTime (EuclideanSpace ℝ (Fin n))) :
    parabolicSpatialSecondPartial i j (fun q ↦ u (timeShift τ q)) p =
      parabolicSpatialSecondPartial i j u (timeShift τ p) := by
  simp only [parabolicSpatialSecondPartial_apply, timeShift_ofCoords, space_timeShift,
    time_timeShift]

private lemma parabolicTimeDeriv_comp_timeShift (τ : ℝ)
    (u : ParabolicSpaceTime (EuclideanSpace ℝ (Fin n)) → ℝ)
    (p : ParabolicSpaceTime (EuclideanSpace ℝ (Fin n))) :
    parabolicTimeDeriv (fun q ↦ u (timeShift τ q)) p =
      parabolicTimeDeriv u (timeShift τ p) := by
  simp only [parabolicTimeDeriv_apply, timeShift_ofCoords, space_timeShift, time_timeShift]
  exact deriv_comp_add_const (fun s ↦ u (ofCoords p.space s)) τ p.time

/-- Time-shift invariance: every $u \in C^{2+\delta, 1+\delta/2}(\overline{Q_T})$ automatically
satisfies the interior-in-time regularity `MemParabolicInteriorC21Holder`. -/
theorem MemParabolicC21Holder.memParabolicInteriorC21Holder {δ T : ℝ}
    {u : ParabolicSpaceTime (EuclideanSpace ℝ (Fin n)) → ℝ}
    (hu : MemParabolicC21Holder δ Ω T u) : MemParabolicInteriorC21Holder δ Ω T u := by
  obtain ⟨hδ0, hδ1, hT, hsp2, htdiff, hcont, hcont_g, hcont_s, hcont_t, hlt⟩ :=
    memParabolicC21Holder_iff.mp hu
  rw [memParabolicInteriorC21Holder_iff]; refine ⟨hδ0, hδ1, hT, fun τ hτ ↦ ?_⟩
  have hTτ : 0 < T - τ := sub_pos.mpr hτ.2
  let shift : ParabolicSpaceTime (EuclideanSpace ℝ (Fin n)) ≃ᵢ
      ParabolicSpaceTime (EuclideanSpace ℝ (Fin n)) := timeShift τ
  have hshift_cont : Continuous shift := shift.continuous
  have hshift_maps :
      MapsTo shift (closure (parabolicCylinder Ω (T - τ))) (closure (parabolicCylinder Ω T)) := by
    intro p hp
    rw [mem_closure_parabolicCylinder_iff hTτ] at hp
    rw [mem_closure_parabolicCylinder_iff hT]
    exact ⟨by simpa [shift] using hp.1,
      by simp only [shift, time_timeShift, mem_Icc]; exact ⟨by linarith [hp.2.1, hτ.1],
        by linarith [hp.2.2]⟩⟩
  have hholder_shift : ∀ F : ParabolicSpaceTime (EuclideanSpace ℝ (Fin n)) → ℝ,
      parabolicHolderENorm δ Ω (T - τ) (fun p ↦ F (shift p)) ≤
        parabolicHolderENorm δ Ω T F := fun F ↦ by
    rw [parabolicHolderENorm_apply, parabolicHolderENorm_apply]
    refine add_le_add
      (iSup₂_le fun p hp ↦ le_biSup (fun p' ↦ ENNReal.ofReal |F p'|) (hshift_maps hp))
      (iSup₂_le fun p hp ↦ iSup₂_le fun q hq ↦ ?_)
    have hq_mem : shift q ∈ closure (parabolicCylinder Ω T) \ {shift p} :=
      ⟨hshift_maps hq.1, fun heq ↦ hq.2 (shift.injective heq)⟩
    rw [← shift.dist_eq p q]
    exact (le_biSup (fun q' ↦ ENNReal.ofReal
      (|F (shift p) - F q'| / dist (shift p) q' ^ δ)) hq_mem).trans
      (le_biSup (fun p' ↦ ⨆ q' ∈ closure (parabolicCylinder Ω T) \ {p'},
        ENNReal.ofReal (|F p' - F q'| / dist p' q' ^ δ)) (hshift_maps hp))
  have hg_time : ∀ i : Fin n,
      parabolicGradTimeENorm δ Ω (T - τ) i (fun p ↦ u (shift p)) ≤
        parabolicGradTimeENorm δ Ω T i u := fun i ↦ by
    rw [parabolicGradTimeENorm_apply, parabolicGradTimeENorm_apply]
    refine iSup₂_le fun x hx ↦ iSup₂_le fun t ht ↦ iSup₂_le fun s hs ↦ ?_
    have ht' : t + τ ∈ Icc (0 : ℝ) T := ⟨by linarith [ht.1, hτ.1], by linarith [ht.2]⟩
    have hs' : s + τ ∈ Icc (0 : ℝ) T \ {t + τ} :=
      ⟨⟨by linarith [hs.1.1, hτ.1], by linarith [hs.1.2]⟩,
        fun heq ↦ hs.2 (by rw [mem_singleton_iff] at heq ⊢; linarith)⟩
    have hsub : |(t + τ) - (s + τ)| = |t - s| := congrArg abs (by ring)
    simp only [shift, parabolicSpatialGrad_comp_timeShift, timeShift_ofCoords]
    rw [← hsub]
    exact ((le_biSup (fun s' ↦ ENNReal.ofReal
      (|parabolicSpatialGrad u (ofCoords x (t + τ)) i -
        parabolicSpatialGrad u (ofCoords x s') i| / |(t + τ) - s'| ^ ((1 + δ) / 2))) hs').trans
      (le_biSup (fun t' ↦ ⨆ s' ∈ Icc (0 : ℝ) T \ {t'}, ENNReal.ofReal
        (|parabolicSpatialGrad u (ofCoords x t') i -
          parabolicSpatialGrad u (ofCoords x s') i| / |t' - s'| ^ ((1 + δ) / 2))) ht')).trans
      (le_biSup (fun x' ↦ ⨆ t' ∈ Icc (0 : ℝ) T, ⨆ s' ∈ Icc (0 : ℝ) T \ {t'},
        ENNReal.ofReal
          (|parabolicSpatialGrad u (ofCoords x' t') i -
            parabolicSpatialGrad u (ofCoords x' s') i| / |t' - s'| ^ ((1 + δ) / 2))) hx)
  have hgrad_eq : ∀ i : Fin n,
      (fun p ↦ parabolicSpatialGrad (fun q ↦ u (shift q)) p i) =
        fun p ↦ parabolicSpatialGrad u (shift p) i :=
    fun i ↦ funext fun p ↦ congrArg (fun v ↦ v i) (parabolicSpatialGrad_comp_timeShift τ u p)
  have hsec_eq : ∀ i j : Fin n,
      parabolicSpatialSecondPartial i j (fun q ↦ u (shift q)) =
        fun p ↦ parabolicSpatialSecondPartial i j u (shift p) :=
    fun i j ↦ funext fun p ↦ parabolicSpatialSecondPartial_comp_timeShift τ i j u p
  have hdt_eq : parabolicTimeDeriv (fun q ↦ u (shift q)) =
      fun p ↦ parabolicTimeDeriv u (shift p) :=
    funext fun p ↦ parabolicTimeDeriv_comp_timeShift τ u p
  rw [memParabolicC21Holder_iff]
  refine ⟨hδ0, hδ1, hTτ,
    fun t ht ↦ (by
      simpa [timeShift_ofCoords] using hsp2 (t + τ) ⟨by linarith [ht.1, hτ.1], by linarith [ht.2]⟩),
    fun x hx t ht ↦ ?_,
    hcont.comp hshift_cont.continuousOn hshift_maps,
    fun i ↦ by rw [hgrad_eq i]; exact (hcont_g i).comp hshift_cont.continuousOn hshift_maps,
    fun i j ↦ by rw [hsec_eq i j]; exact (hcont_s i j).comp hshift_cont.continuousOn hshift_maps,
    by rw [hdt_eq]; exact hcont_t.comp hshift_cont.continuousOn hshift_maps, ?_⟩
  · have hd := (htdiff x hx (t + τ) ⟨by linarith [ht.1, hτ.1], by linarith [ht.2]⟩).hasDerivAt
    simpa [Function.comp_def, timeShift_ofCoords] using
      (hd.comp t ((hasDerivAt_id t).add_const τ)).differentiableAt
  · have hle_c21 : parabolicC21HolderENorm δ Ω (T - τ) (fun p ↦ u (shift p)) ≤
        parabolicC21HolderENorm δ Ω T u := by
      rw [parabolicC21HolderENorm_apply, parabolicC21HolderENorm_apply]
      simp_rw [hgrad_eq, hsec_eq, hdt_eq]
      exact add_le_add (add_le_add (add_le_add (hholder_shift u)
        (Finset.sum_le_sum fun i _ ↦
          add_le_add (hholder_shift (fun p ↦ parabolicSpatialGrad u p i)) (hg_time i)))
        (Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦
          hholder_shift (parabolicSpatialSecondPartial i j u)))
        (hholder_shift (parabolicTimeDeriv u))
    exact hle_c21.trans_lt hlt

end ParabolicHolderHierarchy

/-! ### Spatial Slice and Quantitative Temporal-Difference Bounds -/

section ParabolicSliceAndDifferenceBounds

variable {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}

private lemma mem_closure_parabolicCylinder_ofCoords {T : ℝ} (hT : 0 < T)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ closure Ω) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) :
    ofCoords x t ∈ closure (parabolicCylinder Ω T) := by
  rw [mem_closure_parabolicCylinder_iff hT, space_ofCoords, time_ofCoords]; exact ⟨hx, ht⟩

private lemma spatialHolderENorm_slice_le_parabolicHolderENorm {θ T : ℝ}
    {G : ParabolicSpaceTime (EuclideanSpace ℝ (Fin n)) → ℝ}
    (hT : 0 < T) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) :
    spatialHolderENorm θ Ω (fun x ↦ G (ofCoords x t)) ≤ parabolicHolderENorm θ Ω T G := by
  rw [spatialHolderENorm_apply, spatialC0ENorm_apply, parabolicHolderENorm_apply]
  refine add_le_add
    (iSup₂_le fun x hx ↦
      le_biSup (fun p ↦ ENNReal.ofReal |G p|) (mem_closure_parabolicCylinder_ofCoords hT hx ht))
    (iSup₂_le fun x hx ↦ iSup₂_le fun y hy ↦ ?_)
  have hp := mem_closure_parabolicCylinder_ofCoords hT hx ht
  have hq : ofCoords y t ∈ closure (parabolicCylinder Ω T) \ {ofCoords x t} :=
    ⟨mem_closure_parabolicCylinder_ofCoords hT hy.1 ht, fun heq ↦
      hy.2 (by simpa [space_ofCoords] using congrArg space heq)⟩
  rw [show ‖x - y‖ = dist (ofCoords x t) (ofCoords y t) by
    rw [dist_ofCoords_ofCoords_same_time, dist_eq_norm]]
  exact (le_biSup (fun q' ↦ ENNReal.ofReal
    (|G (ofCoords x t) - G q'| / dist (ofCoords x t) q' ^ θ)) hq).trans
    (le_biSup (fun p' ↦ ⨆ q' ∈ closure (parabolicCylinder Ω T) \ {p'},
      ENNReal.ofReal (|G p' - G q'| / dist p' q' ^ θ)) hp)

/-- Every $G \in C^{\theta, \theta/2}(\overline{Q_T})$ ($T > 0$) has spatial slices
$x \mapsto G(x, t)$ in $C^\theta(\overline{\Omega})$ for all $t \in [0, T]$. -/
theorem memSpatialHolder_slice_of_memParabolicHolder {θ T : ℝ}
    {G : ParabolicSpaceTime (EuclideanSpace ℝ (Fin n)) → ℝ}
    (hT : 0 < T) (hG : MemParabolicHolder θ Ω T G) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) :
    MemSpatialHolder θ Ω (fun x ↦ G (ofCoords x t)) := by
  obtain ⟨hθ0, hθ1, hcontG, hlt⟩ := memParabolicHolder_iff.mp hG
  exact memSpatialHolder_iff.mpr ⟨hθ0, hθ1,
    hcontG.comp (continuous_ofCoords.comp (continuous_id.prodMk continuous_const)).continuousOn
      (fun _ hx ↦ mem_closure_parabolicCylinder_ofCoords hT hx ht),
    (spatialHolderENorm_slice_le_parabolicHolderENorm hT ht).trans_lt hlt⟩

/-- Uniform spatial-slice norm bound
$\|G(\cdot, t)\|_{C^\theta(\overline{\Omega})} \le \|G\|_{C^{\theta, \theta/2}(\overline{Q_T})}$
for $G \in C^{\theta, \theta/2}(\overline{Q_T})$ and $t \in [0, T]$ ($T > 0$). -/
theorem spatialHolderNorm_slice_le_of_memParabolicHolder {θ T : ℝ}
    {G : ParabolicSpaceTime (EuclideanSpace ℝ (Fin n)) → ℝ}
    (hT : 0 < T) (hG : MemParabolicHolder θ Ω T G) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) :
    spatialHolderNorm θ Ω (fun x ↦ G (ofCoords x t)) ≤ parabolicHolderNorm θ Ω T G := by
  obtain ⟨_, _, _, hlt⟩ := memParabolicHolder_iff.mp hG
  rw [spatialHolderNorm_apply, parabolicHolderNorm_apply]
  exact ENNReal.toReal_mono hlt.ne (spatialHolderENorm_slice_le_parabolicHolderENorm hT ht)

private lemma spatialHolderENorm_sub_slice_le_of_memParabolicHolder {δ θ T : ℝ}
    {G : ParabolicSpaceTime (EuclideanSpace ℝ (Fin n)) → ℝ}
    (hδ0 : 0 < δ) (hδθ : δ < θ) (hT : 0 < T) (hG : MemParabolicHolder θ Ω T G)
    {t s : ℝ} (ht : t ∈ Icc (0 : ℝ) T) (hs : s ∈ Icc (0 : ℝ) T) :
    spatialHolderENorm δ Ω (fun x ↦ G (ofCoords x t) - G (ofCoords x s)) ≤
      ENNReal.ofReal
        (parabolicHolderNorm θ Ω T G * (T ^ (δ / 2) + 2) * |t - s| ^ ((θ - δ) / 2)) := by
  set M := parabolicHolderNorm θ Ω T G
  have hM_nn : 0 ≤ M := by
    dsimp [M]; rw [parabolicHolderNorm_apply]; exact ENNReal.toReal_nonneg
  by_cases hts : t = s
  · subst hts
    have hzero_fn : (fun x : EuclideanSpace ℝ (Fin n) ↦ G (ofCoords x t) - G (ofCoords x t)) =
        fun _ ↦ 0 := funext fun _ ↦ sub_self _
    rw [hzero_fn, spatialHolderENorm_apply, spatialC0ENorm_apply]; simp
  · have hts_pos : 0 < |t - s| := abs_sub_pos.mpr hts
    have hts_le_T : |t - s| ≤ T :=
      abs_le.mpr ⟨by linarith [ht.1, hs.2], by linarith [ht.2, hs.1]⟩
    have hpt : ∀ x ∈ closure Ω, |G (ofCoords x t) - G (ofCoords x s)| ≤ M * |t - s| ^ (θ / 2) :=
      fun x hx ↦ by
        have hb := abs_sub_le_parabolicHolderNorm hG
          (mem_closure_parabolicCylinder_ofCoords hT hx ht)
          (mem_closure_parabolicCylinder_ofCoords hT hx hs)
        rw [dist_ofCoords_ofCoords_same_space, Real.sqrt_eq_rpow,
          ← Real.rpow_mul hts_pos.le] at hb
        rwa [show (1 / 2 : ℝ) * θ = θ / 2 by ring] at hb
    set C₀ := M * T ^ (δ / 2) * |t - s| ^ ((θ - δ) / 2)
    set C₁ := 2 * M * |t - s| ^ ((θ - δ) / 2)
    rw [spatialHolderENorm_apply,
      show M * (T ^ (δ / 2) + 2) * |t - s| ^ ((θ - δ) / 2) = C₀ + C₁ by dsimp [C₀, C₁]; ring,
      ENNReal.ofReal_add (by positivity) (by positivity)]
    refine add_le_add ?_ ?_
    · rw [spatialC0ENorm_apply]
      refine iSup₂_le fun x hx ↦ ENNReal.ofReal_le_ofReal ?_
      have hexp : |t - s| ^ (θ / 2) = |t - s| ^ (δ / 2) * |t - s| ^ ((θ - δ) / 2) := by
        rw [← Real.rpow_add hts_pos]; congr 1; ring
      have hr : |t - s| ^ (δ / 2) ≤ T ^ (δ / 2) :=
        Real.rpow_le_rpow hts_pos.le hts_le_T (by positivity)
      calc |G (ofCoords x t) - G (ofCoords x s)|
        _ ≤ M * (|t - s| ^ (δ / 2) * |t - s| ^ ((θ - δ) / 2)) := by rw [← hexp]; exact hpt x hx
        _ ≤ M * (T ^ (δ / 2) * |t - s| ^ ((θ - δ) / 2)) := mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right hr (by positivity)) hM_nn
        _ = C₀ := by dsimp [C₀]; ring
    · refine iSup₂_le fun x hx ↦ iSup₂_le fun y hy ↦ ENNReal.ofReal_le_ofReal ?_
      have hxy_pos : 0 < ‖x - y‖ := norm_sub_pos_iff.mpr (Ne.symm hy.2)
      have hpos : 0 < ‖x - y‖ ^ δ := Real.rpow_pos_of_pos hxy_pos δ
      rw [div_le_iff₀ hpos]
      set τ := |t - s| ^ (1 / 2 : ℝ)
      have hτ_pos : 0 < τ := by positivity
      have hτ_θ : τ ^ θ = |t - s| ^ (θ / 2) := by
        dsimp [τ]; rw [← Real.rpow_mul hts_pos.le]; congr 1; ring
      have hτ_θδ : τ ^ (θ - δ) = |t - s| ^ ((θ - δ) / 2) := by
        dsimp [τ]; rw [← Real.rpow_mul hts_pos.le]; congr 1; ring
      rcases le_or_gt ‖x - y‖ τ with hle_τ | hgt_τ
      · have hsp : ∀ r ∈ Icc (0 : ℝ) T,
            |G (ofCoords x r) - G (ofCoords y r)| ≤ M * ‖x - y‖ ^ θ := fun r hr ↦ by
          have hb := abs_sub_le_parabolicHolderNorm hG
            (mem_closure_parabolicCylinder_ofCoords hT hx hr)
            (mem_closure_parabolicCylinder_ofCoords hT hy.1 hr)
          rwa [dist_ofCoords_ofCoords_same_time, dist_eq_norm] at hb
        have hexp : ‖x - y‖ ^ θ = ‖x - y‖ ^ (θ - δ) * ‖x - y‖ ^ δ := by
          rw [← Real.rpow_add hxy_pos, sub_add_cancel]
        have hr : ‖x - y‖ ^ (θ - δ) ≤ τ ^ (θ - δ) :=
          Real.rpow_le_rpow hxy_pos.le hle_τ (by linarith)
        have htri :
            |(G (ofCoords x t) - G (ofCoords x s)) - (G (ofCoords y t) - G (ofCoords y s))| ≤
              |G (ofCoords x t) - G (ofCoords y t)| + |G (ofCoords x s) - G (ofCoords y s)| := by
          rw [show (G (ofCoords x t) - G (ofCoords x s)) - (G (ofCoords y t) - G (ofCoords y s)) =
            (G (ofCoords x t) - G (ofCoords y t)) - (G (ofCoords x s) - G (ofCoords y s)) by ring]
          exact abs_sub _ _
        calc |(G (ofCoords x t) - G (ofCoords x s)) - (G (ofCoords y t) - G (ofCoords y s))|
          _ ≤ 2 * M * ‖x - y‖ ^ θ := by linarith [hsp t ht, hsp s hs]
          _ = 2 * M * (‖x - y‖ ^ (θ - δ) * ‖x - y‖ ^ δ) := by rw [← hexp, mul_assoc]
          _ ≤ 2 * M * (τ ^ (θ - δ) * ‖x - y‖ ^ δ) := mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_right hr hpos.le) (by positivity)
          _ = C₁ * ‖x - y‖ ^ δ := by dsimp [C₁]; rw [hτ_θδ]; ring
      · have hexp : τ ^ θ = τ ^ (θ - δ) * τ ^ δ := by
          rw [← Real.rpow_add hτ_pos, sub_add_cancel]
        have hr : τ ^ δ ≤ ‖x - y‖ ^ δ := Real.rpow_le_rpow hτ_pos.le hgt_τ.le hδ0.le
        have htri := abs_sub (G (ofCoords x t) - G (ofCoords x s))
          (G (ofCoords y t) - G (ofCoords y s))
        calc |(G (ofCoords x t) - G (ofCoords x s)) - (G (ofCoords y t) - G (ofCoords y s))|
          _ ≤ 2 * M * |t - s| ^ (θ / 2) := by linarith [hpt x hx, hpt y hy.1]
          _ = 2 * M * (τ ^ (θ - δ) * τ ^ δ) := by rw [← hτ_θ, hexp, mul_assoc]
          _ ≤ 2 * M * (τ ^ (θ - δ) * ‖x - y‖ ^ δ) := mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left hr (by positivity)) (by positivity)
          _ = C₁ * ‖x - y‖ ^ δ := by dsimp [C₁]; rw [hτ_θδ]; ring

/-- For $G \in C^{\theta, \theta/2}(\overline{Q_T})$ ($T > 0$) and $0 < \delta < \theta$,
every temporal difference $x \mapsto G(x, t) - G(x, s)$ ($t, s \in [0, T]$) belongs to
$C^\delta(\overline{\Omega})$. -/
theorem memSpatialHolder_sub_slice_of_memParabolicHolder {δ θ T : ℝ}
    {G : ParabolicSpaceTime (EuclideanSpace ℝ (Fin n)) → ℝ}
    (hδ0 : 0 < δ) (hδθ : δ < θ) (hT : 0 < T) (hG : MemParabolicHolder θ Ω T G)
    {t s : ℝ} (ht : t ∈ Icc (0 : ℝ) T) (hs : s ∈ Icc (0 : ℝ) T) :
    MemSpatialHolder δ Ω (fun x ↦ G (ofCoords x t) - G (ofCoords x s)) := by
  obtain ⟨_, hθ1, hcontG, _⟩ := memParabolicHolder_iff.mp hG
  exact memSpatialHolder_iff.mpr ⟨hδ0, hδθ.trans hθ1,
    (hcontG.comp (continuous_ofCoords.comp (continuous_id.prodMk continuous_const)).continuousOn
      (fun _ hx ↦ mem_closure_parabolicCylinder_ofCoords hT hx ht)).sub
      (hcontG.comp (continuous_ofCoords.comp (continuous_id.prodMk continuous_const)).continuousOn
        (fun _ hx ↦ mem_closure_parabolicCylinder_ofCoords hT hx hs)),
    (spatialHolderENorm_sub_slice_le_of_memParabolicHolder hδ0 hδθ hT hG ht hs).trans_lt
      ENNReal.ofReal_lt_top⟩

/-- Quantitative temporal difference bound in $C^\delta(\overline{\Omega})$ ($0 < \delta < \theta$)
for $G \in C^{\theta, \theta/2}(\overline{Q_T})$ ($T > 0$): for all $t, s \in [0, T]$,
$\|G(\cdot, t) - G(\cdot, s)\|_{C^\delta(\overline{\Omega})} \le
\|G\|_{C^{\theta,\theta/2}(\overline{Q_T})} (T^{\delta/2} + 2) |t - s|^{(\theta - \delta)/2}$. -/
theorem spatialHolderNorm_sub_slice_le_of_memParabolicHolder {δ θ T : ℝ}
    {G : ParabolicSpaceTime (EuclideanSpace ℝ (Fin n)) → ℝ}
    (hδ0 : 0 < δ) (hδθ : δ < θ) (hT : 0 < T) (hG : MemParabolicHolder θ Ω T G)
    {t s : ℝ} (ht : t ∈ Icc (0 : ℝ) T) (hs : s ∈ Icc (0 : ℝ) T) :
    spatialHolderNorm δ Ω (fun x ↦ G (ofCoords x t) - G (ofCoords x s)) ≤
      parabolicHolderNorm θ Ω T G * (T ^ (δ / 2) + 2) * |t - s| ^ ((θ - δ) / 2) := by
  have hM_nn : 0 ≤ parabolicHolderNorm θ Ω T G := by
    rw [parabolicHolderNorm_apply]; exact ENNReal.toReal_nonneg
  rw [spatialHolderNorm_apply]
  exact (ENNReal.toReal_mono ENNReal.ofReal_lt_top.ne
    (spatialHolderENorm_sub_slice_le_of_memParabolicHolder hδ0 hδθ hT hG ht hs)).trans_eq
    (ENNReal.toReal_ofReal (by positivity))

private lemma abs_sub_le_dist_rpow_of_spatial_and_time_rpow {α T B_sp B_tm : ℝ}
    {W : ParabolicSpaceTime (EuclideanSpace ℝ (Fin n)) → ℝ}
    (hα0 : 0 < α) (hT : 0 < T) (hB_sp : 0 ≤ B_sp) (hB_tm : 0 ≤ B_tm)
    (hsp : ∀ x ∈ closure Ω, ∀ y ∈ closure Ω, ∀ t ∈ Icc (0 : ℝ) T,
      |W (ofCoords x t) - W (ofCoords y t)| ≤ B_sp * ‖x - y‖ ^ α)
    (htm : ∀ x ∈ closure Ω, ∀ t ∈ Icc (0 : ℝ) T, ∀ s ∈ Icc (0 : ℝ) T,
      |W (ofCoords x t) - W (ofCoords x s)| ≤ B_tm * |t - s| ^ (α / 2)) :
    ∀ p ∈ closure (parabolicCylinder Ω T), ∀ q ∈ closure (parabolicCylinder Ω T),
      |W p - W q| ≤ (B_sp + B_tm) * dist p q ^ α := by
  intro p hp q hq
  obtain ⟨hp1, hp2⟩ := (mem_closure_parabolicCylinder_iff hT).mp hp
  obtain ⟨hq1, hq2⟩ := (mem_closure_parabolicCylinder_iff hT).mp hq
  have hx_le : ‖p.space - q.space‖ ^ α ≤ dist p q ^ α := by
    rw [← dist_eq_norm]; exact Real.rpow_le_rpow dist_nonneg (dist_space_le p q) hα0.le
  have ht_le : |p.time - q.time| ^ (α / 2) ≤ dist p q ^ α := by
    have h1 : |p.time - q.time| ^ (1 / 2 : ℝ) ≤ dist p q := by
      rw [← Real.sqrt_eq_rpow]; exact sqrt_abs_time_sub_le_dist p q
    rw [show |p.time - q.time| ^ (α / 2) = (|p.time - q.time| ^ (1 / 2 : ℝ)) ^ α by
      rw [← Real.rpow_mul (abs_nonneg _)]; congr 1; ring]
    exact Real.rpow_le_rpow (by positivity) h1 hα0.le
  have htri : |W p - W q| ≤
      |W (ofCoords p.space p.time) - W (ofCoords q.space p.time)| +
        |W (ofCoords q.space p.time) - W (ofCoords q.space q.time)| := by
    simpa [ofCoords_space_time] using abs_sub_le (W p) (W (ofCoords q.space p.time)) (W q)
  calc |W p - W q|
    _ ≤ B_sp * ‖p.space - q.space‖ ^ α + B_tm * |p.time - q.time| ^ (α / 2) :=
        htri.trans (add_le_add (hsp p.space hp1 q.space hq1 p.time hp2)
          (htm q.space hq1 p.time hp2 q.time hq2))
    _ ≤ B_sp * dist p q ^ α + B_tm * dist p q ^ α :=
        add_le_add (mul_le_mul_of_nonneg_left hx_le hB_sp) (mul_le_mul_of_nonneg_left ht_le hB_tm)
    _ = (B_sp + B_tm) * dist p q ^ α := by ring

private lemma parabolicHolderENorm_le_of_spatial_and_time_rpow {α T B_sup B_sp B_tm : ℝ}
    {W : ParabolicSpaceTime (EuclideanSpace ℝ (Fin n)) → ℝ}
    (hα0 : 0 < α) (hT : 0 < T) (hB_sup : 0 ≤ B_sup) (hB_sp : 0 ≤ B_sp) (hB_tm : 0 ≤ B_tm)
    (hsup : ∀ x ∈ closure Ω, ∀ t ∈ Icc (0 : ℝ) T, |W (ofCoords x t)| ≤ B_sup)
    (hsp : ∀ x ∈ closure Ω, ∀ y ∈ closure Ω, ∀ t ∈ Icc (0 : ℝ) T,
      |W (ofCoords x t) - W (ofCoords y t)| ≤ B_sp * ‖x - y‖ ^ α)
    (htm : ∀ x ∈ closure Ω, ∀ t ∈ Icc (0 : ℝ) T, ∀ s ∈ Icc (0 : ℝ) T,
      |W (ofCoords x t) - W (ofCoords x s)| ≤ B_tm * |t - s| ^ (α / 2)) :
    parabolicHolderENorm α Ω T W ≤ ENNReal.ofReal (B_sup + (B_sp + B_tm)) := by
  have hdiff := abs_sub_le_dist_rpow_of_spatial_and_time_rpow hα0 hT hB_sp hB_tm hsp htm
  rw [ENNReal.ofReal_add hB_sup (add_nonneg hB_sp hB_tm)]
  exact parabolicHolderENorm_le_of_bounds
    (fun p hp ↦ by
      obtain ⟨hp1, hp2⟩ := (mem_closure_parabolicCylinder_iff hT).mp hp
      simpa [ofCoords_space_time] using hsup p.space hp1 p.time hp2)
    (fun p hp q hq ↦ hdiff p hp q hq.1)

/-- Separate spatial $\alpha$-Hölder and temporal $(\alpha/2)$-Hölder bounds on
$\overline{\Omega} \times [0, T]$ ($\alpha \in (0, 1)$, $T > 0$) imply
`MemParabolicHolder`. -/
theorem memParabolicHolder_of_spatial_and_time_rpow {α T B_sup B_sp B_tm : ℝ}
    {W : ParabolicSpaceTime (EuclideanSpace ℝ (Fin n)) → ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hT : 0 < T)
    (hB_sup : 0 ≤ B_sup) (hB_sp : 0 ≤ B_sp) (hB_tm : 0 ≤ B_tm)
    (hsup : ∀ x ∈ closure Ω, ∀ t ∈ Icc (0 : ℝ) T, |W (ofCoords x t)| ≤ B_sup)
    (hsp : ∀ x ∈ closure Ω, ∀ y ∈ closure Ω, ∀ t ∈ Icc (0 : ℝ) T,
      |W (ofCoords x t) - W (ofCoords y t)| ≤ B_sp * ‖x - y‖ ^ α)
    (htm : ∀ x ∈ closure Ω, ∀ t ∈ Icc (0 : ℝ) T, ∀ s ∈ Icc (0 : ℝ) T,
      |W (ofCoords x t) - W (ofCoords x s)| ≤ B_tm * |t - s| ^ (α / 2)) :
    MemParabolicHolder α Ω T W := by
  have hdiff := abs_sub_le_dist_rpow_of_spatial_and_time_rpow hα0 hT hB_sp hB_tm hsp htm
  have hcont : ContinuousOn W (closure (parabolicCylinder Ω T)) := by
    refine Metric.continuousOn_iff.mpr fun p hp ε hε ↦ ?_
    set K := B_sp + B_tm + 1
    have hK_pos : 0 < K := by positivity
    set r := (ε / K) ^ (1 / α)
    refine ⟨r, by positivity, fun q hq hq_dist ↦ ?_⟩
    rw [Real.dist_eq, abs_sub_comm]
    have hd_rpow : dist p q ^ α ≤ ε / K := by
      rw [dist_comm]
      calc dist q p ^ α
        _ ≤ r ^ α := Real.rpow_le_rpow dist_nonneg hq_dist.le hα0.le
        _ = ε / K := by
            dsimp [r]
            rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hα0.ne', Real.rpow_one]
    calc |W p - W q|
      _ ≤ (B_sp + B_tm) * dist p q ^ α := hdiff p hp q hq
      _ ≤ (B_sp + B_tm) * (ε / K) := mul_le_mul_of_nonneg_left hd_rpow (by positivity)
      _ < K * (ε / K) := mul_lt_mul_of_pos_right (by dsimp [K]; linarith) (div_pos hε hK_pos)
      _ = ε := mul_div_cancel₀ ε hK_pos.ne'
  exact memParabolicHolder_iff.mpr ⟨hα0, hα1, hcont,
    (parabolicHolderENorm_le_of_spatial_and_time_rpow hα0 hT hB_sup hB_sp hB_tm
      hsup hsp htm).trans_lt ENNReal.ofReal_lt_top⟩

/-- Quantitative parabolic Hölder norm bound
$\|W\|_{C^{\alpha, \alpha/2}(\overline{Q_T})} \le B_{\sup} + (B_{\mathrm{sp}} + B_{\mathrm{tm}})$
under separate spatial $\alpha$-Hölder and temporal $(\alpha/2)$-Hölder bounds on
$\overline{\Omega} \times [0, T]$. -/
theorem parabolicHolderNorm_le_of_spatial_and_time_rpow {α T B_sup B_sp B_tm : ℝ}
    {W : ParabolicSpaceTime (EuclideanSpace ℝ (Fin n)) → ℝ}
    (hα0 : 0 < α) (hT : 0 < T)
    (hB_sup : 0 ≤ B_sup) (hB_sp : 0 ≤ B_sp) (hB_tm : 0 ≤ B_tm)
    (hsup : ∀ x ∈ closure Ω, ∀ t ∈ Icc (0 : ℝ) T, |W (ofCoords x t)| ≤ B_sup)
    (hsp : ∀ x ∈ closure Ω, ∀ y ∈ closure Ω, ∀ t ∈ Icc (0 : ℝ) T,
      |W (ofCoords x t) - W (ofCoords y t)| ≤ B_sp * ‖x - y‖ ^ α)
    (htm : ∀ x ∈ closure Ω, ∀ t ∈ Icc (0 : ℝ) T, ∀ s ∈ Icc (0 : ℝ) T,
      |W (ofCoords x t) - W (ofCoords x s)| ≤ B_tm * |t - s| ^ (α / 2)) :
    parabolicHolderNorm α Ω T W ≤ B_sup + (B_sp + B_tm) := by
  rw [parabolicHolderNorm_apply]
  exact (ENNReal.toReal_mono ENNReal.ofReal_lt_top.ne
    (parabolicHolderENorm_le_of_spatial_and_time_rpow hα0 hT hB_sup hB_sp hB_tm
      hsup hsp htm)).trans_eq (ENNReal.toReal_ofReal (by positivity))

end ParabolicSliceAndDifferenceBounds

/-! ### Smooth-to-Schauder Embeddings on Bounded Domains -/

section SmoothToSchauderEmbeddings

variable {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}

private lemma le_max_rpow_mul_rpow {d B γ : ℝ} (hd : 0 ≤ d) (hdB : d ≤ B) (hγ : γ ≤ 1) :
    d ≤ max 1 (B ^ (1 - γ)) * d ^ γ := by
  rcases hd.eq_or_lt with rfl | hpos
  · exact mul_nonneg (le_max_of_le_left zero_le_one) (Real.rpow_nonneg le_rfl γ)
  · simpa using rpow_le_max_rpow_mul_rpow hpos hdB hγ

/-- Smooth-to-Hölder embedding on bounded Euclidean sets: every $f \in C^1(\mathbb{R}^n)$
belongs to $C^\theta(\overline{\Omega})$ for $\theta \in (0, 1)$ whenever
$\Omega \subseteq \mathbb{R}^n$ is bounded. -/
theorem MemSpatialHolder.of_contDiff {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1)
    (hΩ : Bornology.IsBounded Ω) {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : ContDiff ℝ 1 f) :
    MemSpatialHolder θ Ω f := by
  rw [memSpatialHolder_iff]; refine ⟨hθ0, hθ1, hf.continuous.continuousOn, ?_⟩
  obtain ⟨R, _, hR⟩ := hΩ.closure.exists_pos_norm_le
  set B := Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R
  have hsub_B : closure Ω ⊆ B := fun x hx ↦ by
    rw [Metric.mem_closedBall, dist_zero_right]; exact hR x hx
  have hK : IsCompact B := isCompact_closedBall 0 R
  have hconv : Convex ℝ B := convex_closedBall 0 R
  obtain ⟨M₀, hM₀⟩ := hK.exists_bound_of_continuousOn hf.continuous.continuousOn
  obtain ⟨M₁, hM₁⟩ := hK.exists_bound_of_continuousOn
    (hf.continuous_fderiv one_ne_zero).continuousOn
  set L := max M₁ 0
  have hlip : ∀ x ∈ B, ∀ y ∈ B, |f x - f y| ≤ L * ‖x - y‖ := fun x hx y hy ↦ by
    have hmv := hconv.norm_image_sub_le_of_norm_fderiv_le (f := f) (C := L)
      (fun z _ ↦ hf.differentiable one_ne_zero z)
      (fun z hz ↦ (hM₁ z hz).trans (le_max_left _ _)) hy hx
    rwa [Real.norm_eq_abs] at hmv
  rw [spatialHolderENorm_apply]
  refine ENNReal.add_lt_top.mpr ⟨?_, ?_⟩
  · rw [spatialC0ENorm_apply]
    refine lt_of_le_of_lt (iSup₂_le fun x hx ↦ ENNReal.ofReal_le_ofReal ?_)
      (ENNReal.ofReal_lt_top (r := M₀))
    simpa [Real.norm_eq_abs] using hM₀ x (hsub_B hx)
  · set C₁ := L * max 1 ((2 * R) ^ (1 - θ))
    refine lt_of_le_of_lt (iSup₂_le fun x hx ↦ iSup₂_le fun y hy ↦ ENNReal.ofReal_le_ofReal ?_)
      (ENNReal.ofReal_lt_top (r := C₁))
    have hpos : 0 < ‖x - y‖ ^ θ :=
      Real.rpow_pos_of_pos (norm_sub_pos_iff.mpr (Ne.symm hy.2)) θ
    rw [div_le_iff₀ hpos]
    have hdiam : ‖x - y‖ ≤ 2 * R := by linarith [norm_sub_le x y, hR x hx, hR y hy.1]
    calc |f x - f y|
      _ ≤ L * ‖x - y‖ := hlip x (hsub_B hx) y (hsub_B hy.1)
      _ ≤ L * (max 1 ((2 * R) ^ (1 - θ)) * ‖x - y‖ ^ θ) :=
          mul_le_mul_of_nonneg_left (le_max_rpow_mul_rpow (norm_nonneg _) hdiam hθ1.le)
            (le_max_right _ _)
      _ = C₁ * ‖x - y‖ ^ θ := by dsimp [C₁]; ring

/-- Smooth-to-Schauder embedding on bounded Euclidean sets: every $v \in C^3(\mathbb{R}^n)$
belongs to $C^{2,\theta}(\overline{\Omega})$ for $\theta \in (0, 1)$ whenever
$\Omega \subseteq \mathbb{R}^n$ is bounded. -/
theorem MemSpatialC2Holder.of_contDiff {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1)
    (hΩ : Bornology.IsBounded Ω) {v : EuclideanSpace ℝ (Fin n) → ℝ} (hv : ContDiff ℝ 3 v) :
    MemSpatialC2Holder θ Ω v := by
  have hgrad_c2 : ContDiff ℝ 2 (gradient v) := contDiff_gradient (k := 2) hv
  have hgrad_i : ∀ i : Fin n, ContDiff ℝ 1 (fun x ↦ gradient v x i) := fun i ↦
    ((EuclideanSpace.proj i : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ).contDiff.comp hgrad_c2).of_le
      (by norm_num)
  have hsec_ij : ∀ i j : Fin n, ContDiff ℝ 1 (spatialSecondPartial i j v) := fun i j ↦ by
    have hgj : ContDiff ℝ 2 (fun y ↦ gradient v y j) :=
      (EuclideanSpace.proj j : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ).contDiff.comp hgrad_c2
    rw [spatialSecondPartial_def]
    exact (hgj.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const
  rw [memSpatialC2Holder_iff]; refine ⟨hθ0, hθ1, hv.of_le (by norm_num), ?_⟩
  rw [spatialC2HolderENorm_apply]
  refine ENNReal.add_lt_top.mpr ⟨ENNReal.add_lt_top.mpr
    ⟨(memSpatialHolder_iff.mp
      (MemSpatialHolder.of_contDiff hθ0 hθ1 hΩ (hv.of_le (by norm_num)))).2.2.2,
      ENNReal.sum_lt_top.mpr fun i _ ↦
        (memSpatialHolder_iff.mp (MemSpatialHolder.of_contDiff hθ0 hθ1 hΩ (hgrad_i i))).2.2.2⟩,
    ENNReal.sum_lt_top.mpr fun i _ ↦ ENNReal.sum_lt_top.mpr fun j _ ↦
      (memSpatialHolder_iff.mp (MemSpatialHolder.of_contDiff hθ0 hθ1 hΩ (hsec_ij i j))).2.2.2⟩

private lemma exists_spacetime_lip_bounds {T : ℝ} (hΩ : Bornology.IsBounded Ω)
    {u : ParabolicSpaceTime (EuclideanSpace ℝ (Fin n)) → ℝ}
    (hu : ContDiff ℝ 1 (u ∘ coordsHomeomorph.symm)) :
    ∃ M₀ L R : ℝ, 0 ≤ M₀ ∧ 0 ≤ L ∧
      (∀ x ∈ closure Ω, ‖x‖ ≤ R) ∧
      (∀ x ∈ closure Ω, ∀ t ∈ Icc (0 : ℝ) T, |u (ofCoords x t)| ≤ M₀) ∧
      (∀ x ∈ closure Ω, ∀ y ∈ closure Ω, ∀ t ∈ Icc (0 : ℝ) T,
        |u (ofCoords x t) - u (ofCoords y t)| ≤ L * ‖x - y‖) ∧
      (∀ x ∈ closure Ω, ∀ t ∈ Icc (0 : ℝ) T, ∀ s ∈ Icc (0 : ℝ) T,
        |u (ofCoords x t) - u (ofCoords x s)| ≤ L * |t - s|) := by
  let F : EuclideanSpace ℝ (Fin n) × ℝ → ℝ := u ∘ coordsHomeomorph.symm
  have hF_eq : ∀ x t, F (x, t) = u (ofCoords x t) := fun x t ↦ by
    simp [F, coordsHomeomorph_symm_apply]
  obtain ⟨R, _, hR⟩ := hΩ.closure.exists_pos_norm_le
  set K : Set (EuclideanSpace ℝ (Fin n) × ℝ) := Metric.closedBall 0 R ×ˢ Icc 0 T
  have hK : IsCompact K := (isCompact_closedBall 0 R).prod isCompact_Icc
  have hconv : Convex ℝ K := (convex_closedBall 0 R).prod (convex_Icc 0 T)
  have hsub : ∀ x ∈ closure Ω, ∀ t ∈ Icc (0 : ℝ) T, (x, t) ∈ K := fun x hx t ht ↦
    ⟨by rw [Metric.mem_closedBall, dist_zero_right]; exact hR x hx, ht⟩
  obtain ⟨M₀, hM₀⟩ := hK.exists_bound_of_continuousOn hu.continuous.continuousOn
  obtain ⟨M₁, hM₁⟩ := hK.exists_bound_of_continuousOn
    (hu.continuous_fderiv one_ne_zero).continuousOn
  set L := max M₁ 0
  have hmv : ∀ z ∈ K, ∀ w ∈ K, |F z - F w| ≤ L * ‖z - w‖ := fun z hz w hw ↦ by
    have h := hconv.norm_image_sub_le_of_norm_fderiv_le (f := F) (C := L)
      (fun p _ ↦ hu.differentiable one_ne_zero p)
      (fun p hp ↦ (hM₁ p hp).trans (le_max_left _ _)) hw hz
    rwa [Real.norm_eq_abs] at h
  refine ⟨max M₀ 0, L, R, le_max_right _ _, le_max_right _ _, hR, fun x hx t ht ↦ ?_,
    fun x hx y hy t ht ↦ ?_, fun x hx t ht s hs ↦ ?_⟩
  · have hb := hM₀ (x, t) (hsub x hx t ht)
    rw [Real.norm_eq_abs, Function.comp_apply, coordsHomeomorph_symm_apply] at hb
    exact hb.trans (le_max_left M₀ 0)
  · have h := hmv (x, t) (hsub x hx t ht) (y, t) (hsub y hy t ht)
    have hn : ‖((x, t) : EuclideanSpace ℝ (Fin n) × ℝ) - (y, t)‖ = ‖x - y‖ := by
      simp [Prod.norm_def]
    simpa [hF_eq, hn] using h
  · have h := hmv (x, t) (hsub x hx t ht) (x, s) (hsub x hx s hs)
    have hn : ‖((x, t) : EuclideanSpace ℝ (Fin n) × ℝ) - (x, s)‖ = |t - s| := by
      simp [Prod.norm_def, Real.norm_eq_abs]
    simpa [hF_eq, hn] using h

/-- Smooth-to-parabolic-Hölder embedding on bounded spatial sets: every space-time function $u$
whose coordinate representation `u ∘ coordsHomeomorph.symm` lies in
$C^1(\mathbb{R}^n \times \mathbb{R})$ belongs to $C^{\delta, \delta/2}(\overline{Q_T})$ for
$\delta \in (0, 1)$ and $T > 0$ whenever $\Omega \subseteq \mathbb{R}^n$ is bounded. -/
theorem MemParabolicHolder.of_contDiff {δ T : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) (hT : 0 < T)
    (hΩ : Bornology.IsBounded Ω) {u : ParabolicSpaceTime (EuclideanSpace ℝ (Fin n)) → ℝ}
    (hu : ContDiff ℝ 1 (u ∘ coordsHomeomorph.symm)) :
    MemParabolicHolder δ Ω T u := by
  obtain ⟨M₀, L, R, hM₀_nn, hL_nn, hR, hsup, hsp_lip, htm_lip⟩ :=
    exists_spacetime_lip_bounds (T := T) hΩ hu
  set B_sp := L * max 1 ((2 * R) ^ (1 - δ))
  set B_tm := L * max 1 (T ^ (1 - δ / 2))
  have hB_sp_nn : 0 ≤ B_sp := by positivity
  have hB_tm_nn : 0 ≤ B_tm := by positivity
  refine memParabolicHolder_of_spatial_and_time_rpow hδ0 hδ1 hT hM₀_nn hB_sp_nn hB_tm_nn
    hsup (fun x hx y hy t ht ↦ ?_) (fun x hx t ht s hs ↦ ?_)
  · have hdiam : ‖x - y‖ ≤ 2 * R := by linarith [norm_sub_le x y, hR x hx, hR y hy]
    calc |u (ofCoords x t) - u (ofCoords y t)|
      _ ≤ L * ‖x - y‖ := hsp_lip x hx y hy t ht
      _ ≤ L * (max 1 ((2 * R) ^ (1 - δ)) * ‖x - y‖ ^ δ) :=
          mul_le_mul_of_nonneg_left (le_max_rpow_mul_rpow (norm_nonneg _) hdiam hδ1.le) hL_nn
      _ = B_sp * ‖x - y‖ ^ δ := by rw [← mul_assoc]
  · have hle_T : |t - s| ≤ T := abs_le.mpr ⟨by linarith [ht.1, hs.2], by linarith [ht.2, hs.1]⟩
    calc |u (ofCoords x t) - u (ofCoords x s)|
      _ ≤ L * |t - s| := htm_lip x hx t ht s hs
      _ ≤ L * (max 1 (T ^ (1 - δ / 2)) * |t - s| ^ (δ / 2)) := mul_le_mul_of_nonneg_left
            (le_max_rpow_mul_rpow (abs_nonneg _) hle_T (by linarith)) hL_nn
      _ = B_tm * |t - s| ^ (δ / 2) := by rw [← mul_assoc]

private lemma contDiff_spacetime_dir {k : ℕ} {F : EuclideanSpace ℝ (Fin n) × ℝ → ℝ}
    (hF : ContDiff ℝ (k + 1 : ℕ) F) (v : EuclideanSpace ℝ (Fin n) × ℝ) :
    ContDiff ℝ k (fun z : EuclideanSpace ℝ (Fin n) × ℝ ↦ fderiv ℝ F z v) :=
  (hF.fderiv_right (m := k) (by exact_mod_cast le_rfl)).clm_apply contDiff_const

private lemma parabolicSpatialGrad_comp_coordsHomeomorph_symm
    {u : ParabolicSpaceTime (EuclideanSpace ℝ (Fin n)) → ℝ}
    (hu : Differentiable ℝ (u ∘ coordsHomeomorph.symm)) (i : Fin n) :
    (fun p ↦ parabolicSpatialGrad u p i) ∘ coordsHomeomorph.symm =
      fun z ↦ fderiv ℝ (u ∘ coordsHomeomorph.symm) z (EuclideanSpace.single i 1, (0 : ℝ)) := by
  ext z
  simp only [Function.comp_apply, coordsHomeomorph_symm_apply, parabolicSpatialGrad_apply,
    space_ofCoords, time_ofCoords, gradient_apply_eq_fderiv]
  have hfun : (fun y : EuclideanSpace ℝ (Fin n) ↦ u (ofCoords y z.2)) =
      (u ∘ coordsHomeomorph.symm) ∘ fun y ↦ (y, z.2) :=
    funext fun y ↦ by simp [coordsHomeomorph_symm_apply]
  have hcomp : HasFDerivAt ((u ∘ coordsHomeomorph.symm) ∘ fun y ↦ (y, z.2))
      ((fderiv ℝ (u ∘ coordsHomeomorph.symm) z).comp
        ((ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))).prod 0)) z.1 :=
    (hu z).hasFDerivAt.comp z.1 ((hasFDerivAt_id z.1).prodMk (hasFDerivAt_const z.2 z.1))
  rw [hfun, hcomp.fderiv]; simp

private lemma parabolicSpatialSecondPartial_comp_coordsHomeomorph_symm
    {u : ParabolicSpaceTime (EuclideanSpace ℝ (Fin n)) → ℝ}
    (hu : ContDiff ℝ 2 (u ∘ coordsHomeomorph.symm)) (i j : Fin n) :
    parabolicSpatialSecondPartial i j u ∘ coordsHomeomorph.symm =
      fun z ↦ fderiv ℝ ((fun p ↦ parabolicSpatialGrad u p j) ∘ coordsHomeomorph.symm) z
        (EuclideanSpace.single i 1, (0 : ℝ)) := by
  let g : ParabolicSpaceTime (EuclideanSpace ℝ (Fin n)) → ℝ :=
    fun p ↦ parabolicSpatialGrad u p j
  have hg_c1 : ContDiff ℝ (1 : ℕ) (g ∘ coordsHomeomorph.symm) := by
    dsimp only [g]
    rw [parabolicSpatialGrad_comp_coordsHomeomorph_symm
      ((hu.of_le (by norm_num)).differentiable one_ne_zero) j]
    exact contDiff_spacetime_dir (k := 1) hu _
  ext z
  have h1 := congrFun
    (parabolicSpatialGrad_comp_coordsHomeomorph_symm (hg_c1.differentiable one_ne_zero) i) z
  simpa only [Function.comp_apply, coordsHomeomorph_symm_apply,
    parabolicSpatialSecondPartial_apply, spatialSecondPartial_apply, parabolicSpatialGrad_apply,
    space_ofCoords, time_ofCoords, gradient_apply_eq_fderiv, g] using h1

private lemma parabolicTimeDeriv_comp_coordsHomeomorph_symm
    {u : ParabolicSpaceTime (EuclideanSpace ℝ (Fin n)) → ℝ}
    (hu : Differentiable ℝ (u ∘ coordsHomeomorph.symm)) :
    parabolicTimeDeriv u ∘ coordsHomeomorph.symm =
      fun z ↦ fderiv ℝ (u ∘ coordsHomeomorph.symm) z ((0 : EuclideanSpace ℝ (Fin n)), (1 : ℝ)) := by
  ext z
  simp only [Function.comp_apply, coordsHomeomorph_symm_apply, parabolicTimeDeriv_apply,
    space_ofCoords, time_ofCoords]
  have hfun : (fun s : ℝ ↦ u (ofCoords z.1 s)) =
      (u ∘ coordsHomeomorph.symm) ∘ fun s ↦ (z.1, s) :=
    funext fun s ↦ by simp [coordsHomeomorph_symm_apply]
  have hd : HasDerivAt ((u ∘ coordsHomeomorph.symm) ∘ fun s ↦ (z.1, s))
      (fderiv ℝ (u ∘ coordsHomeomorph.symm) z ((0 : EuclideanSpace ℝ (Fin n)), (1 : ℝ))) z.2 :=
    (hu z).hasFDerivAt.comp_hasDerivAt z.2
      (HasDerivAt.prodMk (hasDerivAt_const z.2 z.1) (hasDerivAt_id z.2))
  rw [hfun]; exact hd.deriv

private lemma continuousOn_of_continuous_comp_coordsHomeomorph_symm {T : ℝ}
    {w : ParabolicSpaceTime (EuclideanSpace ℝ (Fin n)) → ℝ}
    (hw : Continuous (w ∘ coordsHomeomorph.symm)) :
    ContinuousOn w (closure (parabolicCylinder Ω T)) := by
  have hfun : w = (w ∘ coordsHomeomorph.symm) ∘ coordsHomeomorph := funext fun p ↦ by simp
  rw [hfun]; exact (hw.comp coordsHomeomorph.continuous).continuousOn

/-- Smooth-to-parabolic-Schauder embedding on bounded spatial sets: every space-time function $u$
whose coordinate representation `u ∘ coordsHomeomorph.symm` lies in
$C^3(\mathbb{R}^n \times \mathbb{R})$ belongs to
$C^{2+\delta, 1+\delta/2}(\overline{Q_T})$ for $\delta \in (0, 1)$ and $T > 0$ whenever
$\Omega \subseteq \mathbb{R}^n$ is bounded. -/
theorem MemParabolicC21Holder.of_contDiff {δ T : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) (hT : 0 < T)
    (hΩ : Bornology.IsBounded Ω) {u : ParabolicSpaceTime (EuclideanSpace ℝ (Fin n)) → ℝ}
    (hu : ContDiff ℝ 3 (u ∘ coordsHomeomorph.symm)) :
    MemParabolicC21Holder δ Ω T u := by
  have hu2 : ContDiff ℝ 2 (u ∘ coordsHomeomorph.symm) := hu.of_le (by norm_num)
  have hu1 : ContDiff ℝ 1 (u ∘ coordsHomeomorph.symm) := hu.of_le (by norm_num)
  have hu_diff : Differentiable ℝ (u ∘ coordsHomeomorph.symm) := hu1.differentiable one_ne_zero
  have hgrad_c2 :
      ∀ i : Fin n, ContDiff ℝ 2 ((fun p ↦ parabolicSpatialGrad u p i) ∘ coordsHomeomorph.symm) :=
    fun i ↦ by
      rw [parabolicSpatialGrad_comp_coordsHomeomorph_symm hu_diff i]
      exact contDiff_spacetime_dir (k := 2) hu _
  have hgrad_c1 :
      ∀ i : Fin n, ContDiff ℝ 1 ((fun p ↦ parabolicSpatialGrad u p i) ∘ coordsHomeomorph.symm) :=
    fun i ↦ (hgrad_c2 i).of_le (by norm_num)
  have hsec_c1 : ∀ i j : Fin n,
      ContDiff ℝ 1 (parabolicSpatialSecondPartial i j u ∘ coordsHomeomorph.symm) :=
    fun i j ↦ by
      rw [parabolicSpatialSecondPartial_comp_coordsHomeomorph_symm hu2 i j]
      exact contDiff_spacetime_dir (k := 1) (hgrad_c2 j) _
  have hdt_c1 : ContDiff ℝ 1 (parabolicTimeDeriv u ∘ coordsHomeomorph.symm) := by
    rw [parabolicTimeDeriv_comp_coordsHomeomorph_symm hu_diff]
    exact (contDiff_spacetime_dir (k := 2) hu _).of_le (by norm_num)
  have hg_time_lt : ∀ i : Fin n, parabolicGradTimeENorm δ Ω T i u < ⊤ := fun i ↦ by
    obtain ⟨_, L, _, _, hL_nn, _, _, _, htm_lip⟩ :=
      exists_spacetime_lip_bounds (T := T) hΩ (hgrad_c1 i)
    set C_t := L * max 1 (T ^ (1 - (1 + δ) / 2))
    rw [parabolicGradTimeENorm_apply]
    refine lt_of_le_of_lt (iSup₂_le fun x hx ↦ iSup₂_le fun t ht ↦ iSup₂_le fun s hs ↦
      ENNReal.ofReal_le_ofReal ?_) (ENNReal.ofReal_lt_top (r := C_t))
    have hpos : 0 < |t - s| ^ ((1 + δ) / 2) :=
      Real.rpow_pos_of_pos (abs_sub_pos.mpr (Ne.symm hs.2)) _
    rw [div_le_iff₀ hpos]
    have hle_T : |t - s| ≤ T :=
      abs_le.mpr ⟨by linarith [ht.1, hs.1.2], by linarith [ht.2, hs.1.1]⟩
    calc |parabolicSpatialGrad u (ofCoords x t) i - parabolicSpatialGrad u (ofCoords x s) i|
      _ ≤ L * |t - s| := htm_lip x hx t ht s hs.1
      _ ≤ L * (max 1 (T ^ (1 - (1 + δ) / 2)) * |t - s| ^ ((1 + δ) / 2)) :=
          mul_le_mul_of_nonneg_left
            (le_max_rpow_mul_rpow (abs_nonneg _) hle_T (by linarith)) hL_nn
      _ = C_t * |t - s| ^ ((1 + δ) / 2) := by rw [← mul_assoc]
  rw [memParabolicC21Holder_iff]
  refine ⟨hδ0, hδ1, hT,
    fun t _ ↦ by
      have hfun : (fun x ↦ u (ofCoords x t)) = (u ∘ coordsHomeomorph.symm) ∘ fun x ↦ (x, t) :=
        funext fun x ↦ by simp [coordsHomeomorph_symm_apply]
      rw [hfun]; exact hu2.comp (contDiff_id.prodMk contDiff_const),
    fun x _ t _ ↦ by
      have hfun : (fun s ↦ u (ofCoords x s)) = (u ∘ coordsHomeomorph.symm) ∘ fun s ↦ (x, s) :=
        funext fun s ↦ by simp [coordsHomeomorph_symm_apply]
      rw [hfun]
      exact ((hu_diff (x, t)).hasFDerivAt.comp_hasDerivAt t
        (HasDerivAt.prodMk (hasDerivAt_const t x) (hasDerivAt_id t))).differentiableAt,
    continuousOn_of_continuous_comp_coordsHomeomorph_symm hu1.continuous,
    fun i ↦ continuousOn_of_continuous_comp_coordsHomeomorph_symm (hgrad_c1 i).continuous,
    fun i j ↦ continuousOn_of_continuous_comp_coordsHomeomorph_symm (hsec_c1 i j).continuous,
    continuousOn_of_continuous_comp_coordsHomeomorph_symm hdt_c1.continuous, ?_⟩
  rw [parabolicC21HolderENorm_apply]
  refine ENNReal.add_lt_top.mpr
    ⟨ENNReal.add_lt_top.mpr
      ⟨ENNReal.add_lt_top.mpr
        ⟨(memParabolicHolder_iff.mp (MemParabolicHolder.of_contDiff hδ0 hδ1 hT hΩ hu1)).2.2.2,
          ENNReal.sum_lt_top.mpr fun i _ ↦ ENNReal.add_lt_top.mpr
            ⟨(memParabolicHolder_iff.mp
              (MemParabolicHolder.of_contDiff hδ0 hδ1 hT hΩ (hgrad_c1 i))).2.2.2,
              hg_time_lt i⟩⟩,
        ENNReal.sum_lt_top.mpr fun i _ ↦ ENNReal.sum_lt_top.mpr fun j _ ↦
          (memParabolicHolder_iff.mp
            (MemParabolicHolder.of_contDiff hδ0 hδ1 hT hΩ (hsec_c1 i j))).2.2.2⟩,
      (memParabolicHolder_iff.mp (MemParabolicHolder.of_contDiff hδ0 hδ1 hT hΩ hdt_c1)).2.2.2⟩

/-- Smooth-to-parametric-elliptic-Schauder embedding on bounded spatial sets: every space-time
function $V$ whose coordinate representation `V ∘ coordsHomeomorph.symm` lies in
$C^3(\mathbb{R}^n \times \mathbb{R})$ belongs to $C^{2+\theta, \theta/2}(\overline{Q_T})$
(`MemParametricEllipticC2Holder`) for $\theta \in (0, 1)$ and $T > 0$ whenever
$\Omega \subseteq \mathbb{R}^n$ is bounded. -/
theorem MemParametricEllipticC2Holder.of_contDiff {θ T : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1)
    (hT : 0 < T) (hΩ : Bornology.IsBounded Ω)
    {V : ParabolicSpaceTime (EuclideanSpace ℝ (Fin n)) → ℝ}
    (hV : ContDiff ℝ 3 (V ∘ coordsHomeomorph.symm)) :
    MemParametricEllipticC2Holder θ Ω T V := by
  have hc21 := MemParabolicC21Holder.of_contDiff hθ0 hθ1 hT hΩ hV
  refine memParametricEllipticC2Holder_iff.mpr ⟨hθ0, hθ1, hT, fun t _ ↦ ?_,
    hc21.memParabolicHolder, hc21.memParabolicHolder_grad, hc21.memParabolicHolder_secondPartial⟩
  have hfun : (fun x ↦ V (ofCoords x t)) = (V ∘ coordsHomeomorph.symm) ∘ fun x ↦ (x, t) :=
    funext fun x ↦ by simp [coordsHomeomorph_symm_apply]
  rw [hfun]
  exact MemSpatialC2Holder.of_contDiff hθ0 hθ1 hΩ (hV.comp (contDiff_id.prodMk contDiff_const))

end SmoothToSchauderEmbeddings

end TauCeti.PDE
