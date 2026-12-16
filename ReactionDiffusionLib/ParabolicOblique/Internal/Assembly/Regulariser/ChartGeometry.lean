/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.ParabolicOblique.Internal.Assembly.Estimate.LemmaC
public import ReactionDiffusionLib.ParabolicOblique.Internal.Assembly.Estimate.RobinPiece
public import ReactionDiffusionLib.ParabolicOblique.Internal.Assembly.Estimate.OperatorPullback
public import ReactionDiffusionLib.ParabolicOblique.Internal.Assembly.Lift.FlatLift
public import ReactionDiffusionLib.ParabolicOblique.Internal.Assembly.Regulariser.BackTransport
public import ReactionDiffusionLib.ParabolicOblique.Internal.Assembly.Regulariser.SymmetricCutoff
public import ReactionDiffusionLib.ParabolicOblique.Internal.Assembly.Regulariser.BackBoundary
public import ReactionDiffusionLib.ParabolicOblique.Internal.Flatten.PackageCentre
public import ReactionDiffusionLib.ParabolicOblique.Internal.HalfSpaceOblique.Step4Unif

/-!
# The chart interface of the regulariser

Gauge bounds on one box, a reflection-symmetric chart gauge cut-off, the regulariser from
charts meeting the boundary, and the chart interface from per-box geometry.

Sections, in dependency order (each keeps its own docstring, `open`s and
`variable`s):

* Gauge and straightening bounds on the flat set of one box
* A reflection-symmetric chart gauge cut-off
* The back-transport chart interface from per-box geometry
* The regulariser from charts meeting the boundary
* The regulariser input with a chart-dependent ellipticity constant
* The regulariser input of the provider from a uniform chart interface
* The chart set, the margin set and the spatial cut-off of a flattening chart pair
* The chart interface from per-box geometry, without the spatial cut-off

## References

* N. V. Krylov, *Lectures on Elliptic and Parabolic Equations in Sobolev Spaces*, Graduate
  Studies in Mathematics 96, AMS, 2008.
-/

/-!
## Gauge and straightening bounds on the flat set of one box

Inputs of `backTransportData_of_chart` that only use the inverse gauge
`g = invGauge ψ_g m η` where its cut-off is `1`, and the oscillation of the straightening:

* `invGauge_eq_exp_of_eq_one`, **`invGauge_ne_zero_of_eq_one`** (the `hg0` input when `η ≡ 1`
  on `E`), **`abs_inv_invGauge_le`** (`|g⁻¹| ≤ exp(|y_0| K_m ∫|ψ_g|)` where `η = 1`: the `hginv`
  input, uniform on bounded flat sets);
* **`norm_straightenGlobD_sub_two_le`**: the oscillation `‖DΦ̃(w₀) − DΦ̃(y)‖` of the
  straightening between two points of its normalisation cylinder (the `εs` of
  `abs_pushA_spA_sub_le`), from `norm_straightenGlobD_sub_le`.

### References

* N. V. Krylov, *Lectures on Elliptic and Parabolic Equations in Sobolev Spaces*, GSM 96,
  §8.5 (flattening the boundary).
-/

@[expose] public section

namespace ReactionDiffusionLib.ParabolicOblique.Assembly

open MeasureTheory Set ReactionDiffusionLib.ParabolicOblique.BoundaryStraightening

variable {n : ℕ}

/-- Where the cut-off is `1`, the inverse gauge is a pure exponential. -/
theorem invGauge_eq_exp_of_eq_one {ψg : ℝ × (Fin n → ℝ) → ℝ}
    {m : ℝ × EuclideanSpace ℝ (Fin n) → ℝ} {η : ℝ × (Fin (n + 1) → ℝ) → ℝ}
    {y : ℝ × (Fin (n + 1) → ℝ)} (hη : η y = 1) :
    invGauge ψg m η y =
      Real.exp (extProd ψg (fun q => -m (q.1, WithLp.toLp 2 q.2)) (splitMap 0 y)) := by
  simp [invGauge, robinMul, extExpMul, hη]

/-- **`hg0`**: the inverse gauge does not vanish where its cut-off is `1`. -/
theorem invGauge_ne_zero_of_eq_one {ψg : ℝ × (Fin n → ℝ) → ℝ}
    {m : ℝ × EuclideanSpace ℝ (Fin n) → ℝ} {η : ℝ × (Fin (n + 1) → ℝ) → ℝ}
    {y : ℝ × (Fin (n + 1) → ℝ)} (hη : η y = 1) : invGauge ψg m η y ≠ 0 := by
  rw [invGauge_eq_exp_of_eq_one hη]
  exact (Real.exp_pos _).ne'

/-- **`hginv`**: where the cut-off is `1`, `|g⁻¹| ≤ exp(|y_0| K_m ∫ |ψ_g|)`. -/
theorem abs_inv_invGauge_le {θ Km Lm Hm : ℝ} {m : ℝ × EuclideanSpace ℝ (Fin n) → ℝ}
    (hm : IsBoundaryCoeff θ Km Lm Hm m) (hLm : 0 ≤ Lm) {ψg : ℝ × (Fin n → ℝ) → ℝ}
    (hψg : Continuous ψg) (hψgc : HasCompactSupport ψg) {η : ℝ × (Fin (n + 1) → ℝ) → ℝ}
    {y : ℝ × (Fin (n + 1) → ℝ)} (hη : η y = 1) :
    |(invGauge ψg m η y)⁻¹| ≤ Real.exp (|y.2 0| * (Km * ∫ q, |ψg q|)) := by
  have hm' := isBoundaryCoeff_neg (isBoundaryCoeff_comp_toLp hm hLm)
  rw [invGauge_eq_exp_of_eq_one hη, ← Real.exp_neg, abs_of_pos (Real.exp_pos _)]
  refine Real.exp_le_exp.2 ((neg_le_abs _).trans ?_)
  rw [extProd, abs_mul, splitMap_apply]
  exact mul_le_mul_of_nonneg_left (abs_scaleMollify_le hm' hψg hψgc _ _ _) (abs_nonneg _)

/-- **Two-point oscillation of the straightening derivative** inside its normalisation
cylinder. -/
theorem norm_straightenGlobD_sub_two_le {ψ V1 : ℝ × EuclideanSpace ℝ (Fin n) → ℝ}
    {V' : Fin n → ℝ × EuclideanSpace ℝ (Fin n) → ℝ} {θ C r τ t₀ : ℝ}
    {y₀ : EuclideanSpace ℝ (Fin n)}
    (hC : ∀ (t : ℝ) (x : Fin (n + 1) → ℝ), |t - t₀| ≤ τ → dist x (finBdry y₀) < r →
      ‖straightenGlobD ψ V1 V' r τ t₀ y₀ t x - straightenA ψ V1 V' t₀ y₀‖ ≤
        C * (‖x - finBdry y₀‖ + |t - t₀| ^ θ))
    {w y : ℝ × (Fin (n + 1) → ℝ)} (hw : |w.1 - t₀| ≤ τ ∧ dist w.2 (finBdry y₀) < r)
    (hy : |y.1 - t₀| ≤ τ ∧ dist y.2 (finBdry y₀) < r) :
    ‖straightenGlobD ψ V1 V' r τ t₀ y₀ w.1 w.2 - straightenGlobD ψ V1 V' r τ t₀ y₀ y.1 y.2‖ ≤
      C * (‖w.2 - finBdry y₀‖ + |w.1 - t₀| ^ θ) + C * (‖y.2 - finBdry y₀‖ + |y.1 - t₀| ^ θ) := by
  have h1 := hC w.1 w.2 hw.1 hw.2
  have h2 := hC y.1 y.2 hy.1 hy.2
  calc _ = ‖(straightenGlobD ψ V1 V' r τ t₀ y₀ w.1 w.2 - straightenA ψ V1 V' t₀ y₀) -
        (straightenGlobD ψ V1 V' r τ t₀ y₀ y.1 y.2 - straightenA ψ V1 V' t₀ y₀)‖ := by
          congr 1; abel
    _ ≤ _ := (norm_sub_le _ _).trans (add_le_add h1 h2)

end ReactionDiffusionLib.ParabolicOblique.Assembly

end

/-!
## A reflection-symmetric chart gauge cut-off

Boundary pieces of the lattice regulariser, the cut-off `η` of the inverse Robin gauge
`g = η e^{−y_0 E_ψ m}` used by the back-transport (`backTransportData_of_chart`). That lemma
needs `η ∈ C²`, compact support, `η = 0` on `{|y_0| ≥ 1}` and `D_0 η = 0` on `{y_0 = 0}`, so
that `D_0 g + m g = 0` on the boundary. The chart gauge `chartGauge n a` of `GaugeChoice` is
built from a bump on the sup-norm space `ℝ × ℝ^{n+1}` that is only symmetric under `z ↦ −z`,
so its `D_0` need not vanish on `{y_0 = 0}`. Here the space-time factor is replaced by the
product bump `kerZ(2z) = b(2t) ∏_i b(2y_i)` of `FlatCutoff` (`b` even), which is symmetric under
every reflection `y_k ↦ −y_k`:

  `η_a(z) = χ(z_0 − a_0) · kerZ(2(z − a))`   (`chartGaugeSym n a`, base point `a` with `a_0 = 0`).

Then `η_a ∘ ρ_0 = η_a` (`ρ_0` the reflection `y_0 ↦ −y_0`), hence `D_0 η_a = 0` on `{y_0 = 0}`
(`dX_chartGaugeSym_zero`), `η_a = 1` on the open sup ball `B_{1/4}(a)`, `η_a = 0` for
`‖z‖ > 1/2 + ‖a‖` and for `|y_0| ≥ 1`, and one bound `B`, depending only on
`θ, K_m, L_m, H_m, ψ`, bounds the gauge of every `m ∈ M_θ(K_m, L_m, H_m)` and of `−m` for every
base point (`exists_chartGaugeSym`, from `exists_isRobinGaugeBound_unif` and the translation
invariance `translate_cut_bounds`, as for `exists_chartGauge`).

`exists_chartGaugeSym_inputs` packages the gauge inputs of `backTransportData_of_chart`
(`hη`, `hηR`, `hηk`, `hη0`, `hgc`, `hgB`, `hgt`, `hgx`, `hgxx`, `bgt`, `bgx`, `bgxx`) with
`BG = B₁ = B`, and, on `B_{1/4}(a)`, `hg0` and `hginv` with `B_inv = exp(K_m ∫ |ψ|)`: all
uniform in the base point, hence uniform over the boxes of a chart.

### References

* N. V. Krylov, *Lectures on Elliptic and Parabolic Equations in Sobolev Spaces*, GSM 96,
  §8.5 (flattening the boundary).
-/

@[expose] public section

namespace ReactionDiffusionLib.ParabolicOblique.Assembly

open MeasureTheory Set Metric Function ReactionDiffusionLib.Krylov
  ReactionDiffusionLib.ParabolicOblique.BoundaryStraightening
open ReactionDiffusionLib.ParabolicOblique.HalfSpaceNeumann (reflZ)
open scoped ENNReal NNReal ContDiff

variable {n : ℕ}

/-- The reflection-symmetric space-time bump `kerZ(2z)`: `1` on `B̄_{1/4}(0)`, `0` off
`B_{1/2}(0)` (sup norm). -/
noncomputable def gaugeBumpSym (n : ℕ) (z : ℝ × (Fin (n + 1) → ℝ)) : ℝ :=
  kerZ ((2 : ℝ) • z)

theorem contDiff_gaugeBumpSym : ContDiff ℝ 2 (gaugeBumpSym n) :=
  contDiff_infty.1 (contDiff_kerZ.comp (contDiff_const_smul (2 : ℝ))) 2

theorem norm_two_smul_eq (z : ℝ × (Fin (n + 1) → ℝ)) : ‖(2 : ℝ) • z‖ = 2 * ‖z‖ := by
  rw [norm_smul, Real.norm_eq_abs, abs_two]

theorem gaugeBumpSym_far {z : ℝ × (Fin (n + 1) → ℝ)} (hz : 1 / 2 < ‖z‖) :
    gaugeBumpSym n z = 0 :=
  kerZ_eq_zero (by rw [norm_two_smul_eq]; linarith)

theorem gaugeBumpSym_eq_one {z : ℝ × (Fin (n + 1) → ℝ)} (hz : ‖z‖ ≤ 1 / 4) :
    gaugeBumpSym n z = 1 :=
  kerZ_eq_one (by rw [norm_two_smul_eq]; linarith)

theorem gaugeBumpSym_reflZ (z : ℝ × (Fin (n + 1) → ℝ)) :
    gaugeBumpSym n (reflZ 0 z) = gaugeBumpSym n z := by
  simp only [gaugeBumpSym]
  rw [← reflZ_smul, kerZ_reflZ]

/-- The symmetric gauge cut-off at the origin, `χ(y_0) kerZ(2z)`. -/
noncomputable def gaugeCutSym (n : ℕ) : ℝ × (Fin (n + 1) → ℝ) → ℝ :=
  cutLam (gaugeBump1 : ℝ → ℝ) (gaugeBumpSym n) 0 1

theorem gaugeCutSym_reflZ (z : ℝ × (Fin (n + 1) → ℝ)) :
    gaugeCutSym n (reflZ 0 z) = gaugeCutSym n z := by
  simp only [gaugeCutSym, cutLam, gaugeBumpSym_reflZ, reflZ_apply_snd, ite_true, mul_neg,
    gaugeBump1.neg]

theorem gaugeCutSym_eq_one {z : ℝ × (Fin (n + 1) → ℝ)} (hz : ‖z‖ ≤ 1 / 4) :
    gaugeCutSym n z = 1 := by
  have h1 : (gaugeBump1 : ℝ → ℝ) (Real.sqrt 1 * z.2 0) = 1 := by
    refine gaugeBump1.one_of_mem_closedBall ?_
    rw [Real.sqrt_one, one_mul, mem_closedBall, dist_zero_right, Real.norm_eq_abs]
    exact ((norm_le_pi_norm z.2 0).trans (norm_snd_le z)).trans hz
  simp only [gaugeCutSym, cutLam, h1, gaugeBumpSym_eq_one hz, mul_one]

/-- The symmetric gauge cut-off translated to the base point `a`. -/
noncomputable def chartGaugeSym (n : ℕ) (a : ℝ × (Fin (n + 1) → ℝ)) :
    ℝ × (Fin (n + 1) → ℝ) → ℝ :=
  fun z => gaugeCutSym n (z - a)

theorem reflZ_eq_self_of_zero {a : ℝ × (Fin (n + 1) → ℝ)} (ha : a.2 0 = 0) :
    reflZ 0 a = a := by
  refine Prod.ext rfl (funext fun i => ?_)
  rw [reflZ_apply_snd]
  split_ifs with h
  · subst h; rw [ha, neg_zero]
  · rfl

theorem chartGaugeSym_reflZ {a : ℝ × (Fin (n + 1) → ℝ)} (ha : a.2 0 = 0)
    (z : ℝ × (Fin (n + 1) → ℝ)) : chartGaugeSym n a (reflZ 0 z) = chartGaugeSym n a z := by
  simp only [chartGaugeSym]
  conv_lhs => rw [← reflZ_eq_self_of_zero ha]
  rw [← reflZ_sub, gaugeCutSym_reflZ]

/-- `η_a = 1` on the open sup-norm ball `B_{1/4}(a)`. -/
theorem chartGaugeSym_eq_one (a : ℝ × (Fin (n + 1) → ℝ)) {z : ℝ × (Fin (n + 1) → ℝ)}
    (hz : z ∈ ball a (1 / 4)) : chartGaugeSym n a z = 1 := by
  rw [mem_ball, dist_eq_norm] at hz
  exact gaugeCutSym_eq_one hz.le

theorem contDiff_gaugeCutSym : ContDiff ℝ 2 (gaugeCutSym n) := by
  rw [gaugeCutSym, cutLam_eq]
  exact (gaugeBump1.contDiff.comp (coordMap 0 _).contDiff).mul contDiff_gaugeBumpSym

theorem contDiff_chartGaugeSym (a : ℝ × (Fin (n + 1) → ℝ)) :
    ContDiff ℝ 2 (chartGaugeSym n a) :=
  contDiff_gaugeCutSym.comp (contDiff_id.sub contDiff_const)

/-- **`D_0 η_a = 0` on `{y_0 = 0}`** (the symmetry `η_a ∘ ρ_0 = η_a`, `a_0 = 0`). -/
theorem dX_chartGaugeSym_zero {a : ℝ × (Fin (n + 1) → ℝ)} (ha : a.2 0 = 0) (t : ℝ)
    {x : Fin (n + 1) → ℝ} (hx : x 0 = 0) : dX (chartGaugeSym n a) 0 (t, x) = 0 :=
  dX_eq_zero_of_reflZ ((contDiff_chartGaugeSym a).differentiable (by norm_num)) 0
    (chartGaugeSym_reflZ ha) t hx

/-- The second-order bounds of the symmetric gauge cut-off: `∂_t D_0` and `D_i D_0`. -/
theorem exists_gaugeCutSym_second :
    ∃ B₂ : ℝ, 0 ≤ B₂ ∧ (∀ z, |dT (dX (gaugeCutSym n) 0) z| ≤ B₂) ∧
      ∀ i z, |dX (dX (gaugeCutSym n) 0) i z| ≤ B₂ := by
  have hs : ContDiff ℝ 2 (gaugeCutSym n) := contDiff_gaugeCutSym
  have hc : HasCompactSupport (gaugeCutSym n) := by
    refine hasCompactSupport_of_far (R := 1 / 2) fun z hz => ?_
    simp only [gaugeCutSym, cutLam]
    rw [gaugeBumpSym_far hz, mul_zero]
  have hg : ContDiff ℝ 1 (dX (gaugeCutSym n) 0) :=
    (hs.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const
  have hgs : HasCompactSupport (dX (gaugeCutSym n) 0) := by
    refine hc.fderiv (𝕜 := ℝ) |>.mono' fun x hx => ?_
    by_contra h
    exact hx (by simp [dX, image_eq_zero_of_notMem_tsupport h])
  obtain ⟨C, hC0, hC⟩ := exists_norm_fderiv_le_of_hasCompactSupport hg hgs
  refine ⟨C, hC0, fun z => ?_, fun i z => ?_⟩
  · rw [dT, ← Real.norm_eq_abs]
    refine ((fderiv ℝ _ z).le_opNorm _).trans ?_
    have : ‖(dirT : ℝ × (Fin (n + 1) → ℝ))‖ ≤ 1 := by simp [dirT, Prod.norm_def]
    nlinarith [hC z, norm_nonneg (fderiv ℝ (dX (gaugeCutSym n) 0) z)]
  · rw [dX, ← Real.norm_eq_abs]
    refine ((fderiv ℝ _ z).le_opNorm _).trans ?_
    have : ‖(dirX i : ℝ × (Fin (n + 1) → ℝ))‖ ≤ 1 := by
      simp only [dirX, Prod.norm_def, norm_zero]
      refine max_le zero_le_one ?_
      refine (pi_norm_le_iff_of_nonneg zero_le_one).2 fun j => ?_
      by_cases h : j = i
      · subst h; simp
      · simp [h]
    nlinarith [hC z, norm_nonneg (fderiv ℝ (dX (gaugeCutSym n) 0) z)]

/-- **The symmetric chart gauge.** One bound `B` (depending on `θ, K_m, L_m, H_m, ψ` only)
works for every base point `a` with `a_0 = 0` and every `m ∈ M_θ(K_m, L_m, H_m)`: `η_a` is
`C²`, vanishes for `‖z‖ > 1/2 + ‖a‖` and for `|y_0| ≥ 1`, has `D_0 η_a = 0` on `{y_0 = 0}`,
equals `1` on `B_{1/4}(a)`, and `B` bounds the gauges of `m` and of `−m`. -/
theorem exists_chartGaugeSym {θ Km Lm Hm : ℝ} (hθ : 1 / 2 < θ) (hKm : 0 ≤ Km) (hHm : 0 ≤ Hm)
    (hLm : 0 ≤ Lm) {ψ : ℝ × (Fin n → ℝ) → ℝ} (hψ : ContDiff ℝ 2 ψ)
    (hψc : HasCompactSupport ψ) (hψ1 : ∫ q, ψ q = 1) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ a : ℝ × (Fin (n + 1) → ℝ), a.2 0 = 0 →
      ContDiff ℝ 2 (chartGaugeSym n a) ∧
      (∀ z, 1 / 2 + ‖a‖ < ‖z‖ → chartGaugeSym n a z = 0) ∧
      (∀ z, 1 ≤ |z.2 0| → chartGaugeSym n a z = 0) ∧
      (∀ t (x : Fin (n + 1) → ℝ), x 0 = 0 → dX (chartGaugeSym n a) 0 (t, x) = 0) ∧
      (∀ z ∈ ball a (1 / 4), chartGaugeSym n a z = 1) ∧
      ∀ {m : ℝ × EuclideanSpace ℝ (Fin n) → ℝ}, IsBoundaryCoeff θ Km Lm Hm m →
        IsRobinGaugeBound ψ m (chartGaugeSym n a) B ∧
        IsRobinGaugeBound ψ (fun q => -m q) (chartGaugeSym n a) B := by
  obtain ⟨A, hA0, hAb⟩ := exists_cutLam_bounds (gaugeBump1.contDiff (n := 2))
    (fun s hs => gaugeBump1.zero_of_le_dist (by
      rw [Real.dist_eq, sub_zero]; exact le_trans (by norm_num [gaugeBump1]) hs))
    (contDiff_gaugeBumpSym (n := n)) (R := 1 / 2) (fun z hz => gaugeBumpSym_far hz) 0
  obtain ⟨hs, hR, h0, hB, hT, hX, hL, hDL⟩ := hAb 1 le_rfl
  obtain ⟨B₂, hB₂0, hB₂T, hB₂X⟩ := exists_gaugeCutSym_second (n := n)
  obtain ⟨C₀, hC₀, hG⟩ := exists_isRobinGaugeBound_unif hθ hKm hHm hLm hψ hψc hψ1
  refine ⟨C₀ * (A + A + A + A + A + B₂), by positivity, fun a ha => ?_⟩
  simp only [Real.sqrt_one, mul_one, div_one] at h0 hX hL hDL
  obtain ⟨hsa, hRa, h0a, hBa, hTa, hXa, hLa, hDLa⟩ :=
    translate_cut_bounds (lam := 1) hs hR (by simpa using h0) hB hT (by simpa using hX)
      (by simpa using hL) (by simpa using hDL) a ha
  simp only [Real.sqrt_one, mul_one, div_one] at h0a hXa hLa hDLa
  have e : chartGaugeSym n a = fun z => gaugeCutSym n (z - a) := rfl
  have hD0 : dX (chartGaugeSym n a) 0 = fun z => dX (gaugeCutSym n) 0 (z - a) := by
    rw [e, dX_comp_sub]
  have hT2 : ∀ z, |dT (dX (chartGaugeSym n a) 0) z| ≤ B₂ := fun z => by
    rw [hD0, dT_comp_sub]; exact hB₂T _
  have hX2 : ∀ i z, |dX (dX (chartGaugeSym n a) 0) i z| ≤ B₂ := fun i z => by
    rw [hD0, dX_comp_sub]; exact hB₂X i _
  refine ⟨hsa, hRa, h0a, fun t x hx => dX_chartGaugeSym_zero ha t hx,
    fun z hz => chartGaugeSym_eq_one a hz, fun {m} hm => ⟨?_, ?_⟩⟩
  · exact hG hm hsa h0a hA0 hA0 hBa hTa hXa hLa hDLa hT2 hX2
  · exact hG (isBoundaryCoeff_neg hm) hsa h0a hA0 hA0 hBa hTa hXa hLa hDLa hT2 hX2

/-- **The gauge inputs of `backTransportData_of_chart`** for `η = η_a` (`chartGaugeSym`),
uniform in the base point `a` (`a_0 = 0`) and in `m_c ∈ M_θ(K_m, L_m, H_m)`: the cut-off
conditions, continuity, measurability and the bounds `BG = B₁ = B` of the inverse gauge
`g = invGauge ψ m_c η_a`, and on `B_{1/4}(a)`: `g ≠ 0` and `|g⁻¹| ≤ exp(K_m ∫ |ψ|)`. -/
theorem exists_chartGaugeSym_inputs {θ Km Lm Hm : ℝ} (hθ : 1 / 2 < θ) (hKm : 0 ≤ Km)
    (hHm : 0 ≤ Hm) (hLm : 0 ≤ Lm) {ψ : ℝ × (Fin n → ℝ) → ℝ} (hψ : ContDiff ℝ 2 ψ)
    (hψc : HasCompactSupport ψ) (hψ1 : ∫ q, ψ q = 1) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ a : ℝ × (Fin (n + 1) → ℝ), a.2 0 = 0 →
      ContDiff ℝ 2 (chartGaugeSym n a) ∧
      (∀ z, 1 / 2 + ‖a‖ < ‖z‖ → chartGaugeSym n a z = 0) ∧
      (∀ z, 1 ≤ |z.2 0| → chartGaugeSym n a z = 0) ∧
      (∀ t (x : Fin (n + 1) → ℝ), x 0 = 0 → dX (chartGaugeSym n a) 0 (t, x) = 0) ∧
      ∀ {m : ℝ × EuclideanSpace ℝ (Fin n) → ℝ}, IsBoundaryCoeff θ Km Lm Hm m →
        Continuous (invGauge ψ m (chartGaugeSym n a)) ∧
        (∀ y, |invGauge ψ m (chartGaugeSym n a) y| ≤ B) ∧
        Measurable (dT (invGauge ψ m (chartGaugeSym n a))) ∧
        (∀ i, Measurable (dX (invGauge ψ m (chartGaugeSym n a)) i)) ∧
        (∀ i j, Measurable (sliceDeriv (dX (invGauge ψ m (chartGaugeSym n a)) i) j)) ∧
        (∀ z, |dT (invGauge ψ m (chartGaugeSym n a)) z| ≤ B) ∧
        (∀ i z, |dX (invGauge ψ m (chartGaugeSym n a)) i z| ≤ B) ∧
        (∀ i j z, |sliceDeriv (dX (invGauge ψ m (chartGaugeSym n a)) i) j z| ≤ B) ∧
        ∀ y ∈ ball a (1 / 4), invGauge ψ m (chartGaugeSym n a) y ≠ 0 ∧
          |(invGauge ψ m (chartGaugeSym n a) y)⁻¹| ≤ Real.exp (Km * ∫ q, |ψ q|) := by
  obtain ⟨B, hB0, hB⟩ := exists_chartGaugeSym hθ hKm hHm hLm hψ hψc hψ1 (n := n)
  refine ⟨B, hB0, fun a ha => ?_⟩
  obtain ⟨hs, hR, h0, hD, h1, hG⟩ := hB a ha
  refine ⟨hs, hR, h0, hD, fun {m} hm => ?_⟩
  obtain ⟨-, hGn⟩ := hG hm
  have hLm' : 0 ≤ Lm * (Flatten.eucC n : ℝ) := mul_nonneg hLm (Flatten.eucC n).coe_nonneg
  have hm' := isBoundaryCoeff_neg (isBoundaryCoeff_comp_toLp hm hLm)
  have hc : Continuous (invGauge ψ m (chartGaugeSym n a)) :=
    (differentiable_extExpMul hm' hθ hHm hLm' hψ hψc hψ1 hs 0).continuous
  refine ⟨hc, hGn.abs_le, hGn.measT, hGn.measX, hGn.measXX, hGn.absT_le, hGn.absX_le,
    hGn.absXX_le, fun y hy => ⟨invGauge_ne_zero_of_eq_one (h1 y hy), ?_⟩⟩
  refine (abs_inv_invGauge_le hm hLm hψ.continuous hψc (h1 y hy)).trans
    (Real.exp_le_exp.2 ?_)
  have hI : 0 ≤ Km * ∫ q, |ψ q| := mul_nonneg hKm (integral_nonneg fun _ => abs_nonneg _)
  have hy0 : |y.2 0| ≤ 1 := by
    rw [mem_ball, dist_eq_norm] at hy
    have h := (norm_le_pi_norm (y - a).2 0).trans (norm_snd_le (y - a))
    rw [Prod.snd_sub, Pi.sub_apply, ha, sub_zero, Real.norm_eq_abs] at h
    linarith
  nlinarith [abs_nonneg (y.2 0)]

end ReactionDiffusionLib.ParabolicOblique.Assembly

end

/-!
## The back-transport chart interface from per-box geometry

Assembly of `ChartBackOn p κ′ 0 Ω a b c β γ W` (the per-chart interface of
`exists_obliqueRegulariser_of_back'`) from `backTransportData_of_chart`. Fixed per chart: the
chart pair `(Ψ, Φ)` with its data, the chart normalisation (`V¹, V′, m_c`), the straightening
family `Φ̃_{t₀,y₁} = straightenGlob ψ V¹ V′ r_s τ t₀ y₁` with constants uniform in the anchor
`(t₀, y₁)`, the spatial cut-off `φ`, and measurable coefficients `a′, b′, c′`. Discharged here:

* the gauge cut-off `η = chartGaugeSym n e` (`GaugeSym`) at a box-dependent base point `e`
  (`e_0 = 0`), with the uniform gauge bound `B` (`BG = B₁ = B`) and
  `B_inv = exp(K_m ∫ |ψ_g|)`;
* the constant `CJ` (fixed before `ε` and `r`: it depends only on `B_inv`, `B`, `L₁`, `L₂`,
  `L_Ψ`, `L`), the scale `δ = r / (2 L_B)` (`deltaFlat`, `L_B = max 1 (K_Ψ (M₁ + H₁))`),
  `Λ = flatLam (n + 1) δ`, the coefficient bounds `KaF`, `KF` and `Ct = backCt …`.

The remaining input is the per-box hypothesis `hbox` (exact statement in
`chartBackOn_of_boxes`): for every margin `δ_m > 0` and `ε > 0` there is `r₀ > 0` such that for
`r ≤ r₀` every boundary box over the chart has an anchor `(t₀, y₁)`, a gauge base point `e`
(`e_0 = 0`) and a frozen matrix `A ∈ IsCh4Coeff κ′` with: the flat set `E` of the box inside
`B_{1/4}(e)`, and `hgeo'`, `hsupp'`, `hcase`, `hout`, `hosc` of `backTransportData_of_chart`
for `S̃ = symThick 0 E (2δ)`.

* `chartFlatSet`; **`chartBackOn_of_boxes`**.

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

/-- The flat set of the box `q` for the chart `Ψ` and the straightening `Φ̃`:
`E = N_T ∩ B⁻¹(latBox r q)`, `B = spaceMap Ψ ∘ timeMap Φ̃`. -/
abbrev chartFlatSet (Ψ : (Fin (n + 1) → ℝ) → Fin (n + 1) → ℝ)
    (Φs : ℝ → (Fin (n + 1) → ℝ) → Fin (n + 1) → ℝ) (T : WithBot ℝ) (r : ℝ)
    (q : ℤ × (Fin (n + 1) → ℤ)) : Set (ℝ × (Fin (n + 1) → ℝ)) :=
  flatBoxSet (fun y => spaceMap Ψ (timeMap Φs y)) (neumannCyl (0 : Fin (n + 1)) T) r q

theorem rpow_rpow_ne_top (L : ℝ≥0) (d : ℕ) (p : ℝ≥0∞) :
    ((L : ℝ≥0∞) ^ (d : ℝ)) ^ (1 / p).toReal ≠ ∞ :=
  ENNReal.rpow_ne_top_of_nonneg ENNReal.toReal_nonneg
    (ENNReal.rpow_ne_top_of_nonneg (Nat.cast_nonneg d) ENNReal.coe_ne_top)

/-- **`ChartBackOn` from per-box geometry.** All chart data fixed, the gauge, `CJ`, `δ`, `Λ`
and the constants discharged; `hbox` is the remaining per-box input. -/
theorem chartBackOn_of_boxes {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp : p ≠ ∞)
    {a a' : ℝ × (Fin (n + 1) → ℝ) → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    {b b' : Fin (n + 1) → ℝ × (Fin (n + 1) → ℝ) → ℝ} {c c' : ℝ × (Fin (n + 1) → ℝ) → ℝ}
    {β : Fin (n + 1) → ℝ × (Fin (n + 1) → ℝ) → ℝ} {γ : ℝ × (Fin (n + 1) → ℝ) → ℝ}
    {Ψ : (Fin (n + 1) → ℝ) → Fin (n + 1) → ℝ}
    {DΨ : (Fin (n + 1) → ℝ) → (Fin (n + 1) → ℝ) →L[ℝ] (Fin (n + 1) → ℝ)}
    {s : ℝ} (hs : s * s = 1) {y₀ : Fin (n + 1) → ℝ} {ρ : ℝ} (hρ : 0 < ρ)
    {V1 : ℝ × EuclideanSpace ℝ (Fin n) → ℝ} {V' : Fin n → ℝ × EuclideanSpace ℝ (Fin n) → ℝ}
    (hV1e : V1 = chartV1 (sliceCoeff β Ψ (invCoeff DΨ)) s y₀ ρ)
    (hV'e : V' = chartV' (sliceCoeff β Ψ (invCoeff DΨ)) s y₀ ρ)
    {θ KV LV HV : ℝ} (hV1 : IsBoundaryCoeff θ KV LV HV V1)
    (hV' : ∀ j, IsBoundaryCoeff θ KV LV HV (V' j))
    {mc : ℝ × EuclideanSpace ℝ (Fin n) → ℝ} (hmce : mc = chartM γ Ψ s y₀ ρ) {Km Lm Hm : ℝ}
    (hmc : IsBoundaryCoeff θ Km Lm Hm mc) (hθ : 1 / 2 < θ) (hHm : 0 ≤ Hm) (hLm : 0 ≤ Lm)
    {KG LG HG : ℝ}
    (hFB : ∀ i, IsBoundaryCoeff θ KG LG HG (globCoeff (flatCoeff β Ψ DΨ i) y₀ ρ))
    (hGB : IsBoundaryCoeff θ KG LG HG (globCoeff (fun z => γ (spaceMap Ψ z)) y₀ ρ))
    (hLG : 0 ≤ LG)
    {ψg : ℝ × (Fin n → ℝ) → ℝ} (hψg : ContDiff ℝ 2 ψg) (hψgc : HasCompactSupport ψg)
    (hψg1 : ∫ q, ψg q = 1)
    {ψ : ℝ × EuclideanSpace ℝ (Fin n) → ℝ} (hψ : ContDiff ℝ 1 ψ) (hψc : HasCompactSupport ψ)
    (hψ1 : ∫ q, ψ q = 1) {rs τ : ℝ} (hrs : 0 < rs)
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
    {Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))} (hΩ : IsOpen Ω)
    {Φ : (Fin (n + 1) → ℝ) → Fin (n + 1) → ℝ}
    {DΦ : (Fin (n + 1) → ℝ) → (Fin (n + 1) → ℝ) →L[ℝ] (Fin (n + 1) → ℝ)}
    {K L : ℝ≥0} {M : ℝ} (hΨ : ∀ y, HasFDerivAt Ψ (DΨ y) y) (hΦ : ∀ x, HasFDerivAt Φ (DΦ x) x)
    (hDΦ : LipschitzWith K DΦ) (hM : ∀ x, ‖DΦ x‖ ≤ M) (hanti : AntilipschitzWith L Φ)
    {Wo S : Set (Fin (n + 1) → ℝ)} (hWo : IsOpen Wo) (hS : IsCompact S) (hSW : S ⊆ Wo)
    (hΨΦ : ∀ x ∈ Wo, Ψ (Φ x) = x) (hloc : ∀ x ∈ Wo, ∀ᶠ y in 𝓝 (Φ x), Φ (Ψ y) = y)
    (hflat : ∀ T t, ∀ x ∈ Wo, (t, Φ x) ∈ neumannCyl 0 T ↔ (t, x) ∈ parabolicCyl Ω T)
    {φ : ℝ × (Fin (n + 1) → ℝ) → ℝ} (hφ : IsC2Bdd φ) {Kφ Λφ : ℝ} (hφK : ∀ z, |φ z| ≤ Kφ)
    (hΛφ : 0 ≤ Λφ) (hφX : ∀ i z, |dX φ i z| ≤ Λφ) (hφS : ∀ z, z.2 ∉ S → φ z = 0)
    (hΨm : Measurable Ψ) {KΨ LΨ : ℝ≥0} (hΨlip : LipschitzWith KΨ Ψ)
    (hΨanti : AntilipschitzWith LΨ Ψ)
    (hcoef : ∀ T : WithBot ℝ, ∀ᵐ z ∂(volume.restrict (parabolicCyl Ω T)),
      a z = a' z ∧ (∀ i, b i z = b' i z) ∧ c z = c' z)
    {Ka Kb Kc : ℝ} (hKa : 0 ≤ Ka) (hKb : 0 ≤ Kb)
    (ham : ∀ i j, Measurable fun z => spA a' Ψ DΦ z i j)
    (hbm : ∀ i, Measurable (spB a' b' Ψ DΦ i)) (haK : ∀ z i j, |spA a' Ψ DΦ z i j| ≤ Ka)
    (hbK : ∀ z i, |spB a' b' Ψ DΦ i z| ≤ Kb) (hcm : Measurable c') (hcK : ∀ z, |c' z| ≤ Kc)
    {κ' : ℝ} {W : Set (EuclideanSpace ℝ (Fin (n + 1)))}
    (hbox : ∀ δm : ℝ, 0 < δm → ∀ ε : ℝ, 0 < ε → ∃ r₀ : ℝ, 0 < r₀ ∧
      ∀ r : ℝ, 0 < r → r ≤ r₀ → ∀ (T : WithBot ℝ) (q : ℤ × (Fin (n + 1) → ℤ)),
        (∃ x ∈ latSpBox r q, WithLp.toLp 2 x ∈ Ω) →
        (∃ x ∈ latSpBox r q, WithLp.toLp 2 x ∉ Ω) →
        (∀ y : Fin (n + 1) → ℝ, (∃ x ∈ latSpBox r q, dist y x ≤ δm) → WithLp.toLp 2 y ∈ W) →
        ∃ (t₀ : ℝ) (y₁ : EuclideanSpace ℝ (Fin n)) (e : ℝ × (Fin (n + 1) → ℝ))
          (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ),
          e.2 0 = 0 ∧ (IsCh4Coeff κ' fun _ => A) ∧
          (∀ y ∈ chartFlatSet Ψ (straightenGlob ψ V1 V' rs τ t₀ y₁) T r q, y ∈ ball e (1 / 4)) ∧
          (∀ z ∈ neumannCyl (0 : Fin (n + 1)) T,
            ((|z.1 - t₀| ≤ τ ∧ dist (Function.update z.2 0 0) (finBdry y₁) < rs) ∧
                Function.update z.2 0 0 ∈ closedBall y₀ ρ ∧ z.2 ∈ closedBall y₀ ρ) ∨
              timeMap (invFam (straightenGlob ψ V1 V' rs τ t₀ y₁)) z ∉
                symThick 0 (chartFlatSet Ψ (straightenGlob ψ V1 V' rs τ t₀ y₁) T r q)
                  (2 * deltaFlat (max 1 (KΨ * (M₁ + H₁))) r)) ∧
          (∀ t y, y ∉ S →
            timeMap (invFam (straightenGlob ψ V1 V' rs τ t₀ y₁)) (t, Φ y) ∉
              symThick 0 (chartFlatSet Ψ (straightenGlob ψ V1 V' rs τ t₀ y₁) T r q)
                (2 * deltaFlat (max 1 (KΨ * (M₁ + H₁))) r)) ∧
          (∀ z, (φ =ᶠ[𝓝 z] fun _ => 1) ∨
            timeMap (invFam (straightenGlob ψ V1 V' rs τ t₀ y₁)) (spaceMap Φ z) ∉
              symThick 0 (chartFlatSet Ψ (straightenGlob ψ V1 V' rs τ t₀ y₁) T r q)
                (2 * deltaFlat (max 1 (KΨ * (M₁ + H₁))) r)) ∧
          (∀ z ∈ parabolicCyl Ω T, z.2 ∉ Wo → latInd r q z = 0 ∧
            timeMap (invFam (straightenGlob ψ V1 V' rs τ t₀ y₁)) (spaceMap Φ z) ∉
              symThick 0 (chartFlatSet Ψ (straightenGlob ψ V1 V' rs τ t₀ y₁) T r q)
                (2 * deltaFlat (max 1 (KΨ * (M₁ + H₁))) r)) ∧
          ∀ z ∈ thickening (2 * deltaFlat (max 1 (KΨ * (M₁ + H₁))) r)
              (chartFlatSet Ψ (straightenGlob ψ V1 V' rs τ t₀ y₁) T r q),
            0 < z.2 0 → ∀ i j,
            |pushA (spA a' Ψ DΦ)
                (DinvFam (straightenGlobD ψ V1 V' rs τ t₀ y₁) (straightenGlob ψ V1 V' rs τ t₀ y₁))
                (timeMap (straightenGlob ψ V1 V' rs τ t₀ y₁)) z i j - A i j| ≤ ε) :
    ChartBackOn p κ' (0 : Fin (n + 1)) Ω a b c β γ W := by
  have hKm : 0 ≤ Km := (abs_nonneg _).trans (hmc.abs_le 0)
  obtain ⟨B, hB0, hG⟩ := exists_chartGaugeSym_inputs hθ hKm hHm hLm hψg hψgc hψg1 (n := n)
  set Binv : ℝ≥0 := ⟨Real.exp (Km * ∫ q, |ψg q|), (Real.exp_pos _).le⟩ with hBinv
  set X : ℝ≥0∞ := (Binv : ℝ≥0∞) * (((L₁ : ℝ≥0∞) ^ ((n + 1 : ℕ) : ℝ)) ^ (1 / p).toReal *
      ((LΨ : ℝ≥0∞) ^ ((n + 1 : ℕ) : ℝ)) ^ (1 / p).toReal) +
    ENNReal.ofReal B * (forwardConst (n + 1) p L₂ L : ℝ≥0∞) with hX
  have hXt : X ≠ ∞ := by
    refine ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top ENNReal.coe_ne_top
      (ENNReal.mul_ne_top (rpow_rpow_ne_top _ _ _) (rpow_rpow_ne_top _ _ _)),
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.coe_ne_top⟩
  have hCJ : ((X.toNNReal : ℝ≥0) : ℝ≥0∞) = X := ENNReal.coe_toNNReal hXt
  have hM₂ : 0 ≤ M₂ := (norm_nonneg _).trans ((hfamI 0 0).norm_deriv_le 0 0)
  have hH₂ : 0 ≤ H₂ := (hfamI 0 0).H_nonneg
  have hLB : 0 < max 1 ((KΨ : ℝ) * (M₁ + H₁)) := lt_of_lt_of_le one_pos (le_max_left _ _)
  intro δm hδm
  refine ⟨X.toNNReal, fun ε hε => ?_⟩
  obtain ⟨r₀, hr₀, hr⟩ := hbox δm hδm ε hε
  refine ⟨r₀, hr₀, fun r hr0 hrr => ⟨((n + 1 : ℕ) : ℝ) * (n + 1 : ℕ) * (Ka * M₂ ^ 2),
    max (H₂ + ((n + 1 : ℕ) : ℝ) * (n + 1 : ℕ) * (Ka * K₂) + (n + 1 : ℕ) * (Kb * M₂)) Kc,
    flatLam (n + 1) (deltaFlat (max 1 ((KΨ : ℝ) * (M₁ + H₁))) r),
    backCt (n + 1) p L₂ L Ka Kb B M₂ H₂ K₂, by positivity,
    le_max_of_le_right ((abs_nonneg _).trans (hcK 0)),
    flatLam_nonneg (deltaFlat_pos hLB hr0), by unfold backCt; positivity,
    fun T lam hlam q hin hout' hW h hh => ?_⟩⟩
  obtain ⟨t₀, y₁, e, A, he0, hA, hEball, hgeo', hsupp', hcase, hout, hosc⟩ :=
    hr r hr0 hrr T q hin hout' hW
  obtain ⟨hηs, hηR, hηk, hη0, hgm⟩ := hG e he0
  obtain ⟨hgc, hgB, hgt, hgx, hgxx, bgt, bgx, bgxx, hg01⟩ := hgm hmc
  have hδr : 2 * deltaFlat (max 1 ((KΨ : ℝ) * (M₁ + H₁))) r * max 1 ((KΨ : ℝ) * (M₁ + H₁)) ≤ r :=
    (two_mul_deltaFlat hLB).le
  exact backTransportData_of_chart hp1 hp T hlam hs hρ hV1e hV'e hV1 hV' hmce hmc hθ hHm hLm
    hFB hGB hLG hψg hψgc hψg1 hηs hηR hηk hη0 hψ hψc hψ1 hrs y₁ (hfam t₀ y₁) (hfamI t₀ y₁)
    (hsurj t₀ y₁) (hsign t₀ y₁) hΩ hΨ hΦ hDΦ hM hanti hWo hS hSW hΨΦ hloc (hflat T) hφ hφK
    hΛφ hφX hφS hΨm hΨlip hΨanti hr0 (deltaFlat_pos hLB hr0) hδr rfl rfl hgeo' hsupp' hcase
    hout (hcoef T) hKa hKb ham hbm haK hbK hcm le_rfl (le_max_left _ _)
    (fun z => (hcK z).trans (le_max_right _ _)) hB0 hgc hgB hgt hgx hgxx bgt bgx bgxx
    (fun y hy => (hg01 y (hEball y hy)).1) (Binv := Binv)
    (fun y hy => (hg01 y (hEball y hy)).2) hA hε.le hosc le_rfl
    (by rw [hCJ]; exact le_add_right le_rfl) (by rw [hCJ]; exact le_add_left le_rfl) h hh

end ReactionDiffusionLib.ParabolicOblique.Assembly

end

/-!
## The regulariser from charts meeting the boundary

Variants of `exists_obliqueRegulariser_of_charts` and `exists_obliqueRegulariser_of_back` in
which the chart interface (`ChartTransportOn`, resp. `ChartBackOn`) is required only for the
cover sets `W_o` that meet `∂Ω`. A set `W_o` with `W_o ∩ ∂Ω = ∅` is replaced by `∅`, which still
gives an open cover of `∂Ω`; both interfaces hold trivially on `∅`, since every box they
quantify over is nonempty and lies in the chart set (`chartTransportOn_empty`,
`chartBackOn_empty`).

* `exists_obliqueRegulariser_of_charts'`, `exists_obliqueRegulariser_of_back'`.

### References

* N. V. Krylov, *Lectures on Elliptic and Parabolic Equations in Sobolev Spaces*, GSM 96,
  §§8.4–8.5 (partitions of unity, flattening the boundary and the regularizer).
-/

@[expose] public section

namespace ReactionDiffusionLib.ParabolicOblique.Assembly

open MeasureTheory Set ReactionDiffusionLib.Krylov
open scoped ENNReal NNReal

variable {d : ℕ}

/-- The chart transport interface holds trivially on the empty set. -/
theorem chartTransportOn_empty (p : ℝ≥0∞) (κ : ℝ) (k : Fin d)
    (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (a : ℝ × (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ) (b : Fin d → ℝ × (Fin d → ℝ) → ℝ)
    (c : ℝ × (Fin d → ℝ) → ℝ) (β : Fin d → ℝ × (Fin d → ℝ) → ℝ) (γ : ℝ × (Fin d → ℝ) → ℝ) :
    ChartTransportOn p κ k Ω a b c β γ ∅ := by
  intro δ hδ
  refine ⟨0, fun ε _ => ⟨1, one_pos, fun r _ _ => ⟨0, 0, 0, 0, le_rfl, le_rfl, le_rfl, le_rfl,
    fun T lam _ q hin _ hW => ?_⟩⟩⟩
  obtain ⟨x, hx, -⟩ := hin
  exact absurd (hW x ⟨x, hx, by rw [dist_self]; exact hδ.le⟩) (notMem_empty _)

/-- The back-transport chart interface holds trivially on the empty set. -/
theorem chartBackOn_empty (p : ℝ≥0∞) (κ : ℝ) (k : Fin d)
    (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (a : ℝ × (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ) (b : Fin d → ℝ × (Fin d → ℝ) → ℝ)
    (c : ℝ × (Fin d → ℝ) → ℝ) (β : Fin d → ℝ × (Fin d → ℝ) → ℝ) (γ : ℝ × (Fin d → ℝ) → ℝ) :
    ChartBackOn p κ k Ω a b c β γ ∅ := by
  intro δ hδ
  refine ⟨0, fun ε _ => ⟨1, one_pos, fun r _ _ => ⟨0, 0, 0, 0, le_rfl, le_rfl, le_rfl, le_rfl,
    fun T lam _ q hin _ hW => ?_⟩⟩⟩
  obtain ⟨x, hx, -⟩ := hin
  exact absurd (hW x ⟨x, hx, by rw [dist_self]; exact hδ.le⟩) (notMem_empty _)

/-- Shrinking a cover of `∂Ω`: the sets `W_o` that do not meet `∂Ω` are replaced by `∅`. -/
theorem exists_cover_meeting_frontier {ι : Type*} (s : Finset ι)
    {Ω : Set (EuclideanSpace ℝ (Fin d))} {W : ι → Set (EuclideanSpace ℝ (Fin d))}
    (hWo : ∀ o ∈ s, IsOpen (W o)) (hcov : frontier Ω ⊆ ⋃ o ∈ s, W o) :
    ∃ W' : ι → Set (EuclideanSpace ℝ (Fin d)), (∀ o ∈ s, IsOpen (W' o)) ∧
      frontier Ω ⊆ ⋃ o ∈ s, W' o ∧
      ∀ o, ((∃ x ∈ W o, x ∈ frontier Ω) ∧ W' o = W o) ∨ W' o = ∅ := by
  classical
  refine ⟨fun o => if ∃ x ∈ W o, x ∈ frontier Ω then W o else ∅, fun o ho => ?_,
    fun x hx => ?_, fun o => ?_⟩
  · dsimp only
    split_ifs
    · exact hWo o ho
    · exact isOpen_empty
  · obtain ⟨o, ho, hxo⟩ := mem_iUnion₂.1 (hcov hx)
    exact mem_iUnion₂.2 ⟨o, ho, by dsimp only; rw [ite_eq_left ⟨x, hxo, hx⟩]; exact hxo⟩
  · by_cases h : ∃ x ∈ W o, x ∈ frontier Ω
    · exact Or.inl ⟨h, ite_eq_left h⟩
    · exact Or.inr (ite_eq_right h)

/-- **The regulariser from charts meeting `∂Ω`**: `exists_obliqueRegulariser_of_charts` with
`ChartTransportOn` required only for the cover sets that contain a boundary point. -/
theorem exists_obliqueRegulariser_of_charts' {n : ℕ} {p : ℝ≥0∞} (hp : 1 < p)
    (hp' : p < ∞) {Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))} (hΩ : IsOpen Ω)
    (hfr : IsCompact (frontier Ω)) {κ K θ : ℝ}
    (hκ : 0 < κ ∧ κ < 1) (hK : 0 ≤ K) (hθ : 0 < θ)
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
    (hγ_bdd : ∀ z ∈ closure (parabolicCyl Ω ⊥), |γ z| ≤ K)
    {κ' : ℝ} (hκ' : 0 < κ' ∧ κ' < 1) (k : Fin (n + 1))
    {ι : Type*} (s : Finset ι) {W : ι → Set (EuclideanSpace ℝ (Fin (n + 1)))}
    (hWo : ∀ o ∈ s, IsOpen (W o)) (hcov : frontier Ω ⊆ ⋃ o ∈ s, W o)
    (hch : ∀ o ∈ s, (∃ x ∈ W o, x ∈ frontier Ω) → ChartTransportOn p κ' k Ω a b c β γ (W o)) :
    ∃ lamE : ℝ, ∀ T : WithBot ℝ, ∀ lam : ℝ, lamE ≤ lam →
      ObliqueRegulariser p (parabolicCyl Ω T) a b c β γ lam := by
  obtain ⟨W', hWo', hcov', hW'⟩ := exists_cover_meeting_frontier s hWo hcov
  refine exists_obliqueRegulariser_of_charts hp hp' hΩ hfr hκ hK hθ a b c β γ ha_symm ha_ell
    ha_uc hb_meas hb_bdd hc_meas hc_bdd hβ_lipx hβ_holt hβ_bdd hγ_lipx hγ_holt hγ_bdd hκ' k s
    hWo' hcov' fun o ho => ?_
  rcases hW' o with ⟨h, he⟩ | he
  · rw [he]; exact hch o ho h
  · rw [he]; exact chartTransportOn_empty _ _ _ _ _ _ _ _ _

/-- **The regulariser from back-transport charts meeting `∂Ω`**:
`exists_obliqueRegulariser_of_back` with `ChartBackOn` required only for the cover sets that
contain a boundary point. -/
theorem exists_obliqueRegulariser_of_back' {n : ℕ} {p : ℝ≥0∞} (hp : 1 < p)
    (hp' : p < ∞) {Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))} (hΩ : IsOpen Ω)
    (hfr : IsCompact (frontier Ω)) {κ K θ : ℝ}
    (hκ : 0 < κ ∧ κ < 1) (hK : 0 ≤ K) (hθ : 0 < θ)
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
    (hγ_bdd : ∀ z ∈ closure (parabolicCyl Ω ⊥), |γ z| ≤ K)
    {κ' : ℝ} (hκ' : 0 < κ' ∧ κ' < 1) (k : Fin (n + 1))
    {ι : Type*} (s : Finset ι) {W : ι → Set (EuclideanSpace ℝ (Fin (n + 1)))}
    (hWo : ∀ o ∈ s, IsOpen (W o)) (hcov : frontier Ω ⊆ ⋃ o ∈ s, W o)
    (hch : ∀ o ∈ s, (∃ x ∈ W o, x ∈ frontier Ω) → ChartBackOn p κ' k Ω a b c β γ (W o)) :
    ∃ lamE : ℝ, ∀ T : WithBot ℝ, ∀ lam : ℝ, lamE ≤ lam →
      ObliqueRegulariser p (parabolicCyl Ω T) a b c β γ lam := by
  obtain ⟨W', hWo', hcov', hW'⟩ := exists_cover_meeting_frontier s hWo hcov
  refine exists_obliqueRegulariser_of_back hp hp' hΩ hfr hκ hK hθ a b c β γ ha_symm ha_ell
    ha_uc hb_meas hb_bdd hc_meas hc_bdd hβ_lipx hβ_holt hβ_bdd hγ_lipx hγ_holt hγ_bdd hκ' k s
    hWo' hcov' fun o ho => ?_
  rcases hW' o with ⟨h, he⟩ | he
  · rw [he]; exact hch o ho h
  · rw [he]; exact chartBackOn_empty _ _ _ _ _ _ _ _ _

end ReactionDiffusionLib.ParabolicOblique.Assembly

end

/-!
## The regulariser input with a chart-dependent ellipticity constant

Two structural facts about the chart interface `ChartBackOn p κ′ k Ω a b c β γ W`
(`BackAssembly`), and the provider's input `hreg` from a per-chart interface.

* The frozen matrix of a flattened box has ellipticity `κ/(1 + d²M₀²)²`, where `M₀` bounds the
  derivatives of the chart pair. `IsFlatChartPair` carries no bound on `M₀`, so one `κ′` for
  all chart pairs is not available; one `κ′` per chart pair is, and on the finite cover of `∂Ω`
  the minimum serves (`ChartBackOn.mono`: the interface is antitone in `κ′`).
* The margin `δ` of `ChartBackOn` is quantified before every other constant, so the interface on
  `W` follows from the interface, for each `δ`, on any `W′` containing every point whose closed
  `δ/2`-ball lies in `W` (`chartBackOn_of_margin`). This lets the spatial cut-off of the chart be
  chosen after `δ` (equal to `1` near the closure of such a `W′`).

* `BackTransportData.mono`, **`ChartBackOn.mono`**, **`chartBackOn_of_margin`**,
  `exists_pos_le_of_finset`, **`exists_obliqueRegulariser_of_frozen_perChart`**.

### References

* N. V. Krylov, *Lectures on Elliptic and Parabolic Equations in Sobolev Spaces*, GSM 96,
  §§8.4–8.5 (partitions of unity, flattening the boundary and the regularizer).
-/

@[expose] public section

namespace ReactionDiffusionLib.ParabolicOblique.Assembly

open MeasureTheory Set ReactionDiffusionLib.Krylov ReactionDiffusionLib.ParabolicOblique.Flatten
  ReactionDiffusionLib.ParabolicOblique.HalfSpaceOblique
open scoped ENNReal NNReal

variable {d : ℕ}

/-- The back-transport data of a box for `κ′` are also data for every smaller positive `κ″`. -/
theorem BackTransportData.mono {p : ℝ≥0∞} {κ κ' : ℝ} {k : Fin d}
    {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {a : ℝ × (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ} {b : Fin d → ℝ × (Fin d → ℝ) → ℝ}
    {c : ℝ × (Fin d → ℝ) → ℝ} {β : Fin d → ℝ × (Fin d → ℝ) → ℝ} {γ : ℝ × (Fin d → ℝ) → ℝ}
    {CJ : ℝ≥0} {ε r Ka K Λ Ct : ℝ} {T : WithBot ℝ} {lam : ℝ} {q : ℤ × (Fin d → ℤ)}
    {h : ℝ × (Fin d → ℝ) → ℂ}
    (H : BackTransportData p κ k Ω a b c β γ CJ ε r Ka K Λ Ct T lam q h) (hκ' : 0 < κ')
    (hle : κ' ≤ κ) : BackTransportData p κ' k Ω a b c β γ CJ ε r Ka K Λ Ct T lam q h := by
  obtain ⟨T', aF, bF, cF, A, E, ρ₀, δ, h', F, CF, BG, hA, rest⟩ := H
  exact ⟨T', aF, bF, cF, A, E, ρ₀, δ, h', F, CF, BG, IsCh4Coeff.mono hA hκ' hle, rest⟩

/-- **The chart interface is antitone in the ellipticity constant.** -/
theorem ChartBackOn.mono {p : ℝ≥0∞} {κ κ' : ℝ} {k : Fin d}
    {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {a : ℝ × (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ} {b : Fin d → ℝ × (Fin d → ℝ) → ℝ}
    {c : ℝ × (Fin d → ℝ) → ℝ} {β : Fin d → ℝ × (Fin d → ℝ) → ℝ} {γ : ℝ × (Fin d → ℝ) → ℝ}
    {W : Set (EuclideanSpace ℝ (Fin d))} (H : ChartBackOn p κ k Ω a b c β γ W)
    (hκ' : 0 < κ') (hle : κ' ≤ κ) : ChartBackOn p κ' k Ω a b c β γ W := by
  intro δ hδ
  obtain ⟨CJ, hCJ⟩ := H δ hδ
  refine ⟨CJ, fun ε hε => ?_⟩
  obtain ⟨r₀, hr₀, hr⟩ := hCJ ε hε
  refine ⟨r₀, hr₀, fun r hr0 hrr => ?_⟩
  obtain ⟨Ka, K, Λ, Ct, hKa, hK, hΛ, hCt, hbody⟩ := hr r hr0 hrr
  exact ⟨Ka, K, Λ, Ct, hKa, hK, hΛ, hCt, fun T lam hlam q h1 h2 h3 h hh =>
    (hbody T lam hlam q h1 h2 h3 h hh).mono hκ' hle⟩

/-- **The chart interface from shrunken sets, one per margin.** If for every margin `δ > 0`
the interface holds on a set `W′` containing every point whose closed `δ/2`-ball lies in `W`,
then it holds on `W`. -/
theorem chartBackOn_of_margin {p : ℝ≥0∞} {κ : ℝ} {k : Fin d}
    {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {a : ℝ × (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ} {b : Fin d → ℝ × (Fin d → ℝ) → ℝ}
    {c : ℝ × (Fin d → ℝ) → ℝ} {β : Fin d → ℝ × (Fin d → ℝ) → ℝ} {γ : ℝ × (Fin d → ℝ) → ℝ}
    {W : Set (EuclideanSpace ℝ (Fin d))}
    (H : ∀ δ : ℝ, 0 < δ → ∃ W' : Set (EuclideanSpace ℝ (Fin d)),
      ChartBackOn p κ k Ω a b c β γ W' ∧
        ∀ y : Fin d → ℝ, (∀ z : Fin d → ℝ, dist z y ≤ δ / 2 → WithLp.toLp 2 z ∈ W) →
          WithLp.toLp 2 y ∈ W') :
    ChartBackOn p κ k Ω a b c β γ W := by
  intro δ hδ
  obtain ⟨W', hW', hsub⟩ := H δ hδ
  obtain ⟨CJ, hCJ⟩ := hW' (δ / 2) (half_pos hδ)
  refine ⟨CJ, fun ε hε => ?_⟩
  obtain ⟨r₀, hr₀, hr⟩ := hCJ ε hε
  refine ⟨r₀, hr₀, fun r hr0 hrr => ?_⟩
  obtain ⟨Ka, K, Λ, Ct, hKa, hK, hΛ, hCt, hbody⟩ := hr r hr0 hrr
  refine ⟨Ka, K, Λ, Ct, hKa, hK, hΛ, hCt, fun T lam hlam q h1 h2 h3 h hh =>
    hbody T lam hlam q h1 h2 (fun y ⟨x, hx, hyx⟩ => hsub y fun z hz => ?_) h hh⟩
  refine h3 z ⟨x, hx, ?_⟩
  linarith [dist_triangle z y x]

/-- A finite family of positive reals has a positive lower bound below `1/2`. -/
theorem exists_pos_le_of_finset {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ o ∈ s, 0 < f o) : ∃ m : ℝ, (0 < m ∧ m < 1) ∧ ∀ o ∈ s, m ≤ f o := by
  rcases s.eq_empty_or_nonempty with rfl | hs
  · exact ⟨1 / 2, by norm_num, fun o ho => absurd ho (Finset.notMem_empty o)⟩
  obtain ⟨o₀, ho₀, hmin⟩ := s.exists_min_image f hs
  refine ⟨min (1 / 2) (f o₀), ⟨lt_min (by norm_num) (hf o₀ ho₀),
    (min_le_left _ _).trans_lt (by norm_num)⟩, fun o ho => (min_le_right _ _).trans (hmin o ho)⟩

/-- **The provider's `hreg` from the hypotheses of the target theorem and a per-chart interface.**
As `exists_obliqueRegulariser_of_frozen`, with the ellipticity constant `κ′` of the chart
interface allowed to depend on the chart pair `W`. -/
theorem exists_obliqueRegulariser_of_frozen_perChart (d : ℕ) (hd : 0 < d) {p : ℝ≥0∞}
    (hp : 1 < p) (hp' : p < ∞)
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : TauCeti.PDE.IsC11Domain hd Ω)
    {κ K θ : ℝ} (hκ : 0 < κ ∧ κ < 1) (hK : 0 ≤ K) (hθ : 1 / 2 < θ ∧ θ ≤ 1)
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
    (hcharts : ∀ W : Set (EuclideanSpace ℝ (Fin d)),
      IsOpen W → Bornology.IsBounded W → IsFlatChartPair p hd Ω W →
      (∃ x ∈ W, x ∈ frontier Ω) → ∃ κ' : ℝ, 0 < κ' ∧ ChartBackOn p κ' ⟨0, hd⟩ Ω a b c β γ W) :
    ∃ lamE : ℝ, ∀ T : WithBot ℝ, ∀ lam : ℝ, lamE ≤ lam →
      ObliqueRegulariser p (parabolicCyl Ω T) a b c β γ lam := by
  classical
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd.ne'
  obtain ⟨s, W, hW, hcov⟩ := exists_finite_flatPair_cover_centre hp.le hp'.ne hd hΩ
  have hfr : IsCompact (frontier Ω) := Metric.isCompact_of_isClosed_isBounded isClosed_frontier
    (hΩ.isBounded.closure.subset frontier_subset_closure)
  set P : EuclideanSpace ℝ (Fin (n + 1)) → Prop := fun o =>
    IsOpen (W o) ∧ Bornology.IsBounded (W o) ∧ IsFlatChartPair p hd Ω (W o) ∧
      ∃ x ∈ W o, x ∈ frontier Ω with hP
  set f : EuclideanSpace ℝ (Fin (n + 1)) → ℝ := fun o =>
    if h : P o then (hcharts (W o) h.1 h.2.1 h.2.2.1 h.2.2.2).choose else 1 with hf
  have hfpos : ∀ o, 0 < f o := fun o => by
    by_cases h : P o
    · simpa [hf, h] using (hcharts (W o) h.1 h.2.1 h.2.2.1 h.2.2.2).choose_spec.1
    · simp [hf, h]
  obtain ⟨κ', hκ', hle⟩ := exists_pos_le_of_finset s f fun o _ => hfpos o
  refine exists_obliqueRegulariser_of_back' hp hp' hΩ.isOpen hfr hκ hK (by linarith [hθ.1]) a b c
    β γ ha_symm ha_ell ha_uc hb_meas hb_bdd hc_meas hc_bdd hβ_lipx hβ_holt hβ_bdd hγ_lipx
    hγ_holt hγ_bdd hκ' ⟨0, hd⟩ s (fun o ho => (hW o ho).2.2.1) hcov fun o ho hfo => ?_
  have h : P o := ⟨(hW o ho).2.2.1, (hW o ho).2.2.2.1, (hW o ho).2.2.2.2, hfo⟩
  have hspec := (hcharts (W o) h.1 h.2.1 h.2.2.1 h.2.2.2).choose_spec
  have hfo' : f o = (hcharts (W o) h.1 h.2.1 h.2.2.1 h.2.2.2).choose := by
    simp [hf, h]
  exact hspec.2.mono hκ'.1 (hfo' ▸ hle o ho)

end ReactionDiffusionLib.ParabolicOblique.Assembly

end

/-!
## The regulariser input of the provider from a uniform chart interface

The provider of the target theorem (`parabolic_obliqueRobin_W12p_of_inputs`) takes the input

  `hreg : ∃ λ_E, ∀ T λ, λ_E ≤ λ → ObliqueRegulariser p (parabolicCyl Ω T) a b c β γ λ`.

The main form is `exists_obliqueRegulariser_of_frozen_perChart` (`RegulariserPerChart`), whose
chart hypothesis allows the ellipticity constant `κ′` to depend on the chart pair (as it must:
`IsFlatChartPair` bounds no chart derivative). This section keeps the special case of one constant
`κ′ ∈ (0, 1)` for all chart pairs, as a corollary.

* `exists_obliqueRegulariser_of_frozen`.

### References

* N. V. Krylov, *Lectures on Elliptic and Parabolic Equations in Sobolev Spaces*, GSM 96,
  §§8.4–8.5 (partitions of unity, flattening the boundary and the regularizer).
-/

@[expose] public section

namespace ReactionDiffusionLib.ParabolicOblique.Assembly

open MeasureTheory Set ReactionDiffusionLib.Krylov ReactionDiffusionLib.ParabolicOblique.Flatten
open scoped ENNReal NNReal

/-- The provider's `hreg` from the target theorem's hypotheses and a chart interface with one
ellipticity constant for all chart pairs (a special case of
`exists_obliqueRegulariser_of_frozen_perChart`). -/
theorem exists_obliqueRegulariser_of_frozen (d : ℕ) (hd : 0 < d) {p : ℝ≥0∞} (hp : 1 < p)
    (hp' : p < ∞)
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : TauCeti.PDE.IsC11Domain hd Ω)
    {κ K θ : ℝ} (hκ : 0 < κ ∧ κ < 1) (hK : 0 ≤ K) (hθ : 1 / 2 < θ ∧ θ ≤ 1)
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
    (hcharts : ∃ κ' : ℝ, (0 < κ' ∧ κ' < 1) ∧ ∀ W : Set (EuclideanSpace ℝ (Fin d)),
      IsOpen W → Bornology.IsBounded W → IsFlatChartPair p hd Ω W →
      (∃ x ∈ W, x ∈ frontier Ω) → ChartBackOn p κ' ⟨0, hd⟩ Ω a b c β γ W) :
    ∃ lamE : ℝ, ∀ T : WithBot ℝ, ∀ lam : ℝ, lamE ≤ lam →
      ObliqueRegulariser p (parabolicCyl Ω T) a b c β γ lam := by
  obtain ⟨κ', hκ', hch⟩ := hcharts
  exact exists_obliqueRegulariser_of_frozen_perChart d hd hp hp' hΩ hκ hK hθ a b c β γ ha_symm
    ha_ell ha_uc hb_meas hb_bdd hc_meas hc_bdd hβ_lipx hβ_holt hβ_bdd hγ_lipx hγ_holt hγ_bdd
    fun W hWo hWb hWp hWf => ⟨κ', hκ'.1, hch W hWo hWb hWp hWf⟩

end ReactionDiffusionLib.ParabolicOblique.Assembly

end

/-!
## The chart set, the margin set and the spatial cut-off of a flattening chart pair

Chart-level inputs of `chartBackOn_of_boxes` (`ChartBoxAssembly`) from the components of
`IsFlatChartPair p hd Ω W` (`Flatten.Package`), for the flat chart set
`W_o = {x : x ∈ W}` (the set `W` in the coordinates `Fin (n + 1) → ℝ`):

* `flatPair_wo`: `W_o` is open, `Ψ ∘ Φ = id` on `W_o`, `Φ(W_o) ⊆ B_{r/4}(y₀)`, `Φ ∘ Ψ = id`
  near `Φ(W_o)`, and `(t, Φ x) ∈ N_T ⟺ (t, x) ∈ Q_T` on `W_o` for every `T`
  (the inputs `hWo`, `hΨΦ`, `hloc`, `hflat`);
* `marginSet`, `isCompact_closure_marginSet`, `closure_marginSet_subset`: for `W` bounded and
  `δ > 0`, the points whose closed `δ/2`-ball lies in `W` form a set with compact closure
  inside `W_o` (the shrunken set of `chartBackOn_of_margin`);
* `exists_chart_spatialCut`: for a compact `K` inside an open `U`, a cut-off `φ(t, x) = ζ(x)`
  in `IsC2Bdd`, zero off a compact `S ⊆ U`, with uniform bounds of `φ` and `D_x φ`, and equal
  to `1` near every `(t, x)` with `x` in an open `V ⊇ K` (the inputs `hφ`, `hφK`, `hΛφ`, `hφX`,
  `hS`, `hSW`, `hφS` and the alternative `φ =ᶠ 1` of `hcase`).

### References

* N. V. Krylov, *Lectures on Elliptic and Parabolic Equations in Sobolev Spaces*, GSM 96,
  §8.4 (flattening the boundary, partitions of unity).
-/

@[expose] public section

namespace ReactionDiffusionLib.ParabolicOblique.Assembly

open MeasureTheory Filter Topology Set Metric ReactionDiffusionLib.Krylov
  ReactionDiffusionLib.ParabolicOblique.HalfSpaceNeumann
open scoped ENNReal NNReal

variable {n : ℕ}

/-- **The flat chart set of a flattening chart pair.** -/
theorem flatPair_wo {Ω W : Set (EuclideanSpace ℝ (Fin (n + 1)))}
    {Ψ Φ : (Fin (n + 1) → ℝ) → Fin (n + 1) → ℝ} {y₀ : Fin (n + 1) → ℝ} {r : ℝ}
    (hflat : ∀ y ∈ ball y₀ r, WithLp.toLp 2 (Ψ y) ∈ Ω ↔ 0 < y ⟨0, n.succ_pos⟩)
    (hΦΨ : ∀ y ∈ ball y₀ r, Φ (Ψ y) = y) (hW : IsOpen W)
    (hWsub : ∀ y, WithLp.toLp 2 (Ψ y) ∈ W → y ∈ ball y₀ (r / 4))
    (hΨΦ : ∀ x ∈ W, Ψ (Φ (WithLp.ofLp x)) = WithLp.ofLp x) (hr : 0 < r) :
    IsOpen {x : Fin (n + 1) → ℝ | WithLp.toLp 2 x ∈ W} ∧
      (∀ x ∈ {x : Fin (n + 1) → ℝ | WithLp.toLp 2 x ∈ W}, Ψ (Φ x) = x) ∧
      (∀ x ∈ {x : Fin (n + 1) → ℝ | WithLp.toLp 2 x ∈ W}, Φ x ∈ ball y₀ (r / 4)) ∧
      (∀ x ∈ {x : Fin (n + 1) → ℝ | WithLp.toLp 2 x ∈ W}, ∀ᶠ y in 𝓝 (Φ x), Φ (Ψ y) = y) ∧
      ∀ (T : WithBot ℝ) (t : ℝ), ∀ x ∈ {x : Fin (n + 1) → ℝ | WithLp.toLp 2 x ∈ W},
        (t, Φ x) ∈ neumannCyl (0 : Fin (n + 1)) T ↔ (t, x) ∈ parabolicCyl Ω T := by
  have hid : ∀ x ∈ {x : Fin (n + 1) → ℝ | WithLp.toLp 2 x ∈ W}, Ψ (Φ x) = x :=
    fun x hx => hΨΦ _ hx
  have hball : ∀ x ∈ {x : Fin (n + 1) → ℝ | WithLp.toLp 2 x ∈ W}, Φ x ∈ ball y₀ (r / 4) :=
    fun x hx => hWsub _ (by rw [hid x hx]; exact hx)
  have hsub : ball y₀ (r / 4) ⊆ ball y₀ r := ball_subset_ball (by linarith)
  refine ⟨hW.preimage (PiLp.continuous_toLp 2 _), hid, hball, fun x hx => ?_,
    fun T t x hx => ?_⟩
  · filter_upwards [isOpen_ball.mem_nhds (hsub (hball x hx))] with y hy using hΦΨ y hy
  · have h := hflat (Φ x) (hsub (hball x hx))
    rw [hid x hx] at h
    simp only [neumannCyl, parabolicCyl, mem_inter_iff, mem_ofPred_eq]
    exact and_congr_right fun _ => h.symm

/-- The points whose closed `δ/2`-ball lies in `W` (in the coordinates `Fin (n + 1) → ℝ`). -/
def marginSet (W : Set (EuclideanSpace ℝ (Fin (n + 1)))) (δ : ℝ) : Set (Fin (n + 1) → ℝ) :=
  {y | ∀ z : Fin (n + 1) → ℝ, dist z y ≤ δ / 2 → WithLp.toLp 2 z ∈ W}

theorem isCompact_closure_marginSet {W : Set (EuclideanSpace ℝ (Fin (n + 1)))}
    (hWb : Bornology.IsBounded W) (δ : ℝ) (hδ : 0 < δ) : IsCompact (closure (marginSet W δ)) := by
  obtain ⟨R, hR⟩ := isBounded_iff_forall_norm_le.1 hWb
  have hb : Bornology.IsBounded (marginSet W δ) := by
    refine isBounded_iff_forall_norm_le.2 ⟨R, fun y hy => ?_⟩
    have hyW := hR _ (hy y (by rw [dist_self]; positivity))
    refine (pi_norm_le_iff_of_nonneg ((norm_nonneg _).trans hyW)).2 fun i => ?_
    exact (PiLp.norm_apply_le (WithLp.toLp 2 y) i).trans hyW
  exact isCompact_of_isClosed_isBounded isClosed_closure hb.closure

theorem closure_marginSet_subset {W : Set (EuclideanSpace ℝ (Fin (n + 1)))} {δ : ℝ}
    (hδ : 0 < δ) : closure (marginSet W δ) ⊆ {x : Fin (n + 1) → ℝ | WithLp.toLp 2 x ∈ W} := by
  intro y hy
  obtain ⟨y', hy', hd⟩ := Metric.mem_closure_iff.1 hy (δ / 2) (half_pos hδ)
  exact hy' y hd.le

/-- **The spatial cut-off of a chart.** -/
theorem exists_chart_spatialCut {K U : Set (Fin (n + 1) → ℝ)} (hK : IsCompact K) (hU : IsOpen U)
    (hKU : K ⊆ U) :
    ∃ (φ : ℝ × (Fin (n + 1) → ℝ) → ℝ) (S : Set (Fin (n + 1) → ℝ)) (Kφ Λφ : ℝ),
      IsC2Bdd φ ∧ (∀ z, |φ z| ≤ Kφ) ∧ 0 ≤ Λφ ∧ (∀ i z, |dX φ i z| ≤ Λφ) ∧ IsCompact S ∧
      S ⊆ U ∧ (∀ z, z.2 ∉ S → φ z = 0) ∧
      ∃ V : Set (Fin (n + 1) → ℝ), IsOpen V ∧ K ⊆ V ∧
        ∀ z : ℝ × (Fin (n + 1) → ℝ), z.2 ∈ V → φ =ᶠ[𝓝 z] fun _ => 1 := by
  obtain ⟨ζ, hζs, hζc, hζU, -, V, hVo, hKV, hζ1⟩ := exists_cutoff_nhds_compact hU hK hKU
  set φ : ℝ × (Fin (n + 1) → ℝ) → ℝ := fun z => ζ z.2 with hφdef
  have hφ : IsC2Bdd φ := isC2Bdd_snd (hζs.of_le (by simp)) hζc
  obtain ⟨-, ⟨Kφ, hKφ⟩, -, hX, -⟩ := id hφ
  choose C hC using hX
  refine ⟨φ, tsupport ζ, Kφ, ∑ i, |C i|, hφ, hKφ, by positivity, fun i z => ?_, hζc, hζU,
    fun z hz => (image_eq_zero_of_notMem_tsupport hz : ζ z.2 = 0), V, hVo, hKV,
    fun z hz => ?_⟩
  · exact (hC i z).trans ((le_abs_self _).trans
      (Finset.single_le_sum (f := fun j => |C j|) (fun j _ => abs_nonneg _) (Finset.mem_univ i)))
  · filter_upwards [continuous_snd.continuousAt.preimage_mem_nhds (hVo.mem_nhds hz)] with w hw
    exact hζ1 _ hw

end ReactionDiffusionLib.ParabolicOblique.Assembly

end

/-!
## The chart interface from per-box geometry, without the spatial cut-off

`chartBackOn_of_boxes` (`ChartBoxAssembly`) needs a spatial cut-off `φ` (zero off a compact
`S ⊆ W_o`) fixed before the margin `δ_m`. Here the cut-off is chosen after the margin, through
`chartBackOn_of_margin` (`RegulariserPerChart`) on the shrunken sets
`W′ = {x : B̄_{δ/2}(x) ⊆ W}` with the cut-off of `exists_chart_spatialCut` (`ChartPairWo`),
equal to `1` near the closure of `W′`. The per-box input then no longer mentions the cut-off:

`ChartBoxGeom`: for every margin `δ_m > 0` and `ε > 0` there is `r₀ > 0` such that for `r ≤ r₀`
every lattice box meeting `Ω` and `Ωᶜ` whose `δ_m`-neighbourhood lies in `W` has an anchor
`(t₀, y₁)`, a gauge base point `e` (`e_0 = 0`) and a frozen matrix `A ∈ IsCh4Coeff κ′` with: the
flat set `E` of the box inside `B_{1/4}(e)`; the cylinder condition `hgeo′` of
`backTransportData_of_chart`; the *nearness* condition — a point `y` whose straightened flat
image `Φ̃⁻¹(t, Φ y)` meets `symThick 0 E (2δ)` lies within `δ_m` of the box; and the
oscillation condition `hosc`.

The conditions `hsupp′`, `hcase`, `hout` of `chartBackOn_of_boxes` follow from the nearness
condition (`chartBackOn_of_boxGeom`).

* `ChartBoxGeom`, **`chartBackOn_of_boxGeom`**.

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

/-- **The per-box geometric input of a chart** (see the section docstring). `L_B` is the
Lipschitz constant of the back map, `δ = deltaFlat L_B r`. -/
def ChartBoxGeom (Ω W : Set (EuclideanSpace ℝ (Fin (n + 1))))
    (Ψ Φ : (Fin (n + 1) → ℝ) → Fin (n + 1) → ℝ)
    (DΦ : (Fin (n + 1) → ℝ) → (Fin (n + 1) → ℝ) →L[ℝ] (Fin (n + 1) → ℝ))
    (a' : ℝ × (Fin (n + 1) → ℝ) → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (ψ V1 : ℝ × EuclideanSpace ℝ (Fin n) → ℝ) (V' : Fin n → ℝ × EuclideanSpace ℝ (Fin n) → ℝ)
    (rs τ : ℝ) (y₀ : Fin (n + 1) → ℝ) (ρ LB κ' : ℝ) : Prop :=
  ∀ δm : ℝ, 0 < δm → ∀ ε : ℝ, 0 < ε → ∃ r₀ : ℝ, 0 < r₀ ∧
    ∀ r : ℝ, 0 < r → r ≤ r₀ → ∀ (T : WithBot ℝ) (q : ℤ × (Fin (n + 1) → ℤ)),
      (∃ x ∈ latSpBox r q, WithLp.toLp 2 x ∈ Ω) →
      (∃ x ∈ latSpBox r q, WithLp.toLp 2 x ∉ Ω) →
      (∀ y : Fin (n + 1) → ℝ, (∃ x ∈ latSpBox r q, dist y x ≤ δm) → WithLp.toLp 2 y ∈ W) →
      ∃ (t₀ : ℝ) (y₁ : EuclideanSpace ℝ (Fin n)) (e : ℝ × (Fin (n + 1) → ℝ))
        (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ),
        e.2 0 = 0 ∧ (IsCh4Coeff κ' fun _ => A) ∧
        (∀ y ∈ chartFlatSet Ψ (straightenGlob ψ V1 V' rs τ t₀ y₁) T r q, y ∈ ball e (1 / 4)) ∧
        (∀ z ∈ neumannCyl (0 : Fin (n + 1)) T,
          ((|z.1 - t₀| ≤ τ ∧ dist (Function.update z.2 0 0) (finBdry y₁) < rs) ∧
              Function.update z.2 0 0 ∈ closedBall y₀ ρ ∧ z.2 ∈ closedBall y₀ ρ) ∨
            timeMap (invFam (straightenGlob ψ V1 V' rs τ t₀ y₁)) z ∉
              symThick 0 (chartFlatSet Ψ (straightenGlob ψ V1 V' rs τ t₀ y₁) T r q)
                (2 * deltaFlat LB r)) ∧
        (∀ (t : ℝ) (y : Fin (n + 1) → ℝ),
          timeMap (invFam (straightenGlob ψ V1 V' rs τ t₀ y₁)) (t, Φ y) ∈
              symThick 0 (chartFlatSet Ψ (straightenGlob ψ V1 V' rs τ t₀ y₁) T r q)
                (2 * deltaFlat LB r) →
            ∃ x ∈ latSpBox r q, dist y x ≤ δm) ∧
        ∀ z ∈ thickening (2 * deltaFlat LB r)
            (chartFlatSet Ψ (straightenGlob ψ V1 V' rs τ t₀ y₁) T r q),
          0 < z.2 0 → ∀ i j,
          |pushA (spA a' Ψ DΦ)
              (DinvFam (straightenGlobD ψ V1 V' rs τ t₀ y₁) (straightenGlob ψ V1 V' rs τ t₀ y₁))
              (timeMap (straightenGlob ψ V1 V' rs τ t₀ y₁)) z i j - A i j| ≤ ε

/-- **`ChartBackOn` from per-box geometry, the spatial cut-off chosen per margin.** The
hypotheses of `chartBackOn_of_boxes` with the chart set data (`W_o`, `S`, `φ`) replaced by the
components of the flattening chart pair on `W` (bounded), and `hbox` by `ChartBoxGeom`. -/
theorem chartBackOn_of_boxGeom {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp : p ≠ ∞)
    {a a' : ℝ × (Fin (n + 1) → ℝ) → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    {b b' : Fin (n + 1) → ℝ × (Fin (n + 1) → ℝ) → ℝ} {c c' : ℝ × (Fin (n + 1) → ℝ) → ℝ}
    {β : Fin (n + 1) → ℝ × (Fin (n + 1) → ℝ) → ℝ} {γ : ℝ × (Fin (n + 1) → ℝ) → ℝ}
    {Ψ : (Fin (n + 1) → ℝ) → Fin (n + 1) → ℝ}
    {DΨ : (Fin (n + 1) → ℝ) → (Fin (n + 1) → ℝ) →L[ℝ] (Fin (n + 1) → ℝ)}
    {s : ℝ} (hs : s * s = 1) {y₀ : Fin (n + 1) → ℝ} {ρ : ℝ} (hρ : 0 < ρ)
    {V1 : ℝ × EuclideanSpace ℝ (Fin n) → ℝ} {V' : Fin n → ℝ × EuclideanSpace ℝ (Fin n) → ℝ}
    (hV1e : V1 = chartV1 (sliceCoeff β Ψ (invCoeff DΨ)) s y₀ ρ)
    (hV'e : V' = chartV' (sliceCoeff β Ψ (invCoeff DΨ)) s y₀ ρ)
    {θ KV LV HV : ℝ} (hV1 : IsBoundaryCoeff θ KV LV HV V1)
    (hV' : ∀ j, IsBoundaryCoeff θ KV LV HV (V' j))
    {mc : ℝ × EuclideanSpace ℝ (Fin n) → ℝ} (hmce : mc = chartM γ Ψ s y₀ ρ) {Km Lm Hm : ℝ}
    (hmc : IsBoundaryCoeff θ Km Lm Hm mc) (hθ : 1 / 2 < θ) (hHm : 0 ≤ Hm) (hLm : 0 ≤ Lm)
    {KG LG HG : ℝ}
    (hFB : ∀ i, IsBoundaryCoeff θ KG LG HG (globCoeff (flatCoeff β Ψ DΨ i) y₀ ρ))
    (hGB : IsBoundaryCoeff θ KG LG HG (globCoeff (fun z => γ (spaceMap Ψ z)) y₀ ρ))
    (hLG : 0 ≤ LG)
    {ψg : ℝ × (Fin n → ℝ) → ℝ} (hψg : ContDiff ℝ 2 ψg) (hψgc : HasCompactSupport ψg)
    (hψg1 : ∫ q, ψg q = 1)
    {ψ : ℝ × EuclideanSpace ℝ (Fin n) → ℝ} (hψ : ContDiff ℝ 1 ψ) (hψc : HasCompactSupport ψ)
    (hψ1 : ∫ q, ψ q = 1) {rs τ : ℝ} (hrs : 0 < rs)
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
    {Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))} (hΩ : IsOpen Ω)
    {Φ : (Fin (n + 1) → ℝ) → Fin (n + 1) → ℝ}
    {DΦ : (Fin (n + 1) → ℝ) → (Fin (n + 1) → ℝ) →L[ℝ] (Fin (n + 1) → ℝ)}
    {K L : ℝ≥0} {M : ℝ} (hΨ : ∀ y, HasFDerivAt Ψ (DΨ y) y) (hΦ : ∀ x, HasFDerivAt Φ (DΦ x) x)
    (hDΦ : LipschitzWith K DΦ) (hM : ∀ x, ‖DΦ x‖ ≤ M) (hanti : AntilipschitzWith L Φ)
    {W : Set (EuclideanSpace ℝ (Fin (n + 1)))} {rc : ℝ} (hrc : 0 < rc)
    (hflatc : ∀ y ∈ ball y₀ rc, WithLp.toLp 2 (Ψ y) ∈ Ω ↔ 0 < y ⟨0, n.succ_pos⟩)
    (hΦΨ : ∀ y ∈ ball y₀ rc, Φ (Ψ y) = y) (hW : IsOpen W)
    (hWsub : ∀ y, WithLp.toLp 2 (Ψ y) ∈ W → y ∈ ball y₀ (rc / 4))
    (hΨΦ : ∀ x ∈ W, Ψ (Φ (WithLp.ofLp x)) = WithLp.ofLp x) (hWb : Bornology.IsBounded W)
    (hΨm : Measurable Ψ) {KΨ LΨ : ℝ≥0} (hΨlip : LipschitzWith KΨ Ψ)
    (hΨanti : AntilipschitzWith LΨ Ψ)
    (hcoef : ∀ T : WithBot ℝ, ∀ᵐ z ∂(volume.restrict (parabolicCyl Ω T)),
      a z = a' z ∧ (∀ i, b i z = b' i z) ∧ c z = c' z)
    {Ka Kb Kc : ℝ} (hKa : 0 ≤ Ka) (hKb : 0 ≤ Kb)
    (ham : ∀ i j, Measurable fun z => spA a' Ψ DΦ z i j)
    (hbm : ∀ i, Measurable (spB a' b' Ψ DΦ i)) (haK : ∀ z i j, |spA a' Ψ DΦ z i j| ≤ Ka)
    (hbK : ∀ z i, |spB a' b' Ψ DΦ i z| ≤ Kb) (hcm : Measurable c') (hcK : ∀ z, |c' z| ≤ Kc)
    {κ' : ℝ}
    (hG : ChartBoxGeom Ω W Ψ Φ DΦ a' ψ V1 V' rs τ y₀ ρ (max 1 (KΨ * (M₁ + H₁))) κ') :
    ChartBackOn p κ' (0 : Fin (n + 1)) Ω a b c β γ W := by
  refine chartBackOn_of_margin fun δ hδ => ?_
  obtain ⟨hWo, hid, -, hloc, hflat⟩ := flatPair_wo hflatc hΦΨ hW hWsub hΨΦ hrc
  obtain ⟨φ, S, Kφ, Λφ, hφ, hφK, hΛφ, hφX, hS, hSW, hφS, V, -, hKV, hφ1⟩ :=
    exists_chart_spatialCut (isCompact_closure_marginSet hWb δ hδ) hWo
      (closure_marginSet_subset hδ)
  have hVS : V ⊆ S := fun x hx => by
    by_contra hxS
    have h1 : φ (0, x) = 1 := (hφ1 (0, x) hx).eq_of_nhds
    rw [hφS (0, x) hxS] at h1
    exact zero_ne_one h1
  set W' : Set (EuclideanSpace ℝ (Fin (n + 1))) := WithLp.ofLp ⁻¹' marginSet W δ with hW'
  have hmar : ∀ y : Fin (n + 1) → ℝ, WithLp.toLp 2 y ∈ W' → y ∈ marginSet W δ :=
    fun y hy => hy
  have hW'W : ∀ y : Fin (n + 1) → ℝ, WithLp.toLp 2 y ∈ W' → WithLp.toLp 2 y ∈ W :=
    fun y hy => hmar y hy y (by rw [dist_self]; positivity)
  refine ⟨W', ?_, fun y hy => hy⟩
  refine chartBackOn_of_boxes hp1 hp hs hρ hV1e hV'e hV1 hV' hmce hmc hθ hHm hLm hFB hGB hLG
    hψg hψgc hψg1 hψ hψc hψ1 hrs hfam hfamI hsurj hsign hΩ hΨ hΦ hDΦ hM hanti hWo hS hSW hid
    hloc hflat hφ hφK hΛφ hφX hφS hΨm hΨlip hΨanti hcoef hKa hKb ham hbm haK hbK hcm hcK
    (W := W') fun δm hδm ε hε => ?_
  obtain ⟨r₀, hr₀, hr⟩ := hG δm hδm ε hε
  refine ⟨r₀, hr₀, fun r hr0 hrr T q hin hout' hbW => ?_⟩
  obtain ⟨t₀, y₁, e, A, he, hA, hball, hgeo, hnear, hosc⟩ :=
    hr r hr0 hrr T q hin hout' fun y hy => hW'W y (hbW y hy)
  have hnearV : ∀ (t : ℝ) (y : Fin (n + 1) → ℝ),
      timeMap (invFam (straightenGlob ψ V1 V' rs τ t₀ y₁)) (t, Φ y) ∈
        symThick 0 (chartFlatSet Ψ (straightenGlob ψ V1 V' rs τ t₀ y₁) T r q)
          (2 * deltaFlat (max 1 ((KΨ : ℝ) * (M₁ + H₁))) r) → y ∈ V := fun t y h => by
    obtain ⟨x, hx, hxy⟩ := hnear t y h
    exact hKV (subset_closure (hmar y (hbW y ⟨x, hx, hxy⟩)))
  refine ⟨t₀, y₁, e, A, he, hA, hball, hgeo, fun t y hy h => hy (hVS (hnearV t y h)),
    fun z => ?_, fun z _ hzW => ⟨?_, fun h => hzW (hW'W z.2 ?_)⟩, hosc⟩
  · by_cases h : timeMap (invFam (straightenGlob ψ V1 V' rs τ t₀ y₁)) (spaceMap Φ z) ∈
        symThick 0 (chartFlatSet Ψ (straightenGlob ψ V1 V' rs τ t₀ y₁) T r q)
          (2 * deltaFlat (max 1 ((KΨ : ℝ) * (M₁ + H₁))) r)
    · exact Or.inl (hφ1 z (hnearV z.1 z.2 h))
    · exact Or.inr h
  · by_contra hz
    have hzb : z ∈ latBox r q := by
      by_contra hzb
      exact hz (indicator_of_notMem hzb _)
    exact hzW (hW'W z.2 (hbW z.2 ⟨z.2, mem_latSpBox_of_mem_latEnl
      (latBox_subset_latEnl q hzb), by rw [dist_self]; positivity⟩))
  · obtain ⟨x, hx, hxy⟩ := hnear z.1 z.2 h
    exact hbW z.2 ⟨x, hx, hxy⟩

end ReactionDiffusionLib.ParabolicOblique.Assembly

end
