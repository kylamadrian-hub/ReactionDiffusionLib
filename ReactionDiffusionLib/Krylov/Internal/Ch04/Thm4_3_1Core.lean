/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.Krylov.Internal.Ch04.Thm4_3_1West

/-!
# Theorem 4.3.1 for smooth coefficients and `u ∈ C_0^∞`, mollified in `x`

Krylov, GSM 96, proof of Theorem 4.3.1 (p. 105), after the reductions "we may certainly assume
that the `a^{ij}` are infinitely differentiable [...] `u ∈ C_0^∞(ℝ^{d+1})`".

Fix `R = νr`, `μ = R^{-2}`, the cut-off `ζ` (`zetaCut R`), `f = Lu + u_t`, and a mollifier `ρ`
in `x` supported in `{|y| < R/(8(d+1))}`. Instead of solving `Lw + w_t = fζ` with `λ = 0` on
`ℝ^{d+1}_0` (Remark 2.5.4), we solve `LW + W_t − μW = G := e^{μt} f ζ` in `W^{1,2}_2(ℝ^{d+1})`
(Theorem 2.2.12, `λ = μ > 0`) and put `w = e^{−μt} W`, so that `Lw + w_t = fζ`. With the
approximating sequence `φ` of `W` and `χ = e^{μt}u − φ`:
* `v = e^{−μt} limX χ ρ` is infinitely differentiable (`IsAppSeq.contDiff_limX`) and
  `Lv + v_t = e^{−μt} ρ *_x (e^{μt} f (1 − ζ)) = 0` in `Q_{R/2}` (`core_caloric`), so Theorem
  4.2.6 applies with `ν/2 ≥ 2`;
* `ρ *_x u_xx = v_xx + W'` with `W' = e^{−μt} limX φ (D D ρ)`, and
  `∫_{Q_R} |W'|² ≤ N² e² ∫_{Q_R} |f|²` (`core_W_le`, Theorem 2.2.12 on `ℝ^{d+1}_0`).
Then Krylov's computation on p. 106 gives (`core_delta`)
`⨍_{Q_r} |ρ *_x u_xx − (ρ *_x u_xx)_{Q_r}|²
  ≤ C ν^{d+2} ⨍_{Q_R} |f|² + C ν^{-2} ⨍_{Q_R} |ρ *_x u_xx|²`.
-/

@[expose] public section

namespace ReactionDiffusionLib.Krylov

open MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal NNReal

variable {d : ℕ}

/-- `Lu + u_t`. -/
noncomputable def heatF (a : ℝ → Matrix (Fin d) (Fin d) ℝ) (u : ℝ × (Fin d → ℝ) → ℂ)
    (z : ℝ × (Fin d → ℝ)) : ℂ :=
  modelOp a (dXXcF u) z + dTcF u z

theorem heatF_eq_heatA (a : ℝ → Matrix (Fin d) (Fin d) ℝ) (u : ℝ × (Fin d → ℝ) → ℂ) :
    heatF a u = heatA a 0 u := by
  funext z; simp only [heatF, heatA, dTcF, dd, Complex.ofReal_zero, zero_mul, sub_zero]; ring

theorem expC_mul_expC (μ t : ℝ) :
    (Real.exp (-μ * t) : ℂ) * (Real.exp (μ * t) : ℂ) = 1 := by
  rw [← Complex.ofReal_mul, ← Real.exp_add]; simp

theorem norm_expC_le_one {μ t : ℝ} (hμ : 0 ≤ μ) (ht : 0 ≤ t) : ‖(Real.exp (-μ * t) : ℂ)‖ ≤ 1 := by
  rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff]
  nlinarith

/-- The data of the proof for fixed `R`, `ρ`. -/
structure CoreData (a : ℝ → Matrix (Fin d) (Fin d) ℝ) (R : ℝ) (u : ℝ × (Fin d → ℝ) → ℂ)
    (ρ : (Fin d → ℝ) → ℝ) (φ : ℕ → ℝ × (Fin d → ℝ) → ℂ) : Prop where
  hR : 0 < R
  ha : IsSmoothCoeff a
  hu : IsTestC u
  hρ : IsTestX ρ
  hρ0 : ∀ y, 0 ≤ ρ y
  hρ1 : ∫ y, ρ y = 1
  hρs : ∀ y, ρ y ≠ 0 → ‖y‖ < R / (8 * (d + 1))
  app : IsAppSeq a (1 / R ^ 2)
    (fun z => (Real.exp (1 / R ^ 2 * z.1) : ℂ) * ((zetaCut R z : ℂ) * heatF a u z)) φ

namespace CoreData

variable {a : ℝ → Matrix (Fin d) (Fin d) ℝ} {R : ℝ} {u : ℝ × (Fin d → ℝ) → ℂ}
  {ρ : (Fin d → ℝ) → ℝ} {φ : ℕ → ℝ × (Fin d → ℝ) → ℂ}

/-- `U = e^{μt} u`. -/
noncomputable def U (R : ℝ) (u : ℝ × (Fin d → ℝ) → ℂ) : ℝ × (Fin d → ℝ) → ℂ :=
  fun z => (Real.exp (1 / R ^ 2 * z.1) : ℂ) * u z

theorem U_def (R : ℝ) (u : ℝ × (Fin d → ℝ) → ℂ) :
    U R u = fun z => (Real.exp (1 / R ^ 2 * z.1) : ℂ) * u z := rfl

/-- `G = e^{μt} ζ f`. -/
noncomputable def G (a : ℝ → Matrix (Fin d) (Fin d) ℝ) (R : ℝ) (u : ℝ × (Fin d → ℝ) → ℂ)
    (z : ℝ × (Fin d → ℝ)) : ℂ :=
  (Real.exp (1 / R ^ 2 * z.1) : ℂ) * ((zetaCut R z : ℂ) * heatF a u z)

theorem isTestC_heatF (h : CoreData a R u ρ φ) : IsTestC (heatF a u) := by
  rw [heatF_eq_heatA]; exact h.hu.heat h.ha 0

theorem isTestC_U (h : CoreData a R u ρ φ) : IsTestC (U R u) := h.hu.mul_time (contDiff_expC _)

theorem isTestC_G (h : CoreData a R u ρ φ) : IsTestC (G a R u) := by
  have h1 : IsTestC fun z => (zetaCut R z : ℂ) * heatF a u z :=
    ⟨(Complex.ofRealCLM.contDiff.comp (contDiff_zetaCut R)).mul h.isTestC_heatF.1,
      h.isTestC_heatF.2.mul_left⟩
  exact h1.mul_time (contDiff_expC _)

theorem heatA_U (h : CoreData a R u ρ φ) (z : ℝ × (Fin d → ℝ)) :
    heatA a (1 / R ^ 2) (U R u) z = (Real.exp (1 / R ^ 2 * z.1) : ℂ) * heatF a u z := by
  rw [U_def, heatA_exp_mul a _ _ h.hu.1, sub_self, heatF_eq_heatA]

/-- The approximating sequence `χ = e^{μt}u − φ`. -/
theorem app_chi (h : CoreData a R u ρ φ) :
    IsAppSeq a (1 / R ^ 2) (heatA a (1 / R ^ 2) (U R u) - G a R u) fun n => U R u - φ n :=
  h.app.const_sub h.isTestC_U

theorem isTestC_K (h : CoreData a R u ρ φ) :
    IsTestC (heatA a (1 / R ^ 2) (U R u) - G a R u) :=
  (h.isTestC_U.heat h.ha _).sub h.isTestC_G

/-- The `L`-caloric part `v = e^{−μt} limX χ ρ`. -/
noncomputable def v (R : ℝ) (u : ℝ × (Fin d → ℝ) → ℂ) (ρ : (Fin d → ℝ) → ℝ)
    (φ : ℕ → ℝ × (Fin d → ℝ) → ℂ) : ℝ × (Fin d → ℝ) → ℂ :=
  fun z => (Real.exp (-(1 / R ^ 2) * z.1) : ℂ) * limX (fun n => U R u - φ n) ρ z

theorem v_def (R : ℝ) (u : ℝ × (Fin d → ℝ) → ℂ) (ρ : (Fin d → ℝ) → ℝ)
    (φ : ℕ → ℝ × (Fin d → ℝ) → ℂ) :
    v R u ρ φ = fun z => (Real.exp (-(1 / R ^ 2) * z.1) : ℂ) * limX (fun n => U R u - φ n) ρ z :=
  rfl

theorem contDiff_limX_chi (h : CoreData a R u ρ φ) :
    ContDiff ℝ ∞ (limX (fun n => U R u - φ n) ρ) :=
  h.app_chi.contDiff_limX h.ha h.isTestC_K h.hρ

theorem contDiff_v (h : CoreData a R u ρ φ) : ContDiff ℝ ∞ (v R u ρ φ) :=
  ((contDiff_expC _).comp contDiff_fst).mul h.contDiff_limX_chi

/-- `ρ *_x K = 0` in `Q_{R/2}`, `K = e^{μt} f (1 − ζ)`. -/
theorem xconv_K_eq_zero (h : CoreData a R u ρ φ) {z : ℝ × (Fin d → ℝ)}
    (hz : z ∈ cylQ d (R / 2)) : xconv ρ (heatA a (1 / R ^ 2) (U R u) - G a R u) z = 0 := by
  have hR := h.hR
  obtain ⟨⟨hz1, hz2⟩, hzx⟩ := hz
  rw [mem_eBall_iff (by positivity)] at hzx
  simp only [xconv]
  refine integral_eq_zero_of_ae (Eventually.of_forall fun y => ?_)
  by_cases hy : ρ y = 0
  · simp [hy]
  have hy' := h.hρs y hy
  have hζ : zetaCut R (z - ((0 : ℝ), y)) = 1 := by
    rw [sub_zero_prod]
    refine zetaCut_eq_one hR (by simp only; nlinarith) ?_
    refine (sum_sq_sub_le z.2 y).trans ?_
    have hd : (0 : ℝ) ≤ d := Nat.cast_nonneg d
    have h1 : ((d : ℝ) + 1) * ‖y‖ ≤ R / 8 := by
      have := hy'.le
      rw [le_div_iff₀ (by positivity)] at this
      nlinarith
    have h2 : (d : ℝ) * ‖y‖ ^ 2 ≤ R ^ 2 / 64 := by
      have hy0 := norm_nonneg y
      nlinarith [mul_nonneg hd hy0, sq_nonneg (‖y‖), mul_self_nonneg (((d : ℝ) + 1) * ‖y‖)]
    nlinarith
  simp only [Pi.sub_apply]
  rw [heatA_U h, G, hζ]
  simp

/-- **`v` is `L`-caloric in `Q_{R/2}`.** -/
theorem caloric (h : CoreData a R u ρ φ) (hsym : ∀ t i j, a t i j = a t j i) :
    ∀ z ∈ cylQ d (R / 2), modelOp a (dXXcF (v R u ρ φ)) z + dTcF (v R u ρ φ) z = 0 := by
  intro z hz
  set χ := fun n => U R u - φ n
  set Φ := limX χ ρ
  have hΦ := h.contDiff_limX_chi
  have happ := h.app_chi
  have e1 : modelOp a (dXXcF (v R u ρ φ)) z + dTcF (v R u ρ φ) z = heatA a 0 (v R u ρ φ) z := by
    rw [← heatF_eq_heatA]; rfl
  rw [e1, v_def, heatA_exp_mul a 0 _ hΦ z, zero_sub, neg_neg]
  have hT := happ.dd_dirT_limX h.ha h.isTestC_K h.hρ
  have hX : ∀ i j, dXXcF Φ i j = limX χ (pdX j (pdX i ρ)) := by
    intro i j
    change dd (dirX j) (dd (dirX i) Φ) = _
    rw [happ.dd_dirX_limX h.ha h.isTestC_K h.hρ, happ.dd_dirX_limX h.ha h.isTestC_K (h.hρ.pdX i)]
  have hsum : modelOp a (dXXcF Φ) z =
      ∑ i, ∑ j, (a z.1 i j : ℂ) * limX χ (pdX i (pdX j ρ)) z := by
    simp only [modelOp, hX]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [hsym]
  have : heatA a (1 / R ^ 2) Φ z = 0 := by
    simp only [heatA]
    rw [hT, hsum]
    simp only [limT]
    rw [xconv_K_eq_zero h hz]
    ring
  rw [this, mul_zero]

/-- The remainder `W' = e^{−μt} limX φ (D_j D_i ρ)`. -/
noncomputable def W (R : ℝ) (ρ : (Fin d → ℝ) → ℝ) (φ : ℕ → ℝ × (Fin d → ℝ) → ℂ) (i j : Fin d)
    (z : ℝ × (Fin d → ℝ)) : ℂ :=
  (Real.exp (-(1 / R ^ 2) * z.1) : ℂ) * limX φ (pdX j (pdX i ρ)) z

theorem continuous_W (h : CoreData a R u ρ φ) (i j : Fin d) : Continuous (W R ρ φ i j) :=
  ((contDiff_expC _).continuous.comp continuous_fst).mul
    (h.app.continuous_limX ((h.hρ.pdX i).pdX j))

/-- **The decomposition** `ρ *_x u_xx = v_xx + W'`. -/
theorem decomp (h : CoreData a R u ρ φ) (i j : Fin d) (z : ℝ × (Fin d → ℝ)) :
    xconv ρ (dXXcF u i j) z = dXXcF (v R u ρ φ) i j z + W R ρ φ i j z := by
  have hΦ := h.contDiff_limX_chi
  have h1 : dXXcF (v R u ρ φ) i j z =
      (Real.exp (-(1 / R ^ 2) * z.1) : ℂ) * dXXcF (limX (fun n => U R u - φ n) ρ) i j z := by
    rw [v_def, dXXc_mul_time (differentiable_expC _) hΦ]
  have h2 : dXXcF (limX (fun n => U R u - φ n) ρ) i j =
      limX (fun n => U R u - φ n) (pdX j (pdX i ρ)) := by
    change dd (dirX j) (dd (dirX i) _) = _
    rw [h.app_chi.dd_dirX_limX h.ha h.isTestC_K h.hρ,
      h.app_chi.dd_dirX_limX h.ha h.isTestC_K (h.hρ.pdX i)]
  have h3 := h.app.limX_const_sub h.isTestC_U ((h.hρ.pdX i).pdX j) z
  have h4 : xconv (pdX j (pdX i ρ)) (U R u) z =
      (Real.exp (1 / R ^ 2 * z.1) : ℂ) * xconv ρ (dXXcF u i j) z := by
    rw [← xconv_dXXc h.hρ h.isTestC_U i j]
    have : dXXcF (U R u) j i = fun w => (Real.exp (1 / R ^ 2 * w.1) : ℂ) * dXXcF u i j w := by
      rw [U_def, dXXc_mul_time (differentiable_expC _) h.hu.1]
      funext w
      congr 1
      change dd (dirX i) (dd (dirX j) u) w = dd (dirX j) (dd (dirX i) u) w
      rw [dd_comm h.hu.1]
    rw [this, xconv_mul_time ρ (fun t => (Real.exp (1 / R ^ 2 * t) : ℂ)) (dXXcF u i j) z]
  rw [h1, h2, h3, h4, W, mul_sub, ← mul_assoc, expC_mul_expC, one_mul]
  ring

theorem lintegral_G_le (h : CoreData a R u ρ φ) :
    ∫⁻ z in halfSpace d (0 : ℝ), ‖G a R u z‖ₑ ^ 2 ≤
      ENNReal.ofReal (Real.exp 2) * ∫⁻ z in cylQ d R, ‖heatF a u z‖ₑ ^ 2 := by
  have hR := h.hR
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← lintegral_indicator
    (measurableSet_cylQ R)]
  refine (setLIntegral_mono' (isOpen_halfSpace d _).measurableSet fun z hz => ?_).trans
    (setLIntegral_le_lintegral _ _)
  have ht : 0 < z.1 := by simpa [halfSpace] using hz
  by_cases hζ : zetaCut R z = 0
  · simp [G, hζ]
  have hzQ := mem_cylQ_of_zetaCut_ne_zero hR ht hζ
  rw [indicator_of_mem hzQ]
  have hb : ‖G a R u z‖ ≤ Real.exp 1 * ‖heatF a u z‖ := by
    rw [G, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg (Real.exp_pos _).le, Real.norm_of_nonneg (zetaCut_nonneg R z)]
    have h1 : Real.exp (1 / R ^ 2 * z.1) ≤ Real.exp 1 := by
      refine Real.exp_le_exp.2 ?_
      rw [one_div, inv_mul_le_iff₀ (by positivity), mul_one]
      exact hzQ.1.2.le
    have h2 : zetaCut R z * ‖heatF a u z‖ ≤ ‖heatF a u z‖ :=
      mul_le_of_le_one_left (norm_nonneg _) (zetaCut_le_one R z)
    exact mul_le_mul h1 h2 (mul_nonneg (zetaCut_nonneg R z) (norm_nonneg _)) (Real.exp_pos _).le
  calc ‖G a R u z‖ₑ ^ 2 = ENNReal.ofReal (‖G a R u z‖ ^ 2) := by
        rw [← ofReal_norm, ENNReal.ofReal_pow (norm_nonneg _)]
    _ ≤ ENNReal.ofReal ((Real.exp 1 * ‖heatF a u z‖) ^ 2) :=
        ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (norm_nonneg _) hb 2)
    _ = ENNReal.ofReal (Real.exp 2) * ‖heatF a u z‖ₑ ^ 2 := by
        rw [mul_pow, ENNReal.ofReal_mul (by positivity), ← Real.exp_nat_mul,
          ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
        norm_num

theorem ofReal_integral_sq {S : Set (ℝ × (Fin d → ℝ))} {g : ℝ × (Fin d → ℝ) → ℝ}
    (hg : Integrable (fun z => g z ^ 2) (volume.restrict S)) (hg0 : ∀ z, 0 ≤ g z) :
    ENNReal.ofReal (∫ z in S, g z ^ 2) = ∫⁻ z in S, ‖g z‖ₑ ^ 2 := by
  rw [ofReal_integral_eq_lintegral_ofReal hg (Eventually.of_forall fun z => sq_nonneg _)]
  refine lintegral_congr fun z => ?_
  rw [Real.eNorm_of_nonneg (hg0 z), ENNReal.ofReal_pow (hg0 z)]

/-- **The estimate (3) of Krylov for the remainder**:
`∫_{Q_R} |W'|² ≤ N² e² ∫_{Q_R} |f|²`. -/
theorem integral_W_le (h : CoreData a R u ρ φ) {N : ℝ≥0}
    (hN : ∫⁻ z in halfSpace d (0 : ℝ), ∑ i, ∑ j, ‖limX φ (pdX j (pdX i ρ)) z‖ₑ ^ 2 ≤
      ((N : ℝ≥0∞) * eLpNorm (G a R u) 2 (volume.restrict (halfSpace d (0 : ℝ)))) ^ 2) :
    ∫ z in cylQ d R, hessNorm (W R ρ φ) z ^ 2 ≤
      (N : ℝ) ^ 2 * Real.exp 2 * ∫ z in cylQ d R, ‖heatF a u z‖ ^ 2 := by
  have hR := h.hR
  have hQH : cylQ d R ⊆ halfSpace d (0 : ℝ) := fun z hz => by
    simp only [halfSpace, mem_ofPred_eq]; exact_mod_cast hz.1.1
  have hWi : Integrable (fun z => hessNorm (W R ρ φ) z ^ 2) (volume.restrict (cylQ d R)) :=
    integrable_hessNorm_sq (HessL2.of_continuous (fun i j => h.continuous_W i j) R)
  have hfi : Integrable (fun z => ‖heatF a u z‖ ^ 2) (volume.restrict (cylQ d R)) :=
    integrable_norm_sq (memLp_cylQ_of_continuous h.isTestC_heatF.continuous R)
  have hG2 := h.lintegral_G_le
  rw [← eLpNorm_two_sq h.isTestC_G.continuous.aestronglyMeasurable] at hG2
  have key : ENNReal.ofReal (∫ z in cylQ d R, hessNorm (W R ρ φ) z ^ 2) ≤
      ENNReal.ofReal ((N : ℝ) ^ 2 * Real.exp 2 * ∫ z in cylQ d R, ‖heatF a u z‖ ^ 2) := by
    rw [ofReal_integral_sq hWi (fun z => Real.sqrt_nonneg _)]
    have hf' := ofReal_integral_sq hfi (fun z => norm_nonneg _)
    simp only [eNorm_norm] at hf'
    calc ∫⁻ z in cylQ d R, ‖hessNorm (W R ρ φ) z‖ₑ ^ 2
        ≤ ∫⁻ z in cylQ d R, ∑ i, ∑ j, ‖limX φ (pdX j (pdX i ρ)) z‖ₑ ^ 2 := by
          refine setLIntegral_mono' (measurableSet_cylQ R) fun z hz => ?_
          rw [eNorm_hessNorm_sq]
          refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
          gcongr
          rw [W, eNorm_mul]
          refine mul_le_of_le_one_left zero_le ?_
          rw [← ofReal_norm, ENNReal.ofReal_le_one]
          exact norm_expC_le_one (by positivity) hz.1.1.le
      _ ≤ ∫⁻ z in halfSpace d (0 : ℝ), ∑ i, ∑ j, ‖limX φ (pdX j (pdX i ρ)) z‖ₑ ^ 2 :=
          lintegral_mono_set hQH
      _ ≤ ((N : ℝ≥0∞) * eLpNorm (G a R u) 2 (volume.restrict (halfSpace d (0 : ℝ)))) ^ 2 := hN
      _ ≤ (N : ℝ≥0∞) ^ 2 * (ENNReal.ofReal (Real.exp 2) *
            ∫⁻ z in cylQ d R, ‖heatF a u z‖ₑ ^ 2) := by
          rw [mul_pow]; gcongr
      _ = _ := by
          rw [← hf', ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_coe_nnreal,
            ← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_mul (by positivity), mul_assoc]
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 key

end CoreData

end ReactionDiffusionLib.Krylov

end
