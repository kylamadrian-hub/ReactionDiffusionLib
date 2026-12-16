/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.Krylov.Internal.Ch04.Thm4_3_1Delta
public import ReactionDiffusionLib.Krylov.Internal.Ch04.Thm4_3_1Coeff

/-!
# Theorem 4.3.1 for `u ∈ C_0^∞(ℝ^{d+1})`

Krylov, GSM 96, proof of Theorem 4.3.1 (p. 105). For `u ∈ C_0^∞(ℝ^{d+1})`:
* with smooth coefficients (`thm_4_3_1_test_smooth`): `ρ *_x u_xx → u_xx` uniformly as the
  support of the mollifier `ρ` shrinks, and `core_delta` passes to the limit
  (`oscQ_le_of_approx`);
* with measurable coefficients (`thm_4_3_1_test`): "We may certainly assume that the `a^{ij}` are
  infinitely differentiable" — the mollified coefficients `a_n → a` almost everywhere, so
  `L_n u + u_t → Lu + u_t` in `L_2(Q_{νr})` (dominated convergence).
-/

@[expose] public section

namespace ReactionDiffusionLib.Krylov

open MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal NNReal

variable {d : ℕ}

theorem isTestC_G (a : ℝ → Matrix (Fin d) (Fin d) ℝ) (ha : IsSmoothCoeff a) (R : ℝ)
    {u : ℝ × (Fin d → ℝ) → ℂ} (hu : IsTestC u) :
    IsTestC fun z => (Real.exp (1 / R ^ 2 * z.1) : ℂ) * ((zetaCut R z : ℂ) * heatF a u z) := by
  have hf : IsTestC (heatF a u) := by rw [heatF_eq_heatA]; exact hu.heat ha 0
  have h1 : IsTestC fun z => (zetaCut R z : ℂ) * heatF a u z :=
    ⟨(Complex.ofRealCLM.contDiff.comp (contDiff_zetaCut R)).mul hf.1, hf.2.mul_left⟩
  exact h1.mul_time (contDiff_expC _)

/-- **Theorem 4.3.1 for smooth coefficients and `u ∈ C_0^∞`.** -/
theorem thm_4_3_1_test_smooth {κ : ℝ} (hκ : 0 < κ ∧ κ < 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ a : ℝ → Matrix (Fin d) (Fin d) ℝ, IsCh4Coeff κ a → IsSmoothCoeff a →
      ∀ ν r : ℝ, 4 ≤ ν → 0 < r → ∀ u : ℝ × (Fin d → ℝ) → ℂ, IsTestC u →
      oscQ r (dXXcF u) ≤ C * ν ^ (d + 2) * avgN (ν * r) (heatF a u) +
        C * (ν ^ 2)⁻¹ * avgH (ν * r) (dXXcF u) := by
  obtain ⟨C, hC0, hC⟩ := core_delta (d := d) hκ
  refine ⟨4 * C, by positivity, fun a ha has ν r hν hr u hu => ?_⟩
  set R := ν * r
  have hR : 0 < R := by positivity
  have hf : IsTestC (heatF a u) := by rw [heatF_eq_heatA]; exact hu.heat has 0
  have key := oscQ_le_of_approx hr (by linarith : 1 ≤ ν) (A := C * ν ^ (d + 2))
    (B := C * (ν ^ 2)⁻¹) (by positivity) (by positivity) (F := dXXcF u) (f := heatF a u)
    (HessL2.of_continuous (fun i j => (hu.hess i j).continuous) _)
    (memLp_cylQ_of_continuous hf.continuous _) fun ε hε => ?_
  · calc oscQ r (dXXcF u) ≤ 4 * (C * ν ^ (d + 2)) * avgN R (heatF a u) +
          4 * (C * (ν ^ 2)⁻¹) * avgH R (dXXcF u) := key
      _ = _ := by ring
  set η : ℝ := Real.sqrt ε / (d + 1)
  have hη : 0 < η := by positivity
  have hev : ∀ i j, ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ ρ : (Fin d → ℝ) → ℝ, IsTestX ρ →
      (∀ y, 0 ≤ ρ y) → ∫ y, ρ y = 1 → (∀ y, ρ y ≠ 0 → ‖y‖ < δ) →
      ∀ z, ‖xconv ρ (dXXcF u i j) z - dXXcF u i j z‖ ≤ η := by
    intro i j
    obtain ⟨δ0, hδ0, h⟩ := exists_xconv_near (hu.hess i j).continuous (hu.hess i j).2 hη
    filter_upwards [Ioo_mem_nhdsGT hδ0] with δ hδ ρ h1 h2 h3 h4 using
      h ρ h1 h2 h3 fun y hy => (h4 y hy).trans hδ.2
  have hpos : (0 : ℝ) < R / (8 * (d + 1)) := by positivity
  obtain ⟨δ, hδ, hδR⟩ := ((eventually_all.2 fun i => eventually_all.2 fun j => hev i j).and
    (Ioo_mem_nhdsGT hpos)).exists
  obtain ⟨ρ, hρ, hρ0, hρ1, hρs⟩ := exists_mollifier (d := d) hδR.1
  obtain ⟨φ, hφ⟩ := exists_isAppSeq hκ.1 ha (μ := 1 / R ^ 2) (by positivity)
    ((isTestC_G a has R hu).memLp 2 volume)
  have hcore : CoreData a R u ρ φ :=
    ⟨hR, has, hu, hρ, hρ0, hρ1, fun y hy => (hρs y hy).trans hδR.2, hφ⟩
  refine ⟨fun i j => xconv ρ (dXXcF u i j), heatF a u,
    HessL2.of_continuous (fun i j => continuous_xconv hρ (hu.hess i j)) _,
    memLp_cylQ_of_continuous hf.continuous _, hC a ha ν r hν hr u ρ φ hcore, ?_, ?_⟩
  · refine setAverage_le_of_le hR ?_ fun z _ => ?_
    · exact (continuous_hessNorm fun i j => (hu.hess i j).continuous.sub
        (continuous_xconv hρ (hu.hess i j))).pow 2
    rw [hessNorm_sq]
    calc ∑ i, ∑ j, ‖dXXcF u i j z - xconv ρ (dXXcF u i j) z‖ ^ 2 ≤ ∑ _i : Fin d, ∑ _j : Fin d,
          η ^ 2 := by
          gcongr with i _ j _
          rw [norm_sub_rev]; exact hδ i j ρ hρ hρ0 hρ1 hρs z
      _ = (d : ℝ) ^ 2 * η ^ 2 := by simp; ring
      _ ≤ ε := by
          have h1 : η ^ 2 = ε / ((d : ℝ) + 1) ^ 2 := by
            simp only [η, div_pow, Real.sq_sqrt hε.le]
          rw [h1, ← mul_div_assoc, div_le_iff₀ (by positivity)]
          have hd : (0 : ℝ) ≤ d := Nat.cast_nonneg d
          nlinarith [mul_nonneg hε.le hd]
  · simp only [sub_self, avgN, norm_zero]
    norm_num
    exact hε.le

/-- `‖Σ_{ij} c_{ij} x_{ij}‖ ≤ d² B M` if `|c_{ij}| ≤ B` and `|x_{ij}| ≤ M`. -/
theorem norm_double_sum_le {c : Fin d → Fin d → ℂ} {x : Fin d → Fin d → ℂ} {B M : ℝ}
    (hc : ∀ i j, ‖c i j‖ ≤ B) (hx : ∀ i j, ‖x i j‖ ≤ M) :
    ‖∑ i, ∑ j, c i j * x i j‖ ≤ d ^ 2 * (B * M) := by
  calc ‖∑ i, ∑ j, c i j * x i j‖ ≤ ∑ i, ∑ j, ‖c i j * x i j‖ :=
        (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => norm_sum_le _ _)
    _ ≤ ∑ _i : Fin d, ∑ _j : Fin d, B * M := by
        gcongr with i _ j _
        rw [norm_mul]; exact mul_le_mul (hc i j) (hx i j) (norm_nonneg _)
          ((norm_nonneg _).trans (hc i j))
    _ = d ^ 2 * (B * M) := by simp; ring

/-- **Theorem 4.3.1 for `u ∈ C_0^∞`** (measurable coefficients). -/
theorem thm_4_3_1_test {κ : ℝ} (hκ : 0 < κ ∧ κ < 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ a : ℝ → Matrix (Fin d) (Fin d) ℝ, IsCh4Coeff κ a →
      ∀ ν r : ℝ, 4 ≤ ν → 0 < r → ∀ u : ℝ × (Fin d → ℝ) → ℂ, IsTestC u →
      oscQ r (dXXcF u) ≤ C * ν ^ (d + 2) * avgN (ν * r) (heatF a u) +
        C * (ν ^ 2)⁻¹ * avgH (ν * r) (dXXcF u) := by
  obtain ⟨C, hC0, hC⟩ := thm_4_3_1_test_smooth (d := d) hκ
  refine ⟨4 * C, by positivity, fun a ha ν r hν hr u hu => ?_⟩
  set R := ν * r
  have hR : 0 < R := by positivity
  set b := smoothCoeff a
  have hb := isCh4Coeff_smoothCoeff hκ.1 ha
  have hbs := isSmoothCoeff_smoothCoeff hκ.1 ha
  -- `heatF b_n u → heatF a u` in `L_2(Q_R)`
  set μQ := volume.restrict (cylQ d R)
  have hent : ∀ i j, ∃ M, ∀ z, ‖dXXcF u i j z‖ ≤ M := fun i j => (hu.hess i j).exists_bound
  choose Mf hMf using hent
  set M : ℝ := ∑ i, ∑ j, |Mf i j|
  have hM0 : 0 ≤ M := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hMij : ∀ i j z, ‖dXXcF u i j z‖ ≤ M := fun i j z =>
    ((hMf i j z).trans (le_abs_self _)).trans ((Finset.single_le_sum
      (f := fun j => |Mf i j|) (fun _ _ => abs_nonneg _) (Finset.mem_univ j)).trans
      (Finset.single_le_sum (f := fun i => ∑ j, |Mf i j|)
        (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ i)))
  set D : ℕ → ℝ × (Fin d → ℝ) → ℂ := fun n z => heatF a u z - heatF (b n) u z
  have hD : ∀ n z, D n z = ∑ i, ∑ j, ((a z.1 i j - b n z.1 i j : ℝ) : ℂ) * dXXcF u i j z := by
    intro n z
    simp only [D, heatF, modelOp, Complex.ofReal_sub, sub_mul, Finset.sum_sub_distrib]
    ring
  set B : ℝ := (d : ℝ) ^ 2 * (2 * κ⁻¹ * M)
  have hDb : ∀ n z, ‖D n z‖ ≤ B := by
    intro n z
    rw [hD]
    refine norm_double_sum_le (fun i j => ?_) (fun i j => hMij i j z)
    rw [Complex.norm_real, Real.norm_eq_abs]
    have h1 := ha.abs_entry_le hκ.1 z.1 i j
    have h2 := (hb n).abs_entry_le hκ.1 z.1 i j
    calc |a z.1 i j - b n z.1 i j| ≤ |a z.1 i j| + |b n z.1 i j| := abs_sub _ _
      _ ≤ 2 * κ⁻¹ := by linarith
  have hmeasA : AEStronglyMeasurable (heatF a u) volume := by
    have h := aestronglyMeasurable_modelOp ha (T := ⊥) (v := dXXcF u) fun i j => by
      rw [halfSpace_bot, Measure.restrict_univ]
      exact (hu.hess i j).continuous.aestronglyMeasurable
    rw [halfSpace_bot, Measure.restrict_univ] at h
    exact h.add (hu.ddir dirT).continuous.aestronglyMeasurable
  have hmeasB : ∀ n, AEStronglyMeasurable (heatF (b n) u) volume := fun n => by
    have : IsTestC (heatF (b n) u) := by rw [heatF_eq_heatA]; exact hu.heat (hbs n) 0
    exact this.continuous.aestronglyMeasurable
  have hlimae : ∀ᵐ z ∂μQ, ∀ i j, Tendsto (fun n => b n z.1 i j) atTop (𝓝 (a z.1 i j)) := by
    have h := ae_tendsto_smoothCoeff hκ.1 ha
    exact ae_restrict_of_ae ((Measure.quasiMeasurePreserving_fst (μ := (volume : Measure ℝ))
      (ν := (volume : Measure (Fin d → ℝ)))).ae h)
  have hI : Tendsto (fun n => ∫ z, ‖D n z‖ ^ 2 ∂μQ) atTop (𝓝 (∫ _z, (0 : ℝ) ∂μQ)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => B ^ 2)
      (fun n => ((hmeasA.sub (hmeasB n)).norm.pow 2).restrict) (integrable_const _)
      (fun n => Eventually.of_forall fun z => ?_) ?_
    · rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (norm_nonneg _) (hDb n z) 2
    · filter_upwards [hlimae] with z hz
      have h0 : Tendsto (fun n => D n z) atTop (𝓝 0) := by
        simp_rw [hD]
        have hij : ∀ i j, Tendsto (fun n => ((a z.1 i j - b n z.1 i j : ℝ) : ℂ) *
            dXXcF u i j z) atTop (𝓝 0) := by
          intro i j
          have h1 : Tendsto (fun n => a z.1 i j - b n z.1 i j) atTop (𝓝 0) := by
            simpa using (tendsto_const_nhds (x := a z.1 i j)).sub (hz i j)
          have h2 := ((Complex.continuous_ofReal.tendsto (0 : ℝ)).comp h1).mul_const
            (dXXcF u i j z)
          simpa using h2
        have := tendsto_finsetSum (Finset.univ : Finset (Fin d)) fun i _ =>
          tendsto_finsetSum (Finset.univ : Finset (Fin d)) fun j _ => hij i j
        simpa using this
      simpa using (h0.norm.pow 2)
  have havg : Tendsto (fun n => avgN R (D n)) atTop (𝓝 0) := by
    simp only [avgN, setAverage_eq, smul_eq_mul]
    simpa using hI.const_mul (volume.real (cylQ d R))⁻¹
  have hF := HessL2.of_continuous (fun i j => (hu.hess i j).continuous) R
  have hmem : MemLp (heatF a u) 2 μQ := by
    have hB0 : IsTestC (heatF (b 0) u) := by rw [heatF_eq_heatA]; exact hu.heat (hbs 0) 0
    have h1 := memLp_cylQ_of_continuous hB0.continuous R
    have h2 : MemLp (D 0) 2 μQ :=
      MemLp.of_bound ((hmeasA.sub (hmeasB 0)).restrict) B (Eventually.of_forall (hDb 0))
    have : heatF a u = heatF (b 0) u + D 0 := by funext z; simp [D]
    rw [this]; exact h1.add h2
  have key := oscQ_le_of_approx hr (by linarith : 1 ≤ ν) (A := C * ν ^ (d + 2))
    (B := C * (ν ^ 2)⁻¹) (by positivity) (by positivity) (F := dXXcF u) (f := heatF a u) hF
    hmem fun ε hε => ?_
  · calc oscQ r (dXXcF u) ≤ 4 * (C * ν ^ (d + 2)) * avgN R (heatF a u) +
          4 * (C * (ν ^ 2)⁻¹) * avgH R (dXXcF u) := key
      _ = _ := by ring
  · obtain ⟨n, hn⟩ := (havg.eventually (ge_mem_nhds hε)).exists
    have hBn : IsTestC (heatF (b n) u) := by rw [heatF_eq_heatA]; exact hu.heat (hbs n) 0
    refine ⟨dXXcF u, heatF (b n) u, hF, memLp_cylQ_of_continuous hBn.continuous R,
      hC (b n) (hb n) (hbs n) ν r hν hr u hu, ?_, hn⟩
    simp only [sub_self, avgH, hessNorm, norm_zero]
    norm_num
    exact hε.le

end ReactionDiffusionLib.Krylov

end
