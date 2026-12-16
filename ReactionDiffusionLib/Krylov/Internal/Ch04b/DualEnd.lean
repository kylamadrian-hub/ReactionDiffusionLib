/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.Krylov.Internal.Ch04b.Dual

/-!
# Theorem 4.3.8(i) for all `p ∈ (1, ∞)`

Krylov, GSM 96, proof of Theorem 4.3.8, case `1 < p < 2` (p. 110), completed: the density of
`(L − ∂_t − λ)C_0^∞` in `L_q` (`adj_dense`), the bound `|∫ u_xx g| ≤ N‖g‖_{L_q}‖f‖_{L_p}` and
"a well-known fact from integration theory" (here with `g = ū_{x^ix^j}|u_{x^ix^j}|^{p−2}`) give
`TestEst d κ p` for `1 < p < 2` (`testEst_of_lt_two`); with `testEst_two` and
`testEst_of_two_lt` this gives Theorem 4.3.8(i) for every `p ∈ (1, ∞)` (`krylov_thm_4_3_8_i`).
-/

@[expose] public section

namespace ReactionDiffusionLib.Krylov.Ch04b

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal ComplexConjugate

variable {d : ℕ} {κ : ℝ}

/-- **Density of `(L − ∂_t − λ)C_0^∞` in `L_q(ℝ^{d+1})`**, given `TestEst d κ q`. -/
theorem adj_dense (hκ : 0 < κ ∧ κ < 1) {q : ℝ≥0∞} (hq : 1 < q) (hqt : q ≠ ∞)
    (hT : TestEst d κ q) {a : ℝ → Matrix (Fin d) (Fin d) ℝ} (ha : IsCh4Coeff κ a) {lam : ℝ}
    (hlam : 0 < lam) {g : ℝ × (Fin d → ℝ) → ℂ} (hg : MemLp g q volume) {ε : ℝ} (hε : 0 < ε) :
    ∃ φ : ℝ × (Fin d → ℝ) → ℂ, IsTestC φ ∧
      eLpNorm (fun z => (modelOp a (dXXcF (φ ∘ reflE d)) z - dTcF (φ ∘ reflE d) z -
        (lam : ℂ) * (φ ∘ reflE d) z) - g z) q volume < ENNReal.ofReal ε := by
  have : Fact (1 ≤ q) := ⟨hq.le⟩
  have hã := isCh4Coeff_neg ha
  have hg' : MemLp (g ∘ reflE d) q volume := by
    change eLpNorm (g ∘ reflE d) q volume < ∞
    rw [eLpNorm_comp_reflE hg.aestronglyMeasurable]; exact hg
  have hF : MemLp (g ∘ reflE d) q (volume.restrict (halfSpace d ⊥)) :=
    hg'.mono_measure Measure.restrict_le_self
  obtain ⟨y, hy⟩ := surjective_opXP hκ hq hqt hT hlam hã (hF.toLp _)
  obtain ⟨φ, hφ, hlim⟩ := exists_tendsto_testElemP hκ hq hqt hT hlam y
  have hA := ((opXP hã hκ.1 lam).continuous.tendsto y).comp hlim
  rw [hy] at hA
  obtain ⟨n, hn⟩ := Metric.tendsto_atTop.1 hA ε hε
  have hn' := hn n le_rfl
  simp only [Function.comp_apply] at hn'
  rw [Lp.dist_def] at hn'
  have hfin : eLpNorm (⇑(opXP hã hκ.1 lam (testElemP (hφ n) ⊥)) - ⇑(hF.toLp (g ∘ reflE d))) q
      (volume.restrict (halfSpace d ⊥)) ≠ ⊤ := ((Lp.memLp _).sub (Lp.memLp _)).eLpNorm_ne_top
  have hlt := (ENNReal.lt_ofReal_iff_toReal_lt hfin).2 hn'
  rw [eLpNorm_congr_ae ((coeFn_opXP_testElemP hã hκ.1 lam (hφ n) ⊥).sub hF.coeFn_toLp),
    volume_restrict_halfSpace_bot] at hlt
  refine ⟨φ n, hφ n, lt_of_eq_of_lt ?_ hlt⟩
  have hH : AEStronglyMeasurable (fun z => modelOp (fun t => a (-t)) (dXXcF (φ n)) z +
      dTcF (φ n) z - (lam : ℂ) * φ n z) volume :=
    (((memLp_modelOp_of hκ.1 hã le_rfl fun i j => ((hφ n).hess i j).memLp 1 volume).add
      (((hφ n).ddir dirT).memLp 1 volume)).sub
      (((hφ n).memLp 1 volume).const_mul (lam : ℂ))).aestronglyMeasurable
  rw [← eLpNorm_comp_reflE (hH.sub (hg.aestronglyMeasurable.comp_measurePreserving
    measurePreserving_reflE))]
  congr 1
  funext z
  have e := congrFun (adj_reflE a lam (φ n)) z
  simp only [Function.comp_apply, Pi.sub_apply] at e ⊢
  rw [e, reflE_reflE]

/-- `‖∫ F G‖ ≤ ‖F‖_{L_p} ‖G‖_{L_q}` for conjugate exponents. -/
theorem eNorm_integral_mul_le {X : Type*} [MeasurableSpace X] {μ : Measure X} {F G : X → ℂ}
    (hF : AEStronglyMeasurable F μ) (hG : AEStronglyMeasurable G μ) {p q : ℝ≥0∞}
    [p.HolderTriple q 1] : ‖∫ x, F x * G x ∂μ‖ₑ ≤ eLpNorm F p μ * eLpNorm G q μ := by
  refine (eNorm_integral_le_lintegral_eNorm _).trans ?_
  have e := eLpNorm_one_eq_lintegral_eNorm (hF.mul hG)
  simp only [Pi.mul_apply] at e
  rw [← e]
  exact eLpNorm_smul_le_mul_eLpNorm hF hG

/-- **Theorem 4.3.7(i) for test functions, `1 < p < 2`**, by duality. -/
theorem testEst_of_lt_two (hκ : 0 < κ ∧ κ < 1) {p : ℝ≥0∞} (hp : 1 < p) (hp2 : p < 2) :
    TestEst d κ p := by
  have hpt : p ≠ ∞ := (hp2.trans_le le_top).ne
  set P := p.toReal
  have hP : 1 < P := by have := ENNReal.toReal_strict_mono hpt hp; simpa using this
  have hP2 : P < 2 := by
    have := ENNReal.toReal_strict_mono (by simp) hp2; simpa using this
  have hPQ := Real.HolderConjugate.conjExponent hP
  set Q := P.conjExponent
  set q := ENNReal.ofReal Q
  have hQ2 : 2 < Q := by
    simp only [Q, Real.conjExponent]
    rw [lt_div_iff₀ (by linarith)]; linarith
  have hq2 : 2 < q := by
    rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by simp]
    exact (ENNReal.ofReal_lt_ofReal_iff (by linarith)).2 hQ2
  have hq1 : 1 < q := ENNReal.one_lt_two.trans hq2
  have hqt : q ≠ ∞ := ENNReal.ofReal_ne_top
  have hpP : p = ENNReal.ofReal P := (ENNReal.ofReal_toReal hpt).symm
  have hHpq : ENNReal.HolderConjugate p q := hpP ▸ hPQ.ennrealOfReal
  have hHqp : ENNReal.HolderConjugate q p := hHpq.symm
  obtain ⟨N, hN⟩ := adj_est hκ.1 hq1 hqt (testEst_of_two_lt hκ hq2 hqt)
  refine ⟨(d * d * N : ℝ≥0), fun a ha u hu => ?_⟩
  -- the bound for each `λ > 0` and each entry
  have hent : ∀ lam : ℝ, 0 < lam → ∀ i j, eLpNorm (dXXcF u i j) p volume ≤
      N * eLpNorm (fun z => modelOp a (dXXcF u) z + dTcF u z - (lam : ℂ) * u z) p volume := by
    intro lam hlam i j
    set f := fun z => modelOp a (dXXcF u) z + dTcF u z - (lam : ℂ) * u z
    set h := dXXcF u i j
    have hh : MemLp h p volume := (hu.hess i j).memLp p volume
    have hfm : MemLp f p volume := hu.memLp_heatF hκ.1 ha hp.le |>.sub
      ((hu.memLp p volume).const_mul (lam : ℂ)) |> fun H => by
        refine H.ae_eq (Eventually.of_forall fun z => ?_)
        simp only [heatF, f, Pi.sub_apply]
    set F := eLpNorm f p volume
    have hFt : F ≠ ∞ := hfm.eLpNorm_ne_top
    have hht : eLpNorm h p volume ≠ ∞ := hh.eLpNorm_ne_top
    -- the bound against arbitrary `g ∈ L_q`
    have hclaim : ∀ g : ℝ × (Fin d → ℝ) → ℂ, MemLp g q volume →
        ‖∫ z, h z * g z‖ₑ ≤ N * eLpNorm g q volume * F := by
      intro g hg
      refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
      set K := (N : ℝ≥0∞) * F + eLpNorm h p volume
      have hK : K ≠ ∞ := by simp only [K]; finiteness
      have ht : Tendsto (fun n : ℕ => K * ENNReal.ofReal (1 / ((n : ℝ) + 1))) atTop (𝓝 0) := by
        have := ENNReal.Tendsto.const_mul
          (ENNReal.tendsto_ofReal tendsto_one_div_add_atTop_nhds_zero_nat) (Or.inr hK)
        simpa using this
      obtain ⟨n, hn⟩ := (ht.eventually (Iio_mem_nhds (ENNReal.coe_pos.2 hε))).exists
      obtain ⟨φ, hφ, hφg⟩ := adj_dense hκ hq1 hqt (testEst_of_two_lt hκ hq2 hqt) ha hlam hg
        (Nat.one_div_pos_of_nat (n := n))
      set ψ := φ ∘ reflE d
      have hψ : IsTestC ψ := hφ.comp_reflE
      set A := fun z => modelOp a (dXXcF ψ) z - dTcF ψ z - (lam : ℂ) * ψ z
      have hAm : MemLp A q volume :=
        ((memLp_modelOp_of hκ.1 ha hq1.le fun i j => (hψ.hess i j).memLp q volume).sub
          ((hψ.ddir dirT).memLp q volume)).sub ((hψ.memLp q volume).const_mul (lam : ℂ))
      set e := eLpNorm (fun z => A z - g z) q volume
      have he : e ≤ ENNReal.ofReal (1 / ((n : ℝ) + 1)) := hφg.le
      have i1 : Integrable (fun z => h z * A z) volume := hh.integrable_mul hAm
      have i2 : Integrable (fun z => h z * (A z - g z)) volume := hh.integrable_mul (hAm.sub hg)
      have hsplit : ∫ z, h z * g z = (∫ z, h z * A z) - ∫ z, h z * (A z - g z) := by
        calc ∫ z, h z * g z = ∫ z, (h z * A z - h z * (A z - g z)) := by
              congr 1; funext z; ring
          _ = _ := integral_sub i1 i2
      have b1 : ‖∫ z, h z * A z‖ₑ ≤ N * (eLpNorm g q volume + e) * F := by
        have hid := adjoint_identity hκ.1 ha lam hu hψ i j
        rw [hid]
        refine (eNorm_integral_mul_le (p := q) (q := p)
          (hψ.hess i j).1.continuous.aestronglyMeasurable hfm.aestronglyMeasurable).trans ?_
        refine mul_le_mul' ((hN a ha lam hlam φ hφ i j).trans ?_) le_rfl
        gcongr
        calc eLpNorm A q volume = eLpNorm (fun z => g z + (A z - g z)) q volume := by
              congr 1; funext z; ring
          _ ≤ _ := eLpNorm_add_le hq1.le
      have b2 : ‖∫ z, h z * (A z - g z)‖ₑ ≤ eLpNorm h p volume * e :=
        eNorm_integral_mul_le hh.aestronglyMeasurable (hAm.sub hg).aestronglyMeasurable
      rw [hsplit]
      refine (eNorm_sub_le).trans ((add_le_add b1 b2).trans ?_)
      calc (N : ℝ≥0∞) * (eLpNorm g q volume + e) * F + eLpNorm h p volume * e =
          N * eLpNorm g q volume * F + K * e := by simp only [K]; ring
        _ ≤ N * eLpNorm g q volume * F + K * ENNReal.ofReal (1 / ((n : ℝ) + 1)) := by gcongr
        _ ≤ _ := add_le_add le_rfl hn.le
    -- the specific `g`
    set g : ℝ × (Fin d → ℝ) → ℂ := fun z => conj (h z) * ((‖h z‖ ^ (P - 2) : ℝ) : ℂ)
    have hc : Continuous h := (hu.hess i j).1.continuous
    have hgm : AEStronglyMeasurable g volume :=
      (Complex.continuous_conj.comp hc).aestronglyMeasurable.mul
        (Complex.measurable_ofReal.comp
          (hc.norm.measurable.pow_const (P - 2))).aestronglyMeasurable
    have hng : ∀ z, ‖g z‖ = ‖h z‖ ^ (P - 1) := fun z => by
      simp only [g, norm_mul, Complex.norm_conj, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
      rcases eq_or_ne (h z) 0 with h0 | h0
      · rw [h0, norm_zero, zero_mul, Real.zero_rpow (by linarith)]
      · rw [← Real.rpow_one_add' (norm_nonneg _) (by linarith)]
        congr 1; ring
    have hhg : ∀ z, h z * g z = ((‖h z‖ ^ P : ℝ) : ℂ) := fun z => by
      simp only [g, ← mul_assoc, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      rcases eq_or_ne (h z) 0 with h0 | h0
      · rw [h0]; simp [Real.zero_rpow (by linarith : P ≠ 0)]
      · rw [← Complex.ofReal_mul]
        congr 1
        rw [← Real.rpow_natCast, ← Real.rpow_add (norm_pos_iff.2 h0)]
        congr 1; push_cast; ring
    set J := ∫⁻ z, ‖h z‖ₑ ^ P
    have hJ : ‖∫ z, h z * g z‖ₑ = J := by
      have hi : Integrable (fun z => ‖h z‖ ^ P) volume :=
        hh.integrable_norm_rpow (zero_lt_one.trans hp).ne' hpt
      simp_rw [hhg]
      rw [integral_complex_ofReal, ← ofReal_norm, Complex.norm_real,
        Real.norm_of_nonneg (integral_nonneg fun _ => by positivity),
        ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall fun _ => by positivity)]
      exact lintegral_congr fun z => by
        rw [← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by linarith), ofReal_norm]
    have hgn : eLpNorm g q volume = J ^ (1 / Q) := by
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by positivity) hqt hgm,
        ENNReal.toReal_ofReal (by linarith)]
      congr 1
      refine lintegral_congr fun z => ?_
      calc ‖g z‖ₑ ^ Q = ENNReal.ofReal (‖h z‖ ^ (P - 1)) ^ Q := by rw [← ofReal_norm, hng]
        _ = ENNReal.ofReal ((‖h z‖ ^ (P - 1)) ^ Q) :=
            ENNReal.ofReal_rpow_of_nonneg (by positivity) (by linarith)
        _ = ENNReal.ofReal (‖h z‖ ^ P) := by
            rw [← Real.rpow_mul (norm_nonneg _)]
            congr 2
            simp only [Q, Real.conjExponent]; field_simp [(by linarith : P - 1 ≠ 0)]
        _ = ‖h z‖ₑ ^ P := by
            rw [← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by linarith), ofReal_norm]
    have hhn : eLpNorm h p volume = J ^ (1 / P) := by
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (zero_lt_one.trans hp).ne' hpt
        hh.aestronglyMeasurable]
    have hJt : J ≠ ∞ := by
      have : J ^ (1 / P) ≠ ∞ := hhn ▸ hht
      intro hJ
      rw [hJ, ENNReal.top_rpow_of_pos (by positivity)] at this
      exact this rfl
    have hgL : MemLp g q volume := by
      change eLpNorm g q volume < ∞
      rw [hgn]; exact ENNReal.rpow_lt_top_of_nonneg (by positivity) hJt
    have key := hclaim g hgL
    rw [hJ, hgn] at key
    rw [hhn]
    rcases eq_or_ne J 0 with hJ0 | hJ0
    · rw [hJ0, ENNReal.zero_rpow_of_pos (by positivity)]; exact zero_le
    have hsum : 1 / P + 1 / Q = 1 := by rw [one_div, one_div]; exact hPQ.inv_add_inv_eq_one
    have hsplit : J = J ^ (1 / P) * J ^ (1 / Q) := by
      rw [← ENNReal.rpow_add _ _ hJ0 hJt, hsum, ENNReal.rpow_one]
    have hc0 : J ^ (1 / Q) ≠ 0 := (ENNReal.rpow_pos (pos_iff_ne_zero.2 hJ0) hJt).ne'
    have hct : J ^ (1 / Q) ≠ ∞ := ENNReal.rpow_ne_top_of_nonneg (by positivity) hJt
    refine (ENNReal.mul_le_mul_iff_left hc0 hct).1 ?_
    calc J ^ (1 / P) * J ^ (1 / Q) = J := hsplit.symm
      _ ≤ N * J ^ (1 / Q) * F := key
      _ = N * F * J ^ (1 / Q) := by ring
  -- summing the entries and letting `λ ↓ 0`
  have hlim : ∀ lam : ℝ, 0 < lam → eLpNorm (hessNorm (dXXcF u)) p volume ≤
      (d * d * N : ℝ≥0) * (eLpNorm (heatF a u) p volume +
        ENNReal.ofReal lam * eLpNorm u p volume) := by
    intro lam hlam
    refine (eLpNorm_hessNorm_le hp.le fun i j =>
      ((hu.hess i j).memLp p volume).aestronglyMeasurable).trans ?_
    have hf : eLpNorm (fun z => modelOp a (dXXcF u) z + dTcF u z - (lam : ℂ) * u z) p volume ≤
        eLpNorm (heatF a u) p volume + ENNReal.ofReal lam * eLpNorm u p volume := by
      have e : (fun z => modelOp a (dXXcF u) z + dTcF u z - (lam : ℂ) * u z) =
          heatF a u - (lam : ℂ) • u := by
        funext z; simp [heatF]
      rw [e]
      refine (eLpNorm_sub_le hp.le).trans (add_le_add le_rfl (le_of_eq ?_))
      rw [eLpNorm_const_smul, ← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg hlam.le]
    calc ∑ i, ∑ j, eLpNorm (dXXcF u i j) p volume ≤ ∑ _i : Fin d, ∑ _j : Fin d,
          (N : ℝ≥0∞) * (eLpNorm (heatF a u) p volume +
            ENNReal.ofReal lam * eLpNorm u p volume) :=
          Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
            (hent lam hlam i j).trans (by gcongr)
      _ = _ := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          push_cast; ring
  have hU : eLpNorm u p volume ≠ ∞ := (hu.memLp p volume).eLpNorm_ne_top
  have ht : Tendsto (fun n : ℕ => (d * d * N : ℝ≥0) * (eLpNorm (heatF a u) p volume +
      ENNReal.ofReal (1 / ((n : ℝ) + 1)) * eLpNorm u p volume)) atTop
      (𝓝 ((d * d * N : ℝ≥0) * eLpNorm (heatF a u) p volume)) := by
    have h0 := ENNReal.Tendsto.mul_const
      (ENNReal.tendsto_ofReal tendsto_one_div_add_atTop_nhds_zero_nat) (Or.inr hU)
    have h1 := ENNReal.Tendsto.const_mul
      ((tendsto_const_nhds (x := eLpNorm (heatF a u) p volume)).add h0)
      (Or.inr ENNReal.coe_ne_top) (a := ((d * d * N : ℝ≥0) : ℝ≥0∞))
    simpa using h1
  exact ge_of_tendsto' ht fun n => hlim _ (Nat.one_div_pos_of_nat (n := n))

/-- **Theorem 4.3.7(i) for test functions, all `p ∈ (1, ∞)`.** -/
theorem testEst_all (hκ : 0 < κ ∧ κ < 1) {p : ℝ≥0∞} (hp : 1 < p) (hpt : p ≠ ∞) :
    TestEst d κ p := by
  rcases lt_trichotomy p 2 with h | h | h
  · exact testEst_of_lt_two hκ hp h
  · subst h; exact testEst_two hκ.1
  · exact testEst_of_two_lt hκ h hpt

end ReactionDiffusionLib.Krylov.Ch04b

end
