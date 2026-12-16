/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.Krylov.Internal.Ch03.ComplexMaximal
public import ReactionDiffusionLib.Krylov.Internal.Ch03.FeffermanStein

/-!
# Krylov, Lemma 3.2.9 and Theorem 3.2.10 for complex-valued functions

N. V. Krylov, *Lectures on Elliptic and Parabolic Equations in Sobolev Spaces*, GSM 96, Ch. 3,
pp. 80–82; `𝓛_p` consists of complex-valued functions (p. xv).

* `IsFiltrationOfPartitionsR.measure_le_le_setLIntegral_sharpV`: the good-`λ` inequality
  `|{|f| ≥ c}| ≤ (2/c) ∫ I_{𝓜f > αc} f^#`, `α = (2N₀)⁻¹`, for `E`-valued `f` with `|f| ≤ 𝓜f` a.e.
  The proof of the real case (`measure_le_le_setLIntegral_sharp`) uses only the triangle
  inequality and `|f|_n| ≤ |f||_n`, so it is run verbatim for `E`-valued `f`.
* `IsFiltrationOfPartitionsR.lemma_3_2_9_complex`, `IsFiltrationOfPartitionsR.thm_3_2_10_complex`:
  Lemma 3.2.9 and Theorem 3.2.10 for `f : Ω → ℂ`, with the printed constants `4/c`, `2/c`, and
  `N = (2q)^p N₀^{p−1}`; `|f| ≤ 𝓜f` a.e. is `ex_3_2_7_complex`.
-/

@[expose] public section

namespace ReactionDiffusionLib.Krylov

open MeasureTheory Filter Set
open scoped ENNReal NNReal Topology

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {L : Set (Ω → ℝ)}
  {C : ℤ → Set (Set Ω)} {N₀ : ℝ≥0}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [SecondCountableTopology E]

namespace IsFiltrationOfPartitionsR

variable (h : IsFiltrationOfPartitionsR μ L C N₀)
include h

/-- The good-`λ` inequality of Krylov's Lemma 3.2.9 with the constant `2/c` for `E`-valued `f`:
`|{|f| ≥ c}| ≤ (2/c) ∫ I_{𝓜f > αc} f^# dμ`, `α = (2N₀)⁻¹`, given `|f| ≤ 𝓜f` a.e. -/
theorem measure_le_le_setLIntegral_sharpV {f : Ω → E} (hfm : AEStronglyMeasurable f μ)
    (hMf : ∀ᵐ x ∂μ, ‖f x‖ₑ ≤ dyadicMaximalV μ C f x)
    (hsmall : ∀ x, Tendsto (fun n => cellLAvg μ C (fun y => ‖f y‖ₑ) n x) atBot (𝓝 0))
    {c : ℝ} (hc : 0 < c) :
    μ {x | ENNReal.ofReal c ≤ ‖f x‖ₑ} ≤ ENNReal.ofReal (2 / c) *
      ∫⁻ x in {x | ENNReal.ofReal ((2 * N₀ : ℝ)⁻¹ * c) < dyadicMaximalV μ C f x},
        dyadicSharpV μ C f x ∂μ := by
  rcases isEmpty_or_nonempty Ω with hΩ | ⟨⟨x₀⟩⟩
  · simp [Set.eq_empty_of_isEmpty]
  have hN : (1 : ℝ) ≤ N₀ := by exact_mod_cast h.one_le x₀
  set G : Ω → ℝ≥0∞ := fun y => ‖f y‖ₑ
  set lam := ENNReal.ofReal ((2 * N₀ : ℝ)⁻¹ * c)
  have hlam0 : lam ≠ 0 := (ENNReal.ofReal_pos.2 (by positivity)).ne'
  have hlamc : lam < ENNReal.ofReal c := by
    refine (ENNReal.ofReal_lt_ofReal_iff hc).2 ?_
    have : (2 * N₀ : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
    nlinarith
  have hNlam : (N₀ : ℝ≥0∞) * lam = ENNReal.ofReal (c / 2) := by
    rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    field_simp
  set τ := firstExceed μ C G lam
  have hτ := h.isStoppingTime_firstExceed G lam
  set S := {x | τ x ≠ ⊤}
  have hS : MeasurableSet S := measurableSet_ne_top_of_isStoppingTime h hτ
  have hSeq : {x | lam < dyadicMaximalV μ C f x} = S :=
    setOf_lt_lMaximal_eq hsmall hlam0
  set H : Ω → ℝ≥0∞ := fun y =>
    if hy : τ y = ⊤ then 0 else ‖f y - condAvgV μ C f ((τ y).untop hy) y‖ₑ
  have hHn : ∀ {n : ℤ} {y : Ω}, τ y = n → H y = ‖f y - condAvgV μ C f n y‖ₑ := by
    intro n y hy
    simp [H, hy]
  -- Step 1: `{|f| ≥ c} ⊂ S ∩ {H ≥ c/2}` a.e.
  have hstep1 : {x | ENNReal.ofReal c ≤ ‖f x‖ₑ} ≤ᵐ[μ] (S ∩ {x | ENNReal.ofReal (c / 2) ≤ H x} :
      Set Ω) := by
    filter_upwards [hMf] with x hMx hx
    have hxc : ENNReal.ofReal c ≤ ‖f x‖ₑ := hx
    have hxS : x ∈ S := by
      rw [← hSeq]
      exact hlamc.trans_le (hxc.trans hMx)
    refine ⟨hxS, ?_⟩
    obtain ⟨n, hn⟩ := WithTop.ne_top_iff_exists.1 hxS
    have hav : ‖condAvgV μ C f n x‖ₑ ≤ ENNReal.ofReal (c / 2) := by
      refine (eNorm_condAvgV_le f n x).trans ?_
      rw [← hNlam, ← cellLAvgAt_eq_of_firstExceed_eq hn.symm]
      exact h.cellLAvgAt_firstExceed_le hxS
    change ENNReal.ofReal (c / 2) ≤ H x
    rw [hHn hn.symm]
    have htri : ‖f x‖ₑ ≤ ‖f x - condAvgV μ C f n x‖ₑ + ‖condAvgV μ C f n x‖ₑ := by
      simpa using eNorm_add_le (f x - condAvgV μ C f n x) (condAvgV μ C f n x)
    have hc2 : ENNReal.ofReal c = ENNReal.ofReal (c / 2) + ENNReal.ofReal (c / 2) := by
      rw [← ENNReal.ofReal_add (by positivity) (by positivity), add_halves]
    have key : ENNReal.ofReal (c / 2) + ENNReal.ofReal (c / 2) ≤
        ‖f x - condAvgV μ C f n x‖ₑ + ENNReal.ofReal (c / 2) := by
      rw [← hc2]
      exact hxc.trans (htri.trans (add_le_add le_rfl hav))
    exact ENNReal.le_of_add_le_add_right ENNReal.ofReal_ne_top key
  -- Step 2: Chebyshev on `S`.
  have hHmeas : AEMeasurable H (μ.restrict S) := by
    have hU : S = ⋃ n : ℤ, {x | τ x = n} := by
      ext x
      simp only [S, mem_ofPred_eq, mem_iUnion]
      exact ⟨fun hx => ⟨(τ x).untop hx, (WithTop.coe_untop _ hx).symm⟩,
        fun ⟨n, hn⟩ => hn ▸ WithTop.coe_ne_top⟩
    rw [hU, aemeasurable_iUnion_iff]
    intro n
    obtain ⟨T, hTC, hTeq⟩ := hτ n
    have hmT : MeasurableSet {x | τ x = n} := by
      rw [hTeq]
      exact MeasurableSet.sUnion ((h.countable n).mono hTC)
        fun A hA => h.measurableSet n A (hTC hA)
    refine ((hfm.sub (h.measurable_condAvgV f n).aestronglyMeasurable).eNorm.restrict).congr ?_
    exact (ae_restrict_iff' hmT).2 (Eventually.of_forall fun y hy => (hHn hy).symm)
  have hcheb : ENNReal.ofReal (c / 2) * μ (S ∩ {x | ENNReal.ofReal (c / 2) ≤ H x}) ≤
      ∫⁻ x in S, H x ∂μ := by
    refine le_trans ?_ (mul_meas_ge_le_lintegral₀ hHmeas (ENNReal.ofReal (c / 2)))
    refine mul_le_mul' le_rfl ?_
    rw [inter_comm]
    exact Measure.le_restrict_apply _ _
  -- Step 3: `∫_S H = ∫_S H|_τ ≤ ∫_S f^#`.
  have hstep3 : ∫⁻ x in S, H x ∂μ ≤ ∫⁻ x in S, dyadicSharpV μ C f x ∂μ := by
    rw [← h.setLIntegral_cellLAvgAt hτ H]
    refine setLIntegral_mono' hS fun x hx => ?_
    obtain ⟨n, hn⟩ := WithTop.ne_top_iff_exists.1 hx
    have hat : cellLAvgAt μ C H (n : WithTop ℤ) x = cellLAvg μ C H n x := by simp [cellLAvgAt]
    rw [← hn, hat]
    refine le_trans (le_of_eq ?_) (le_iSup _ n)
    simp only [cellLAvg]
    rw [setLAverage_eq, setLAverage_eq]
    congr 1
    refine setLIntegral_congr_fun (h.measurableSet_partCell n x) fun y hy => ?_
    exact hHn (h.firstExceed_eq_of_mem_partCell hn.symm hy)
  -- Combine.
  have hc2pos : ENNReal.ofReal (c / 2) ≠ 0 := (ENNReal.ofReal_pos.2 (by positivity)).ne'
  have hinv : (ENNReal.ofReal (c / 2))⁻¹ = ENNReal.ofReal (2 / c) := by
    rw [← ENNReal.ofReal_inv_of_pos (by positivity), inv_div]
  rw [hSeq, ← hinv]
  calc μ {x | ENNReal.ofReal c ≤ ‖f x‖ₑ}
      ≤ μ (S ∩ {x | ENNReal.ofReal (c / 2) ≤ H x}) := measure_mono_ae hstep1
    _ = (ENNReal.ofReal (c / 2))⁻¹ *
          (ENNReal.ofReal (c / 2) * μ (S ∩ {x | ENNReal.ofReal (c / 2) ≤ H x})) := by
        rw [← mul_assoc, ENNReal.inv_mul_cancel hc2pos ENNReal.ofReal_ne_top, one_mul]
    _ ≤ _ := by gcongr; exact hcheb.trans hstep3

open scoped ComplexOrder in
/-- **Krylov, Lemma 3.2.9 (p. 80)** for `f : Ω → ℂ`. "For `α = (2N₀)⁻¹`, any constant `c > 0`,
and `f ∈ 𝓛₁(Ω)`, we have `|{x : |f(x)| ≥ c}| ≤ (4/c) ∫_Ω I_{𝓜f(x) > αc} f^#(x) μ(dx)` and if
`f ≥ 0`, then one can replace `4/c` with `2/c`." (`f ≥ 0` in the order of `ℂ`, `ComplexOrder`;
the bound with `2/c` holds for every `f`.) -/
theorem lemma_3_2_9_complex {f : Ω → ℂ} (hf : Integrable f μ) {c : ℝ} (hc : 0 < c) :
    μ {x | ENNReal.ofReal c ≤ ‖f x‖ₑ} ≤ ENNReal.ofReal (4 / c) *
        ∫⁻ x in {x | ENNReal.ofReal ((2 * N₀ : ℝ)⁻¹ * c) < dyadicMaximalV μ C f x},
          dyadicSharpV μ C f x ∂μ ∧
      (0 ≤ f → μ {x | ENNReal.ofReal c ≤ ‖f x‖ₑ} ≤ ENNReal.ofReal (2 / c) *
        ∫⁻ x in {x | ENNReal.ofReal ((2 * N₀ : ℝ)⁻¹ * c) < dyadicMaximalV μ C f x},
          dyadicSharpV μ C f x ∂μ) := by
  have base := h.measure_le_le_setLIntegral_sharpV hf.aestronglyMeasurable
    (h.ex_3_2_7_complex fun A _ _ => hf.integrableOn).2
    (by simpa only [eNorm_norm] using h.tendsto_cellLAvg_of_lintegral_ne_top hf.norm.2.ne) hc
  refine ⟨base.trans ?_, fun _ => base⟩
  gcongr
  linarith

/-- Theorem 3.2.10 with the printed constant `N = (2q)^p N₀^{p−1}` for `E`-valued `f ∈ 𝓛_p(Ω)`
with `|f| ≤ 𝓜f` a.e. (Exercise 3.2.7). -/
theorem thm_3_2_10_normed [SigmaFinite μ] {p : ℝ≥0∞} (hp : 1 < p) (hp' : p ≠ ∞) {f : Ω → E}
    (hf : MemLp f p μ) (hfM : ∀ᵐ x ∂μ, ‖f x‖ₑ ≤ dyadicMaximalV μ C f x) :
    eLpNorm f p μ ≤ ENNReal.ofReal ((2 * (p.toReal / (p.toReal - 1))) ^ p.toReal *
      (N₀ : ℝ) ^ (p.toReal - 1)) * eLpNorm (dyadicSharpV μ C f) p μ := by
  rcases isEmpty_or_nonempty Ω with hΩ | ⟨⟨x₀⟩⟩
  · rw [Subsingleton.elim μ 0]
    simp
  have hN : (1 : ℝ) ≤ N₀ := by exact_mod_cast h.one_le x₀
  have hp0 : p ≠ 0 := (zero_lt_one.trans hp).ne'
  set P := p.toReal with hPdef
  have hP : 1 < P := one_lt_toReal hp hp'
  have hP0 : 0 < P := by linarith
  have hP1 : 0 < P - 1 := by linarith
  set q := P / (P - 1) with hqdef
  have hpq : P.HolderConjugate q := Real.HolderConjugate.conjExponent hP
  set α : ℝ := (2 * N₀ : ℝ)⁻¹ with hαdef
  have hα : 0 < α := by positivity
  set Mf := dyadicMaximalV μ C f
  set Sh := dyadicSharpV μ C f
  have hMf : Measurable Mf := h.measurable_dyadicMaximalV f
  have hSh : Measurable Sh := h.measurable_dyadicSharpV f
  have hsmall : ∀ x, Tendsto (fun n => cellLAvg μ C (fun y => ‖f y‖ₑ) n x) atBot (𝓝 0) := by
    simpa only [eNorm_norm] using h.tendsto_cellLAvg_of_memLp hp.le hp' hf.norm
  have hgood : ∀ {c : ℝ}, 0 < c → μ {x | ENNReal.ofReal c ≤ ‖f x‖ₑ} ≤ ENNReal.ofReal (2 / c) *
      ∫⁻ x in {x | ENNReal.ofReal (α * c) < Mf x}, Sh x ∂μ := fun hc =>
    h.measure_le_le_setLIntegral_sharpV hf.aestronglyMeasurable hfM hsmall hc
  set I := ∫⁻ x, ‖f x‖ₑ ^ P ∂μ
  have hfI : eLpNorm f p μ = I ^ (1 / P) :=
    eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp' hf.aestronglyMeasurable
  have hShI : eLpNorm Sh p μ = (∫⁻ x, Sh x ^ P ∂μ) ^ (1 / P) :=
    eLpNorm_eq_lintegral_rpow_of_measurable hSh.aemeasurable hp0 hp'
  -- Step A: the good-`λ` inequality integrated in `c`.
  have hA : I ≤ ENNReal.ofReal (P * 2 * (α ^ (-(P - 2 + 1)) / (P - 2 + 1))) *
      ∫⁻ x, Sh x * Mf x ^ (P - 1) ∂μ := by
    have hR : MeasurableSet {z : ℝ × Ω | ENNReal.ofReal (α * z.1) < Mf z.2} :=
      measurableSet_lt (measurable_fst.const_mul α).ennreal_ofReal (hMf.comp measurable_snd)
    change ∫⁻ x, ‖f x‖ₑ ^ P ∂μ ≤ _
    rw [TauCeti.lintegral_rpow_eq_lintegral_meas_ofReal_lt_mul μ
      hf.aestronglyMeasurable.eNorm hP0]
    calc ENNReal.ofReal P * ∫⁻ t in Ioi (0 : ℝ),
          μ {x | ENNReal.ofReal t < ‖f x‖ₑ} * ENNReal.ofReal (t ^ (P - 1))
        ≤ ENNReal.ofReal P * ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal 2 *
            (ENNReal.ofReal (t ^ (P - 2)) *
              ∫⁻ x in {x | ENNReal.ofReal (α * t) < Mf x}, Sh x ∂μ) := by
          gcongr 1
          refine setLIntegral_mono' measurableSet_Ioi fun t (ht : 0 < t) => ?_
          calc μ {x | ENNReal.ofReal t < ‖f x‖ₑ} * ENNReal.ofReal (t ^ (P - 1))
              ≤ μ {x | ENNReal.ofReal t ≤ ‖f x‖ₑ} * ENNReal.ofReal (t ^ (P - 1)) := by
                gcongr
                exact fun h' => le_of_lt h'
            _ ≤ (ENNReal.ofReal (2 / t) *
                  ∫⁻ x in {x | ENNReal.ofReal (α * t) < Mf x}, Sh x ∂μ) *
                    ENNReal.ofReal (t ^ (P - 1)) := by gcongr; exact hgood ht
            _ = _ := by
                have ht2 : 2 / t * t ^ (P - 1) = 2 * t ^ (P - 2) := by
                  rw [show P - 1 = 1 + (P - 2) by ring, Real.rpow_add ht, Real.rpow_one]
                  field_simp
                rw [mul_comm, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity), mul_comm _ (2 / t),
                  ht2, ENNReal.ofReal_mul (by norm_num), mul_assoc]
      _ = ENNReal.ofReal P * (ENNReal.ofReal 2 * ∫⁻ x,
            (∫⁻ t in Ioi (0 : ℝ), {t : ℝ | ENNReal.ofReal (α * t) < Mf x}.indicator
              (fun t => ENNReal.ofReal (t ^ (P - 2))) t) * Sh x ∂μ) := by
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
            TauCeti.lintegral_mul_setLIntegral_eq
              (R := fun t x => ENNReal.ofReal (α * t) < Mf x) hR hSh.aemeasurable (by fun_prop)]
      _ = ENNReal.ofReal P * (ENNReal.ofReal 2 * ∫⁻ x,
            ENNReal.ofReal (α ^ (-(P - 2 + 1)) / (P - 2 + 1)) * (Sh x * Mf x ^ (P - 1)) ∂μ) := by
          congr 2
          refine lintegral_congr fun x => ?_
          rw [TauCeti.lintegral_indicator_ofReal_rpow_Ioi (by linarith) hα (Mf x),
            show P - 2 + 1 = P - 1 by ring]
          ring
      _ = _ := by
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← mul_assoc, ← mul_assoc,
            ← ENNReal.ofReal_mul hP0.le, ← ENNReal.ofReal_mul (by positivity)]
  -- Step B: Hölder.
  have hB : ∫⁻ x, Sh x * Mf x ^ (P - 1) ∂μ ≤
      (∫⁻ x, Sh x ^ P ∂μ) ^ (1 / P) * ((∫⁻ x, Mf x ^ P ∂μ) ^ (1 / P)) ^ (P - 1) := by
    have := ENNReal.lintegral_mul_le_Lp_mul_Lq μ hpq hSh.aemeasurable
      (hMf.pow_const (P - 1)).aemeasurable
    simp only [Pi.mul_apply, ← ENNReal.rpow_mul, hpq.sub_one_mul_conj] at this
    refine this.trans (le_of_eq ?_)
    congr 1
    rw [← ENNReal.rpow_mul]
    congr 1
    rw [hqdef]
    field_simp
  -- Step C: Theorem 3.2.4.
  have hC : (∫⁻ x, Mf x ^ P ∂μ) ^ (1 / P) ≤ ENNReal.ofReal q * I ^ (1 / P) := by
    have := h.thm_3_2_4_normed hp hp' hf
    rwa [eLpNorm_eq_lintegral_rpow_of_measurable hMf.aemeasurable hp0 hp', hfI] at this
  -- Absorb.
  have hItop : I ≠ ∞ := by
    intro hI
    have := hf.eLpNorm_lt_top
    rw [hfI, hI, ENNReal.top_rpow_of_pos (by positivity)] at this
    exact lt_irrefl _ this
  rw [hfI, hShI]
  rcases eq_or_ne I 0 with hI0 | hI0
  · rw [hI0, ENNReal.zero_rpow_of_pos (by positivity)]
    exact zero_le
  set K := ENNReal.ofReal (P * 2 * (α ^ (-(P - 2 + 1)) / (P - 2 + 1)))
  set S := (∫⁻ x, Sh x ^ P ∂μ) ^ (1 / P)
  have hmain : I ^ (1 / P) * (I ^ (1 / P)) ^ (P - 1) ≤
      (K * ENNReal.ofReal q ^ (P - 1) * S) * (I ^ (1 / P)) ^ (P - 1) := by
    have hsplit : I ^ (1 / P) * (I ^ (1 / P)) ^ (P - 1) = I := by
      rw [← ENNReal.rpow_mul, ← ENNReal.rpow_add _ _ hI0 hItop]
      convert ENNReal.rpow_one I using 2
      field_simp
      ring
    rw [hsplit]
    calc I ≤ K * (S * ((∫⁻ x, Mf x ^ P ∂μ) ^ (1 / P)) ^ (P - 1)) := hA.trans (by gcongr)
      _ ≤ K * (S * (ENNReal.ofReal q * I ^ (1 / P)) ^ (P - 1)) := by gcongr
      _ = _ := by rw [ENNReal.mul_rpow_of_nonneg _ _ hP1.le]; ring
  have hpos : (I ^ (1 / P)) ^ (P - 1) ≠ 0 := by
    simp [ENNReal.rpow_eq_zero_iff, hI0, hItop, hP0, hP1]
  have hfin : (I ^ (1 / P)) ^ (P - 1) ≠ ∞ :=
    ENNReal.rpow_ne_top_of_nonneg hP1.le (ENNReal.rpow_ne_top_of_nonneg (by positivity) hItop)
  refine ((ENNReal.mul_le_mul_iff_left hpos hfin).1 hmain).trans (le_of_eq ?_)
  have hP21 : 0 < P - 2 + 1 := by linarith
  rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) hP1.le, ← ENNReal.ofReal_mul (by positivity),
    hαdef, hqdef, fs_const_eq hP (by linarith)]

/-- **Krylov, Theorem 3.2.10 (Fefferman–Stein) (p. 81)** for `f : Ω → ℂ`. "Let `p ∈ (1,∞)`.
Then for any `f ∈ 𝓛_p(Ω)` we have `‖f‖_{𝓛_p(Ω)} ≤ N‖f^#‖_{𝓛_p(Ω)}`, where
`N = (2q)^p N₀^{p−1}`, `q = p/(p − 1)`." The printed constant is kept.

Standing assumption of Chapter 3 used: `μ` σ-finite. -/
theorem thm_3_2_10_complex [SigmaFinite μ] {p : ℝ≥0∞} (hp : 1 < p) (hp' : p ≠ ∞) {f : Ω → ℂ}
    (hf : MemLp f p μ) :
    eLpNorm f p μ ≤ ENNReal.ofReal ((2 * (p.toReal / (p.toReal - 1))) ^ p.toReal *
      (N₀ : ℝ) ^ (p.toReal - 1)) * eLpNorm (dyadicSharpV μ C f) p μ :=
  h.thm_3_2_10_normed hp hp' hf (h.ex_3_2_7_complex fun A _ hA => by
    have := isFiniteMeasure_restrict.2 hA.ne
    exact (hf.restrict A).integrable hp.le).2

end IsFiltrationOfPartitionsR

end ReactionDiffusionLib.Krylov

end
