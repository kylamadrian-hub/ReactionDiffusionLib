/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.ParabolicOblique.Internal.BoundaryStraightening.VanishingFactor

/-!
# Lemma W, product form: vanishing factors with an approximating family

Boundary-straightening argument, Lemma W (part W2a). On `Q = {x_k > 0}` let `h ∈ L_p(Q)` be the
`L_p(Q)`-limit of smooth compactly supported `φ_n` whose spatial derivatives converge to `hx i`. Let
`m` be a real factor with `|m| ≤ L x_k` on `Q`, given with smooth `m_j`, `|m_j| ≤ K`,
`|D_i m_j| ≤ L'`, `m_j → m` and `D_i m_j → Mx i` a.e. on `Q`. Then `m h ∈ W̊^{0,1}_p(Q)`
(`isW01pZero_ofReal_mul`, `1 ≤ p < ∞`), with spatial derivatives `Mx i · h + m · hx i`.

For `m` bounded and Lipschitz in `x` the family `m_j` is obtained by mollification, with
`Mx = D m` the a.e. derivative of `m` on time slices (Rademacher's theorem); that construction
(part W2b) is not in this file.

Helpers: `fderiv_ofReal_mul_apply` (product rule for a real factor), `eLpNorm_ofReal_mul_le`
(bounded multipliers), `tendsto_eLpNorm_mul_of_tendsto_zero_ae` (dominated convergence with an
a.e. bound `B`).
-/

@[expose] public section

namespace ReactionDiffusionLib.ParabolicOblique.BoundaryStraightening

open MeasureTheory Filter Topology Set
open scoped ENNReal

variable {d : ℕ}

theorem fderiv_ofReal_mul_apply {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    {a : E' → ℝ} {φ : E' → ℂ} (ha : Differentiable ℝ a) (hφ : Differentiable ℝ φ)
    (z v : E') :
    fderiv ℝ (fun z => (a z : ℂ) * φ z) z v =
      (a z : ℂ) * fderiv ℝ φ z v + φ z * (fderiv ℝ a z v : ℂ) := by
  have hgc := (Complex.ofRealCLM.hasFDerivAt (x := a z)).comp z (ha z).hasFDerivAt
  have hprod := hgc.mul (hφ z).hasFDerivAt
  rw [show (fun z => (a z : ℂ) * φ z) = (Complex.ofRealCLM ∘ a) * φ from rfl, hprod.fderiv]
  simp [smul_eq_mul]

/-- A multiplier bounded by `B` a.e. multiplies `eLpNorm` by at most `B`. -/
theorem eLpNorm_ofReal_mul_le {α : Type*} [MeasurableSpace α] {μ : Measure α} {p : ℝ≥0∞}
    {c : α → ℝ} {f : α → ℂ} {B : ℝ} (hB : 0 ≤ B)
    (hm : AEStronglyMeasurable (fun z => (c z : ℂ) * f z) μ) (hc : ∀ᵐ z ∂μ, |c z| ≤ B) :
    eLpNorm (fun z => (c z : ℂ) * f z) p μ ≤ ENNReal.ofReal B * eLpNorm f p μ := by
  calc eLpNorm (fun z => (c z : ℂ) * f z) p μ ≤ eLpNorm ((B : ℂ) • f) p μ := by
        refine eLpNorm_mono_ae hm ?_
        filter_upwards [hc] with z hz
        rw [Pi.smul_apply, smul_eq_mul, norm_mul, norm_mul, Complex.norm_real,
          Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hB]
        exact mul_le_mul_of_nonneg_right hz (norm_nonneg _)
    _ = ENNReal.ofReal B * eLpNorm f p μ := by
        rw [eLpNorm_const_smul, ← ofReal_norm, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg hB]

/-- Dominated convergence in `L_p` (`0 < p < ∞`) with an a.e. bound `|c_n| ≤ B`. -/
theorem tendsto_eLpNorm_mul_of_tendsto_zero_ae {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {p : ℝ≥0∞} (hp0 : p ≠ 0) (hp : p ≠ ∞) {f : α → ℂ} (hf : MemLp f p μ)
    {c : ℕ → α → ℝ} {B : ℝ} (hc : ∀ n, AEStronglyMeasurable (c n) μ)
    (hcB : ∀ n, ∀ᵐ a ∂μ, |c n a| ≤ B) (hlim : ∀ᵐ a ∂μ, Tendsto (fun n => c n a) atTop (𝓝 0)) :
    Tendsto (fun n => eLpNorm (fun a => (c n a : ℂ) * f a) p μ) atTop (𝓝 0) := by
  have hpr : 0 < p.toReal := ENNReal.toReal_pos hp0 hp
  have hmeas : ∀ n, AEStronglyMeasurable (fun a => (c n a : ℂ) * f a) μ := fun n =>
    (Complex.continuous_ofReal.comp_aestronglyMeasurable (hc n)).mul hf.aestronglyMeasurable
  have heq : ∀ n, eLpNorm (fun a => (c n a : ℂ) * f a) p μ =
      (∫⁻ a, ‖(c n a : ℂ) * f a‖ₑ ^ p.toReal ∂μ) ^ (1 / p.toReal) := fun n =>
    eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp (hmeas n)
  simp_rw [heq]
  have hfin : ∫⁻ a, (ENNReal.ofReal B * ‖f a‖ₑ) ^ p.toReal ∂μ ≠ ∞ := by
    simp_rw [ENNReal.mul_rpow_of_nonneg _ _ hpr.le]
    rw [lintegral_const_mul' _ _ (by simp [ENNReal.rpow_eq_top_iff])]
    exact ENNReal.mul_ne_top (by simp [ENNReal.rpow_eq_top_iff])
      (lintegral_rpow_eNorm_lt_top_of_eLpNorm_lt_top hp0 hp hf.eLpNorm_lt_top).ne
  have hlint : Tendsto (fun n => ∫⁻ a, ‖(c n a : ℂ) * f a‖ₑ ^ p.toReal ∂μ) atTop (𝓝 0) := by
    have h := tendsto_lintegral_of_dominated_convergence' (μ := μ)
      (F := fun n a => ‖(c n a : ℂ) * f a‖ₑ ^ p.toReal) (f := fun _ => 0)
      (fun a => (ENNReal.ofReal B * ‖f a‖ₑ) ^ p.toReal)
      (fun n => ((hmeas n).eNorm).pow_const _) (fun n => ?_) hfin ?_
    · simpa using h
    · filter_upwards [hcB n] with a ha
      refine ENNReal.rpow_le_rpow ?_ hpr.le
      rw [eNorm_mul, ← ofReal_norm (c n a : ℂ), Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul_left (ENNReal.ofReal_le_ofReal ha) _
    · filter_upwards [hlim] with a ha
      have h1 : Tendsto (fun n => (c n a : ℂ) * f a) atTop (𝓝 0) := by
        simpa using ((Complex.continuous_ofReal.tendsto 0).comp ha).mul_const (f a)
      have h1' := h1.eNorm
      rw [eNorm_zero] at h1'
      have h2 := (ENNReal.continuous_rpow_const (y := p.toReal)).tendsto 0 |>.comp h1'
      rw [ENNReal.zero_rpow_of_pos hpr] at h2
      exact h2
  have h3 := (ENNReal.continuous_rpow_const (y := 1 / p.toReal)).tendsto 0 |>.comp hlint
  rw [ENNReal.zero_rpow_of_pos (by positivity : 0 < 1 / p.toReal)] at h3
  exact h3

theorem memLp_ofReal_mul {α : Type*} [MeasurableSpace α] {μ : Measure α} {p : ℝ≥0∞}
    {c : α → ℝ} {f : α → ℂ} {B : ℝ} (hc : AEStronglyMeasurable c μ)
    (hcB : ∀ᵐ z ∂μ, |c z| ≤ B) (hf : MemLp f p μ) :
    MemLp (fun z => (c z : ℂ) * f z) p μ := by
  refine (hf.const_smul (B : ℂ)).of_le
    ((Complex.continuous_ofReal.comp_aestronglyMeasurable hc).mul hf.aestronglyMeasurable) ?_
  filter_upwards [hcB] with z hz
  rw [Pi.smul_apply, smul_eq_mul, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
    Real.norm_eq_abs, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (hz.trans (le_abs_self B)) (norm_nonneg _)

/-- **Lemma W, product form.** On `Q = {x_k > 0}`, `m h ∈ W̊^{0,1}_p(Q)` for `h` with smooth
compactly supported `L_p(Q)`-approximants (with derivatives) and a real factor `m` vanishing like
`L x_k`, given with an approximating smooth family `m_j` (bounded, with bounded derivatives,
`m_j → m`, `D_i m_j → Mx i` a.e. on `Q`). -/
theorem isW01pZero_ofReal_mul (k : Fin d) {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp : p ≠ ∞)
    {h : ℝ × (Fin d → ℝ) → ℂ} {hx : Fin d → ℝ × (Fin d → ℝ) → ℂ}
    (hh : MemLp h p (volume.restrict (halfCyl k)))
    (hhx : ∀ i, MemLp (hx i) p (volume.restrict (halfCyl k)))
    {φ : ℕ → ℝ × (Fin d → ℝ) → ℂ} (hφs : ∀ n, ContDiff ℝ (⊤ : ℕ∞) (φ n))
    (hφc : ∀ n, HasCompactSupport (φ n))
    (hφh : Tendsto (fun n => eLpNorm (φ n - h) p (volume.restrict (halfCyl k))) atTop (𝓝 0))
    (hφhx : ∀ i, Tendsto (fun n => eLpNorm (fun z => fderiv ℝ (φ n) z (0, Pi.single i 1) -
      hx i z) p (volume.restrict (halfCyl k))) atTop (𝓝 0))
    {m : ℝ × (Fin d → ℝ) → ℝ} {Mx : Fin d → ℝ × (Fin d → ℝ) → ℝ} {K L L' : ℝ} (hL : 0 ≤ L)
    {mj : ℕ → ℝ × (Fin d → ℝ) → ℝ} (hmjs : ∀ j, ContDiff ℝ (⊤ : ℕ∞) (mj j))
    (hmjK : ∀ j z, |mj j z| ≤ K)
    (hmjL : ∀ j z i, |fderiv ℝ (mj j) z (0, Pi.single i 1)| ≤ L')
    (hmj : ∀ᵐ z ∂(volume.restrict (halfCyl k)), Tendsto (fun j => mj j z) atTop (𝓝 (m z)))
    (hMj : ∀ i, ∀ᵐ z ∂(volume.restrict (halfCyl k)),
      Tendsto (fun j => fderiv ℝ (mj j) z (0, Pi.single i 1)) atTop (𝓝 (Mx i z)))
    (hvan : ∀ᵐ z ∂(volume.restrict (halfCyl k)), |m z| ≤ L * z.2 k) :
    IsW01pZero p (halfCyl k) fun z => (m z : ℂ) * h z := by
  set μ := volume.restrict (halfCyl k) with hμ
  have hp0 : p ≠ 0 := (lt_of_lt_of_le zero_lt_one hp1).ne'
  have hK : 0 ≤ K := (abs_nonneg _).trans (hmjK 0 0)
  set L₂ := max L' 0 with hL₂
  have hL₂0 : 0 ≤ L₂ := le_max_right _ _
  have hmjL₂ : ∀ j z i, |fderiv ℝ (mj j) z (0, Pi.single i 1)| ≤ L₂ := fun j z i =>
    (hmjL j z i).trans (le_max_left _ _)
  have hmjc : ∀ j, Continuous (mj j) := fun j => (hmjs j).continuous
  have hDmjc : ∀ j i, Continuous fun z => fderiv ℝ (mj j) z (0, Pi.single i 1) := fun j i =>
    ((hmjs j).continuous_fderiv (by simp)).clm_apply continuous_const
  have hmm : AEStronglyMeasurable m μ :=
    aestronglyMeasurable_of_tendsto_ae atTop (fun j => (hmjc j).aestronglyMeasurable) hmj
  have hMm : ∀ i, AEStronglyMeasurable (Mx i) μ := fun i =>
    aestronglyMeasurable_of_tendsto_ae atTop (fun j => (hDmjc j i).aestronglyMeasurable) (hMj i)
  have hmK : ∀ᵐ z ∂μ, |m z| ≤ K := by
    filter_upwards [hmj] with z hz
    exact le_of_tendsto' ((continuous_abs.tendsto _).comp hz) fun j => hmjK j z
  have hML : ∀ i, ∀ᵐ z ∂μ, |Mx i z| ≤ L₂ := fun i => by
    filter_upwards [hMj i] with z hz
    exact le_of_tendsto' ((continuous_abs.tendsto _).comp hz) fun j => hmjL₂ j z i
  -- the data of Lemma W1
  have hF : MemLp (fun z => (m z : ℂ) * h z) p μ := memLp_ofReal_mul hmm hmK hh
  have hFx : ∀ i, MemLp (fun z => (Mx i z : ℂ) * h z + (m z : ℂ) * hx i z) p μ := fun i =>
    (memLp_ofReal_mul (hMm i) (hML i) hh).add (memLp_ofReal_mul hmm hmK (hhx i))
  have hG : MemLp (fun z => ((L : ℝ) : ℂ) * h z) p μ :=
    memLp_ofReal_mul aestronglyMeasurable_const (ae_of_all _ fun _ => le_refl |L|) hh
  have hFG : ∀ᵐ z ∂μ, ‖(m z : ℂ) * h z‖ ≤ z.2 k * ‖((L : ℝ) : ℂ) * h z‖ := by
    filter_upwards [hvan] with z hz
    rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
      Real.norm_eq_abs, abs_of_nonneg hL, ← mul_assoc, mul_comm (z.2 k) L]
    exact mul_le_mul_of_nonneg_right hz (norm_nonneg _)
  -- approximants `m_j φ_n`
  have hdiff : ∀ j n z i, fderiv ℝ (fun z => (mj j z : ℂ) * φ n z) z (0, Pi.single i 1) =
      (mj j z : ℂ) * fderiv ℝ (φ n) z (0, Pi.single i 1) +
        φ n z * (fderiv ℝ (mj j) z (0, Pi.single i 1) : ℂ) := fun j n z i =>
    fderiv_ofReal_mul_apply ((hmjs j).differentiable (by simp))
      ((hφs n).differentiable (by simp)) z _
  -- dominated convergence in `j`
  have hA := tendsto_eLpNorm_mul_of_tendsto_zero_ae hp0 hp hh (B := K + K)
    (c := fun j z => mj j z - m z) (fun j => (hmjc j).aestronglyMeasurable.sub hmm)
    (fun j => by
      filter_upwards [hmK] with z hz
      exact (abs_sub _ _).trans (add_le_add (hmjK j z) hz))
    (by filter_upwards [hmj] with z hz; simpa using hz.sub_const (m z))
  have hB := fun i => tendsto_eLpNorm_mul_of_tendsto_zero_ae hp0 hp hh (B := L₂ + L₂)
    (c := fun j z => fderiv ℝ (mj j) z (0, Pi.single i 1) - Mx i z)
    (fun j => (hDmjc j i).aestronglyMeasurable.sub (hMm i))
    (fun j => by
      filter_upwards [hML i] with z hz
      exact (abs_sub _ _).trans (add_le_add (hmjL₂ j z i) hz))
    (by filter_upwards [hMj i] with z hz; simpa using hz.sub_const (Mx i z))
  have hC := fun i => tendsto_eLpNorm_mul_of_tendsto_zero_ae hp0 hp (hhx i) (B := K + K)
    (c := fun j z => mj j z - m z) (fun j => (hmjc j).aestronglyMeasurable.sub hmm)
    (fun j => by
      filter_upwards [hmK] with z hz
      exact (abs_sub _ _).trans (add_le_add (hmjK j z) hz))
    (by filter_upwards [hmj] with z hz; simpa using hz.sub_const (m z))
  have hφh' : ∀ B : ℝ, Tendsto (fun n => ENNReal.ofReal B * eLpNorm (φ n - h) p μ) atTop
      (𝓝 0) := fun B => by
    have h := ENNReal.Tendsto.const_mul hφh (Or.inr (ENNReal.ofReal_ne_top (r := B)))
    rw [mul_zero] at h
    exact h
  have hφhx' : ∀ i, Tendsto (fun n => ENNReal.ofReal K * eLpNorm (fun z =>
      fderiv ℝ (φ n) z (0, Pi.single i 1) - hx i z) p μ) atTop (𝓝 0) := fun i => by
    have h := ENNReal.Tendsto.const_mul (hφhx i) (Or.inr (ENNReal.ofReal_ne_top (r := K)))
    rw [mul_zero] at h
    exact h
  have happrox : ∀ N : ℕ, ∃ ψ : ℝ × (Fin d → ℝ) → ℂ, ContDiff ℝ (⊤ : ℕ∞) ψ ∧
      HasCompactSupport ψ ∧
      eLpNorm (ψ - fun z => (m z : ℂ) * h z) p μ ≤ 4 * (N : ℝ≥0∞)⁻¹ ∧
      ∀ i, eLpNorm (fun z => fderiv ℝ ψ z (0, Pi.single i 1) -
        ((Mx i z : ℂ) * h z + (m z : ℂ) * hx i z)) p μ ≤ 4 * (N : ℝ≥0∞)⁻¹ := by
    intro N
    set q : ℝ≥0∞ := (N : ℝ≥0∞)⁻¹ with hq_def
    have hq : 0 < q := pos_iff_ne_zero.2 (ENNReal.inv_ne_zero.2 (ENNReal.natCast_ne_top N))
    obtain ⟨j, hjA, hjB, hjC⟩ := ((ENNReal.tendsto_nhds_zero.1 hA q hq).and
      ((eventually_all.2 fun i => ENNReal.tendsto_nhds_zero.1 (hB i) q hq).and
        (eventually_all.2 fun i => ENNReal.tendsto_nhds_zero.1 (hC i) q hq))).exists
    obtain ⟨n, hn1, hn2, hn3⟩ := ((ENNReal.tendsto_nhds_zero.1 (hφh' K) q hq).and
      ((ENNReal.tendsto_nhds_zero.1 (hφh' L₂) q hq).and
        (eventually_all.2 fun i => ENNReal.tendsto_nhds_zero.1 (hφhx' i) q hq))).exists
    have hmjC : Continuous fun z => (mj j z : ℂ) := Complex.continuous_ofReal.comp (hmjc j)
    have hφn : Continuous (φ n) := (hφs n).continuous
    have hdφ : ∀ i, Continuous fun z => fderiv ℝ (φ n) z (0, Pi.single i 1) := fun i =>
      ((hφs n).continuous_fderiv (by simp)).clm_apply continuous_const
    refine ⟨fun z => (mj j z : ℂ) * φ n z,
      (Complex.ofRealCLM.contDiff.comp (hmjs j)).mul (hφs n), (hφc n).mul_left, ?_,
      fun i => ?_⟩
    · have hsplit : (fun z => (mj j z : ℂ) * φ n z) - (fun z => (m z : ℂ) * h z) =
          (fun z => (mj j z : ℂ) * (φ n z - h z)) +
            fun z => ((mj j z - m z : ℝ) : ℂ) * h z := by
        funext z; simp only [Pi.sub_apply, Pi.add_apply]; push_cast; ring
      rw [hsplit]
      refine (eLpNorm_add_le hp1).trans ?_
      have h1 : eLpNorm (fun z => (mj j z : ℂ) * (φ n z - h z)) p μ ≤ q :=
        (eLpNorm_ofReal_mul_le (f := φ n - h) hK
          (hmjC.aestronglyMeasurable.mul (hφn.aestronglyMeasurable.sub hh.aestronglyMeasurable))
          (ae_of_all _ fun z => hmjK j z)).trans hn1
      calc _ ≤ q + q := add_le_add h1 hjA
        _ ≤ 4 * q := by
            rw [← two_mul]
            exact mul_le_mul_of_nonneg_right (by norm_num) zero_le
    · have hsplit : (fun z => fderiv ℝ (fun z => (mj j z : ℂ) * φ n z) z (0, Pi.single i 1) -
          ((Mx i z : ℂ) * h z + (m z : ℂ) * hx i z)) =
          (fun z => (mj j z : ℂ) * (fderiv ℝ (φ n) z (0, Pi.single i 1) - hx i z)) +
            (fun z => ((mj j z - m z : ℝ) : ℂ) * hx i z) +
            (fun z => (fderiv ℝ (mj j) z (0, Pi.single i 1) : ℂ) * (φ n z - h z)) +
            fun z => ((fderiv ℝ (mj j) z (0, Pi.single i 1) - Mx i z : ℝ) : ℂ) * h z := by
        funext z; simp only [Pi.add_apply, hdiff]; push_cast; ring
      rw [hsplit]
      have e1 : eLpNorm (fun z => (mj j z : ℂ) *
          (fderiv ℝ (φ n) z (0, Pi.single i 1) - hx i z)) p μ ≤ q :=
        (eLpNorm_ofReal_mul_le
          (f := fun z => fderiv ℝ (φ n) z (0, Pi.single i 1) - hx i z) hK
          (hmjC.aestronglyMeasurable.mul
            ((hdφ i).aestronglyMeasurable.sub (hhx i).aestronglyMeasurable))
          (ae_of_all _ fun z => hmjK j z)).trans (hn3 i)
      have e3 : eLpNorm (fun z => (fderiv ℝ (mj j) z (0, Pi.single i 1) : ℂ) *
          (φ n z - h z)) p μ ≤ q :=
        (eLpNorm_ofReal_mul_le (f := φ n - h) hL₂0
          ((Complex.continuous_ofReal.comp (hDmjc j i)).aestronglyMeasurable.mul
            (hφn.aestronglyMeasurable.sub hh.aestronglyMeasurable))
          (ae_of_all _ fun z => hmjL₂ j z i)).trans hn2
      calc _ ≤ eLpNorm ((fun z => (mj j z : ℂ) * (fderiv ℝ (φ n) z (0, Pi.single i 1) -
              hx i z)) + (fun z => ((mj j z - m z : ℝ) : ℂ) * hx i z) +
              fun z => (fderiv ℝ (mj j) z (0, Pi.single i 1) : ℂ) * (φ n z - h z)) p μ +
            eLpNorm (fun z => ((fderiv ℝ (mj j) z (0, Pi.single i 1) - Mx i z : ℝ) : ℂ) *
              h z) p μ := eLpNorm_add_le hp1
        _ ≤ q + q + q + q := by
            gcongr
            · refine (eLpNorm_add_le hp1).trans (add_le_add ?_ e3)
              exact (eLpNorm_add_le hp1).trans (add_le_add e1 (hjC i))
            · exact hjB i
        _ = 4 * q := by ring
  choose ψ hψs hψc hψ0 hψ1 using happrox
  have hlim : Tendsto (fun n : ℕ => 4 * (n : ℝ≥0∞)⁻¹) atTop (𝓝 0) := by
    simpa using ENNReal.Tendsto.const_mul ENNReal.tendsto_inv_nat_nhds_zero
      (Or.inr ENNReal.ofNat_ne_top)
  exact isW01pZero_of_vanishing k hp1 hp hF hFx hG hFG hψs hψc
    (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim (fun n => bot_le) hψ0)
    fun i => tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
      (fun n => bot_le) fun n => hψ1 n i

end ReactionDiffusionLib.ParabolicOblique.BoundaryStraightening
