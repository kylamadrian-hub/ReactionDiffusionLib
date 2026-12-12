/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.KPPTravelingWaves.WaveFromKinkSuperSub
public import ReactionDiffusionLib.Foundations.LinearODETools.GlueKinkSuperSub
public import ReactionDiffusionLib.Foundations.LinearODETools.AntitoneGlueChoices
public import ReactionDiffusionLib.Foundations.LinearODETools.ExpC2SecondDerivTest

/-!
# KPP waves of supercritical speed

For `c > 2√ν` let `λ < Λ` be the roots of `m² − c m + ν = 0`. The function `min(ν, e^{−λξ})` is an
upper solution and `ε (e^{−λξ} − e^{−(λ+δ)ξ})₊` a lower solution, so `kpp_wave_of_bounds` gives a
strictly decreasing wave with `k e^{−λξ} ≤ Φ ≤ e^{−λξ}` for large `ξ` (`kpp_wave_supercritical`).
-/

public section

namespace ReactionDiffusionLib.KPP

open Set Filter Topology Real ReactionDiffusionLib.ODE

/-- The smaller root `λ = (c − √(c² − 4ν))/2` of `m² − c m + ν = 0`. -/
@[expose] noncomputable def kppLam (ν c : ℝ) : ℝ := (c - Real.sqrt (c ^ 2 - 4 * ν)) / 2

/-- The larger root `Λ = (c + √(c² − 4ν))/2`. -/
@[expose] noncomputable def kppLamBig (ν c : ℝ) : ℝ := (c + Real.sqrt (c ^ 2 - 4 * ν)) / 2

theorem kppLam_kppLamBig_spec {ν c : ℝ} (hν : 0 < ν) (hc : 2 * Real.sqrt ν < c) :
    0 < kppLam ν c ∧ kppLam ν c < kppLamBig ν c ∧ kppLam ν c + kppLamBig ν c = c ∧
      kppLam ν c * kppLamBig ν c = ν := by
  have hsν : Real.sqrt ν ^ 2 = ν := Real.sq_sqrt hν.le
  have hs0 : 0 ≤ Real.sqrt ν := Real.sqrt_nonneg _
  have hc2 : 4 * ν < c ^ 2 := by nlinarith
  set d := Real.sqrt (c ^ 2 - 4 * ν)
  have hd2 : d ^ 2 = c ^ 2 - 4 * ν := Real.sq_sqrt (by linarith)
  have hd0 : 0 < d := Real.sqrt_pos.2 (by linarith)
  have hdc : d < c := by nlinarith
  unfold kppLam kppLamBig
  refine ⟨by linarith, by linarith, by ring, by nlinarith⟩

/-- **KPP waves of supercritical speed**, with the tail `≍ e^{−λξ}`. -/
theorem kpp_wave_supercritical {ν c : ℝ} (hν : 0 < ν) (hc : 2 * Real.sqrt ν < c) :
    ∃ Φ : ℝ → ℝ, IsKPPTravelingWave ν c Φ ∧ (∀ x, deriv Φ x < 0) ∧
      (∀ x, 0 < Φ x ∧ Φ x < ν) ∧ ∃ k K x₀ : ℝ, 0 < k ∧ ∀ x, x₀ ≤ x →
        k * exp (-(kppLam ν c * x)) ≤ Φ x ∧ Φ x ≤ K * exp (-(kppLam ν c * x)) := by
  obtain ⟨hl, hlL, hsum, hprod⟩ := kppLam_kppLamBig_spec hν hc
  set lam := kppLam ν c
  set Lam := kppLamBig ν c
  have hroot : lam ^ 2 - c * lam + ν = 0 := by rw [← hsum, ← hprod]; ring
  -- upper solution
  set ξ₂ := -Real.log ν / lam
  have hξ₂ : exp (-(lam * ξ₂)) = ν := by
    have : -(lam * ξ₂) = Real.log ν := by simp only [ξ₂]; field_simp
    rw [this, Real.exp_log hν]
  set e1 : ℝ → ℝ := fun x => exp (-(lam * x))
  have he1 : ∀ x, HasDerivAt e1 (-lam * e1 x) x := fun x => hasDerivAt_expNeg lam x
  have he1' : ∀ x, HasDerivAt (fun x => -lam * e1 x) (lam ^ 2 * e1 x) x := fun x => by
    convert (he1 x).const_mul (-lam) using 1; ring
  set Ub := glue ξ₂ (fun _ => ν) e1
  have hUb : IsKinkSuper 1 c (fun x => Ub x * (ν - Ub x)) Ub := by
    refine isKinkSuper_glue (f' := fun _ => 0) (f'' := fun _ => 0) (g' := fun x => -lam * e1 x)
      (g'' := fun x => lam ^ 2 * e1 x) (fun x => hasDerivAt_const x ν)
      (fun x => hasDerivAt_const x 0) he1 he1' (by simp only [e1]; rw [hξ₂])
      (by have := exp_pos (-(lam * ξ₂)); simp only [e1]; nlinarith) (fun x hx => ?_)
      (fun x hx => ?_)
    · simp only [Ub, glue_of_lt _ _ hx]; ring_nf; exact le_rfl
    · simp only [Ub, glue_of_ge _ _ hx.le]
      have := exp_pos (-(lam * x))
      nlinarith [sq_nonneg (e1 x)]
  have hanti : Antitone Ub :=
    antitone_glue (fun _ _ _ => le_rfl) (fun x y hxy => exp_le_exp.2 (by nlinarith))
      (by simp only [e1]; rw [hξ₂])
  have hUb0 : Tendsto Ub atTop (𝓝 0) := by
    refine (tendsto_expNeg_atTop hl).congr' ?_
    filter_upwards [eventually_ge_atTop ξ₂] with x hx
    simp only [Ub, glue_of_ge _ _ hx, e1]
  have hUbν : ∀ x, Ub x ≤ ν := fun x => by
    rcases lt_or_ge x ξ₂ with h | h
    · simp only [Ub, glue_of_lt _ _ h]; exact le_rfl
    · simp only [Ub, glue_of_ge _ _ h, e1]; rw [← hξ₂]; exact exp_le_exp.2 (by nlinarith)
  -- lower solution
  set δ := min lam (Lam - lam) / 2
  have hδ : 0 < δ := by have := lt_min hl (sub_pos.2 hlL); simp only [δ]; positivity
  have hδl : δ ≤ lam / 2 := by simp only [δ]; linarith [min_le_left lam (Lam - lam)]
  have hδL : δ ≤ (Lam - lam) / 2 := by simp only [δ]; linarith [min_le_right lam (Lam - lam)]
  set k := δ * (Lam - lam - δ)
  have hk : 0 < k := by have : 0 < Lam - lam - δ := by linarith
                        positivity
  set ε := min (min ν 1) k
  have hε : 0 < ε := lt_min (lt_min hν one_pos) hk
  have hεν : ε ≤ ν := (min_le_left _ _).trans (min_le_left _ _)
  have hε1 : ε ≤ 1 := (min_le_left _ _).trans (min_le_right _ _)
  have hεk : ε ≤ k := min_le_right _ _
  set e2 : ℝ → ℝ := fun x => exp (-((lam + δ) * x))
  have he2 : ∀ x, HasDerivAt e2 (-(lam + δ) * e2 x) x := fun x => hasDerivAt_expNeg (lam + δ) x
  have he2' : ∀ x, HasDerivAt (fun x => -(lam + δ) * e2 x) ((lam + δ) ^ 2 * e2 x) x :=
    fun x => by convert (he2 x).const_mul (-(lam + δ)) using 1; ring
  set φ : ℝ → ℝ := fun x => ε * (e1 x - e2 x)
  have hφ : ∀ x, HasDerivAt φ (ε * (-lam * e1 x - -(lam + δ) * e2 x)) x :=
    fun x => ((he1 x).sub (he2 x)).const_mul ε
  have hφ' : ∀ x, HasDerivAt (fun x => ε * (-lam * e1 x - -(lam + δ) * e2 x))
      (ε * (lam ^ 2 * e1 x - (lam + δ) ^ 2 * e2 x)) x :=
    fun x => ((he1' x).sub (he2' x)).const_mul ε
  have he12 : ∀ x, 0 ≤ x → e2 x ≤ e1 x := fun x hx => exp_le_exp.2 (by nlinarith)
  have he1le : ∀ x, 0 ≤ x → e1 x ≤ 1 := fun x hx => by
    simp only [e1]; rw [exp_le_one_iff]; nlinarith
  set Ul := glue 0 (fun _ => (0 : ℝ)) φ
  have hUl : IsKinkSub 1 c (fun x => Ul x * (ν - Ul x)) Ul := by
    refine isKinkSub_glue (f' := fun _ => 0) (f'' := fun _ => 0) (fun x => hasDerivAt_const x 0)
      (fun x => hasDerivAt_const x 0) hφ hφ' (by simp [φ, e1, e2]) ?_ (fun x hx => ?_)
      (fun x hx => ?_)
    · simp only [e1, e2, mul_zero, neg_zero, exp_zero, mul_one]; nlinarith
    · simp only [Ul, glue_of_lt _ _ hx]; ring_nf; exact le_rfl
    · simp only [Ul, glue_of_ge _ _ hx.le]
      have h12 := he12 x hx.le
      have he2p : 0 < e2 x := exp_pos _
      have he1p : 0 < e1 x := exp_pos _
      -- `e1² ≤ e2` on `x ≥ 0`
      have hsq : e1 x * e1 x ≤ e2 x := by
        simp only [e1, e2]; rw [← exp_add]; exact exp_le_exp.2 (by nlinarith)
      have hkey : (lam + δ) ^ 2 - c * (lam + δ) + ν = -k := by
        simp only [k]; rw [← hsum, ← hprod]; ring
      have hφle : φ x ≤ ε * e1 x := by simp only [φ]; nlinarith
      have hφ0 : 0 ≤ φ x := by simp only [φ]; nlinarith
      have hφsq : φ x * φ x ≤ ε * k * e2 x := by
        calc φ x * φ x ≤ (ε * e1 x) * (ε * e1 x) := by nlinarith
          _ = ε * ε * (e1 x * e1 x) := by ring
          _ ≤ ε * k * e2 x := by
            have : ε * ε ≤ ε * k := mul_le_mul_of_nonneg_left hεk hε.le
            nlinarith [mul_nonneg hε.le hε.le]
      have hexp : 1 * (ε * (lam ^ 2 * e1 x - (lam + δ) ^ 2 * e2 x)) +
          c * (ε * (-lam * e1 x - -(lam + δ) * e2 x)) + φ x * (ν - φ x) =
          ε * ((lam ^ 2 - c * lam + ν) * e1 x - ((lam + δ) ^ 2 - c * (lam + δ) + ν) * e2 x)
            - φ x * φ x := by simp only [φ]; ring
      rw [hexp, hroot, hkey]
      nlinarith
  have hUl0 : ∀ x, 0 ≤ Ul x := fun x => by
    rcases lt_or_ge x 0 with h | h
    · simp only [Ul, glue_of_lt _ _ h]; exact le_rfl
    · simp only [Ul, glue_of_ge _ _ h, φ]; nlinarith [he12 x h]
  have hord : ∀ x, Ul x ≤ Ub x := fun x => by
    have hUb0' : 0 ≤ Ub x := by
      rcases lt_or_ge x ξ₂ with h | h
      · simp only [Ub, glue_of_lt _ _ h]; exact hν.le
      · simp only [Ub, glue_of_ge _ _ h]; exact (exp_pos _).le
    rcases lt_or_ge x 0 with h | h
    · simp only [Ul, glue_of_lt _ _ h]; exact hUb0'
    · simp only [Ul, glue_of_ge _ _ h, φ]
      have h1 := he1le x h
      have h12 := he12 x h
      have he2p : 0 < e2 x := exp_pos _
      rcases lt_or_ge x ξ₂ with h' | h'
      · simp only [Ub, glue_of_lt _ _ h']; nlinarith
      · simp only [Ub, glue_of_ge _ _ h']; nlinarith
  have hpos : ∃ x, 0 < Ul x := by
    refine ⟨1, ?_⟩
    simp only [Ul, glue_of_ge _ _ zero_le_one, φ, e1, e2]
    refine mul_pos hε (sub_pos.2 (exp_lt_exp.2 ?_))
    nlinarith
  obtain ⟨Φ, hΦ, hd, hrange, hbet⟩ := kpp_wave_of_bounds hν hUb hUl hord
    (fun x => ⟨hUl0 x, hUbν x⟩) hanti hpos hUb0
  refine ⟨Φ, hΦ, hd, hrange, ε / 2, 1, max ξ₂ (Real.log 2 / δ), by positivity,
    fun x hx => ⟨?_, ?_⟩⟩
  · have hx0 : 0 ≤ x := by
      have : 0 ≤ Real.log 2 / δ := by have := Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2)
                                      positivity
      linarith [le_max_right ξ₂ (Real.log 2 / δ)]
    have hlow := (hbet x).1
    simp only [Ul, glue_of_ge _ _ hx0, φ] at hlow
    -- `e2 ≤ e1 / 2` for `x ≥ log 2 / δ`
    have hx2 : Real.log 2 / δ ≤ x := (le_max_right _ _).trans hx
    have hδx : Real.log 2 ≤ δ * x := by rwa [div_le_iff₀ hδ, mul_comm] at hx2
    have hhalf : e2 x ≤ e1 x / 2 := by
      simp only [e1, e2]
      rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 2)]
      have : exp (-((lam + δ) * x)) * 2 = exp (-((lam + δ) * x) + Real.log 2) := by
        rw [exp_add, Real.exp_log (by norm_num)]
      rw [this]; exact exp_le_exp.2 (by nlinarith)
    simp only [e1] at hhalf hlow ⊢
    nlinarith
  · have hx2 : ξ₂ ≤ x := (le_max_left _ _).trans hx
    have hup := (hbet x).2
    simp only [Ub, glue_of_ge _ _ hx2, e1] at hup
    linarith

end ReactionDiffusionLib.KPP
