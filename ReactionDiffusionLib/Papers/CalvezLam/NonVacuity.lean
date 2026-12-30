/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.Papers.CalvezLam.Thm1
public import ReactionDiffusionLib.Papers.CalvezLam.Thm2_v2
public import ReactionDiffusionLib.Papers.CalvezLam.Thm5
public import ReactionDiffusionLib.Papers.CalvezLam.SatisfiesG
public import ReactionDiffusionLib.Papers.CalvezLam.SatisfiesL1
public import ReactionDiffusionLib.Papers.CalvezLam.SatisfiesL2
public import ReactionDiffusionLib.Papers.CalvezLam.SatisfiesL4
public import ReactionDiffusionLib.Papers.CalvezLam.SatisfiesL5
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.Calculus.ContDiff.RCLike
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import Mathlib.Analysis.Calculus.Deriv.Support
public import Mathlib.Analysis.Calculus.FDeriv.Measurable
public import Mathlib.Analysis.BoundedVariation
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.Topology.Order.Compact

/-!
# Calvez–Lam: the hypotheses of Theorems 1, 2 and 9 are satisfiable

The model `H(I, x, p) = |p|² − I` (so `L(I, x, v) = |v|²/4 + I`), `g(x) = |x|²`, `I ≡ 0`
(any `d`, any `T`):
* the Legendre transform of `|p|² + c` is `|v|²/4 − c`;
* `H` is `𝒞²` and satisfies (H1); its Lagrangian satisfies (L1)–(L5); `g` satisfies (G);
* `thm2_nonvacuous`: all hypotheses of `CalvezLam.thm2_v2`;
* `thm2_v2_nonvacuous`: `CalvezLam.thm2_v2` applied to the model, for `T > 0`: some `u`
  satisfies every premise of the uniqueness clause, and every such `u` vanishes at `x = 0`;
* `thm1_nonvacuous`: all hypotheses of `CalvezLam.thm1` (`I₁ = I₂ ≡ 0`; the variational solution
  is nonnegative and vanishes at `x = 0`);
* `thm5_nonvacuous`: all hypotheses of `CalvezLam.thm5` (Theorem 9 of arXiv:1809.05317v1), with
  `u = V = |x|²/(1 + 4t)`; the localised sub/supersolution conditions are proved by an envelope
  argument: `m` is Lipschitz, `S = −m'` at every point of differentiability (first-order
  conditions in `y` and in `t`), Rademacher (a.e. differentiability) and integration by parts for
  absolutely continuous functions (`envelope_identity`).
-/

public section

namespace CalvezLam.NonVacuity

open ReactionDiffusionLib.Viscosity Filter

variable {d : ℕ}

local notation "𝔼" => EuclideanSpace ℝ (Fin d)

theorem legendreTransform_normSq_add (c : ℝ) (v : 𝔼) :
    legendreTransform (fun p : 𝔼 => ‖p‖ ^ 2 + c) v = ‖v‖ ^ 2 / 4 - c := by
  have hbd : ∀ p : 𝔼, inner ℝ p v - (‖p‖ ^ 2 + c) ≤ ‖v‖ ^ 2 / 4 - c := by
    intro p
    have h := norm_sub_sq_real p ((1 / 2 : ℝ) • v)
    rw [inner_smul_right, norm_smul] at h
    have h0 : 0 ≤ ‖p - (1 / 2 : ℝ) • v‖ ^ 2 := by positivity
    have hn : ‖(1 / 2 : ℝ)‖ = 1 / 2 := by norm_num
    rw [hn] at h
    nlinarith
  apply le_antisymm
  · exact ciSup_le hbd
  · refine le_ciSup_of_le ⟨_, Set.forall_mem_range.2 hbd⟩ ((1 / 2 : ℝ) • v) ?_
    have hn : ‖(1 / 2 : ℝ)‖ = 1 / 2 := by norm_num
    dsimp only
    rw [inner_smul_left, norm_smul, real_inner_self_eq_norm_sq, conj_trivial, hn]
    apply le_of_eq
    ring

theorem lagrangian_model :
    lagrangian (fun (I : ℝ) (_ : 𝔼) (p : 𝔼) => ‖p‖ ^ 2 - I) =
      fun I _ v => ‖v‖ ^ 2 / 4 + I := by
  funext I x v
  have := legendreTransform_normSq_add (-I) v
  simp only [sub_neg_eq_add] at this
  simpa [lagrangian, sub_eq_add_neg] using this

/-- The second derivative of `v ↦ a ‖v‖² + b` is `2a⟪w, w⟫`. -/
theorem fderiv_fderiv_normSq (a b : ℝ) (v w : 𝔼) :
    fderiv ℝ (fderiv ℝ (fun u : 𝔼 => a * ‖u‖ ^ 2 + b)) v w w = 2 * a * ‖w‖ ^ 2 := by
  have h1 : fderiv ℝ (fun u : 𝔼 => a * ‖u‖ ^ 2 + b) = (2 * a) • innerSL ℝ := by
    funext u
    have : HasFDerivAt (fun u : 𝔼 => a * ‖u‖ ^ 2 + b) (a • (2 • innerSL ℝ u)) u :=
      ((hasStrictFDerivAt_norm_sq u).hasFDerivAt.const_mul a).add_const b
    rw [this.fderiv]
    ext y
    simp
    ring
  rw [h1, ContinuousLinearMap.fderiv]
  change (2 * a) * inner ℝ w w = _
  rw [real_inner_self_eq_norm_sq]

theorem satisfiesH1_model : SatisfiesH1 (fun (I : ℝ) (_ : 𝔼) (p : 𝔼) => ‖p‖ ^ 2 - I) := by
  refine ⟨fun I x p w hw => ?_, fun I x => ?_⟩
  · have h := fderiv_fderiv_normSq (d := d) 1 (-I) p w
    simp only [one_mul, ← sub_eq_add_neg] at h
    rw [h]
    have : 0 < ‖w‖ := norm_pos_iff.2 hw
    positivity
  · have hf : Tendsto (fun r : ℝ => (r ^ 2 - I) / r) atTop atTop := by
      have h2 : Tendsto (fun r : ℝ => r + -(I / r)) atTop atTop :=
        tendsto_id.atTop_add (tendsto_const_nhds.div_atTop tendsto_id).neg
      refine h2.congr' ?_
      filter_upwards [eventually_gt_atTop 0] with r hr
      field_simp
      ring
    exact hf.comp tendsto_norm_cocompact_atTop

theorem contDiff_model :
    ContDiff ℝ 2 (fun z : ℝ × 𝔼 × 𝔼 => ‖z.2.2‖ ^ 2 - z.1) :=
  ((contDiff_norm_sq ℝ).comp (contDiff_snd.comp contDiff_snd)).sub contDiff_fst

theorem satisfiesL_model :
    SatisfiesL1 (fun (I : ℝ) (_ : 𝔼) (v : 𝔼) => ‖v‖ ^ 2 / 4 + I) ∧
    SatisfiesL2 (fun (I : ℝ) (_ : 𝔼) (v : 𝔼) => ‖v‖ ^ 2 / 4 + I) ∧
    SatisfiesL3 (fun (I : ℝ) (_ : 𝔼) (v : 𝔼) => ‖v‖ ^ 2 / 4 + I) ∧
    SatisfiesL4 (fun (I : ℝ) (_ : 𝔼) (v : 𝔼) => ‖v‖ ^ 2 / 4 + I) ∧
    SatisfiesL5 (fun (I : ℝ) (_ : 𝔼) (v : 𝔼) => ‖v‖ ^ 2 / 4 + I) := by
  refine ⟨fun I x v w hw => ?_, fun I x v => ?_, fun J hJ => ?_, fun J hJ K hK => ?_,
    fun I x v => ?_⟩
  · have h := fderiv_fderiv_normSq (d := d) (1 / 4) I v w
    have h' : (fun u : 𝔼 => ‖u‖ ^ 2 / 4 + I) = fun u => 1 / 4 * ‖u‖ ^ 2 + I := by
      funext u; ring
    simp only [h', h]
    have : 0 < ‖w‖ := norm_pos_iff.2 hw
    positivity
  · simp
  · refine ⟨J, hJ, fun r => r ^ 2 / 4, fun r _ => by positivity, ?_, fun I hI x v => ?_⟩
    · have h2 : Tendsto (fun r : ℝ => r / 4) atTop atTop := tendsto_id.atTop_div_const (by norm_num)
      refine h2.congr' ?_
      filter_upwards [eventually_gt_atTop 0] with r hr
      field_simp
    · simp only
      linarith [hI.1]
  · refine ⟨J + 1, by linarith, 1, one_pos, fun I hI x _ v => ?_⟩
    simp only [fderiv_const_apply, norm_zero, one_mul]
    have : 0 ≤ ‖v‖ ^ 2 / 4 := by positivity
    linarith [hI.1]
  · simp only [norm_zero]
    have : 0 ≤ ‖v‖ ^ 2 / 4 := by positivity
    norm_num
    positivity

theorem satisfiesG_model : SatisfiesG (fun x : 𝔼 => ‖x‖ ^ 2) :=
  ⟨(contDiff_norm_sq ℝ).locallyLipschitz, fun x => by positivity, ⟨0, by simp⟩,
    (tendsto_pow_atTop two_ne_zero).comp tendsto_norm_cocompact_atTop⟩


/-- The model Hamiltonian `H(I, x, p) = |p|² − I`. -/
noncomputable abbrev Hm : ℝ → 𝔼 → 𝔼 → ℝ := fun I _ p => ‖p‖ ^ 2 - I

/-- The model datum `g(x) = |x|²`. -/
noncomputable abbrev gm : 𝔼 → ℝ := fun x => ‖x‖ ^ 2

theorem structural_model :
    ContDiff ℝ 2 (fun z : ℝ × 𝔼 × 𝔼 => Hm (d := d) z.1 z.2.1 z.2.2) ∧ SatisfiesH1 (Hm (d := d)) ∧
      SatisfiesL1 (lagrangian (Hm (d := d))) ∧ SatisfiesL2 (lagrangian (Hm (d := d))) ∧
      SatisfiesL3 (lagrangian (Hm (d := d))) ∧ SatisfiesL4 (lagrangian (Hm (d := d))) ∧
      SatisfiesL5 (lagrangian (Hm (d := d))) ∧ SatisfiesG (gm (d := d)) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := satisfiesL_model (d := d)
  have hL : lagrangian (Hm (d := d)) = fun I _ v => ‖v‖ ^ 2 / 4 + I := lagrangian_model
  exact ⟨contDiff_model, satisfiesH1_model, hL ▸ h1, hL ▸ h2, hL ▸ h3, hL ▸ h4, hL ▸ h5,
    satisfiesG_model⟩

theorem boundedVariationOn_zero (s : Set ℝ) : BoundedVariationOn (fun _ : ℝ => (0 : ℝ)) s := by
  simp [BoundedVariationOn, eVariationOn.constant_on]

/-- For `I ≡ 0` the variational solution of the model is nonnegative. -/
theorem variationalSolution_model_nonneg {t : ℝ} (ht : 0 ≤ t) (x : 𝔼) :
    0 ≤ variationalSolution (lagrangian (Hm (d := d))) (fun _ => 0) gm t x := by
  have hL : lagrangian (Hm (d := d)) = fun I _ v => ‖v‖ ^ 2 / 4 + I := lagrangian_model
  rw [hL]
  unfold variationalSolution
  refine le_iInf₂ fun γ _ => ?_
  refine EReal.coe_nonneg.2 (add_nonneg ?_ (by positivity))
  exact intervalIntegral.integral_nonneg ht fun s _ => by positivity

/-- For `I ≡ 0` the variational solution of the model vanishes at `x = 0` (constant curve). -/
theorem variationalSolution_model_zero (t : ℝ) (ht : 0 ≤ t) :
    variationalSolution (lagrangian (Hm (d := d))) (fun _ => 0) gm t 0 = 0 := by
  refine le_antisymm ?_ (variationalSolution_model_nonneg ht 0)
  have hL : lagrangian (Hm (d := d)) = fun I _ v => ‖v‖ ^ 2 / 4 + I := lagrangian_model
  rw [hL]
  unfold variationalSolution
  have hac : AbsolutelyContinuousOnInterval (fun _ : ℝ => (0 : 𝔼)) 0 t :=
    (LipschitzWith.const (0 : 𝔼)).lipschitzOnWith.absolutelyContinuousOnInterval
  refine (iInf₂_le (fun _ : ℝ => (0 : 𝔼)) ⟨hac, rfl, ?_⟩).trans ?_
  · simp
  · simp

/-- **Non-vacuity of `CalvezLam.thm2_v2`**: all its hypotheses hold simultaneously
(`H = |p|² − I`, `g = |x|²`, `I ≡ 0`, any `T`). -/
theorem thm2_nonvacuous (T : ℝ) : ∃ (H : ℝ → 𝔼 → 𝔼 → ℝ) (g : 𝔼 → ℝ) (I : ℝ → ℝ),
    ContDiff ℝ 2 (fun z : ℝ × 𝔼 × 𝔼 => H z.1 z.2.1 z.2.2) ∧ SatisfiesH1 H ∧
      SatisfiesL1 (lagrangian H) ∧ SatisfiesL2 (lagrangian H) ∧
      SatisfiesL3 (lagrangian H) ∧ SatisfiesL4 (lagrangian H) ∧ SatisfiesG g ∧
      BoundedVariationOn I (Set.Ioo 0 T) := by
  obtain ⟨h0, h1, h2, h3, h4, h5, -, hg⟩ := structural_model (d := d)
  exact ⟨Hm, gm, fun _ => 0, h0, h1, h2, h3, h4, h5, hg, boundedVariationOn_zero _⟩

/-- **Non-vacuity of `CalvezLam.thm1`**: all its hypotheses hold simultaneously
(`H = |p|² − I`, `g = |x|²`, `I₁ = I₂ ≡ 0`, any `T`). -/
theorem thm1_nonvacuous (T : ℝ) : ∃ (H : ℝ → 𝔼 → 𝔼 → ℝ) (g : 𝔼 → ℝ) (I₁ I₂ : ℝ → ℝ),
    ContDiff ℝ 2 (fun z : ℝ × 𝔼 × 𝔼 => H z.1 z.2.1 z.2.2) ∧ SatisfiesH1 H ∧
      SatisfiesL1 (lagrangian H) ∧ SatisfiesL2 (lagrangian H) ∧
      SatisfiesL3 (lagrangian H) ∧ SatisfiesL4 (lagrangian H) ∧ SatisfiesG g ∧
      BoundedVariationOn I₁ (Set.Ioo 0 T) ∧ BoundedVariationOn I₂ (Set.Ioo 0 T) ∧
      (∀ t ∈ Set.Ioo 0 T, (∀ x, 0 ≤ variationalSolution (lagrangian H) I₁ g t x) ∧
        ∃ x, variationalSolution (lagrangian H) I₁ g t x = 0) ∧
      (∀ t ∈ Set.Ioo 0 T, (∀ x, 0 ≤ variationalSolution (lagrangian H) I₂ g t x) ∧
        ∃ x, variationalSolution (lagrangian H) I₂ g t x = 0) := by
  obtain ⟨h0, h1, h2, h3, h4, h5, -, hg⟩ := structural_model (d := d)
  have hV : ∀ t ∈ Set.Ioo 0 T,
      (∀ x, 0 ≤ variationalSolution (lagrangian (Hm (d := d))) (fun _ => 0) gm t x) ∧
        ∃ x, variationalSolution (lagrangian (Hm (d := d))) (fun _ => 0) gm t x = 0 :=
    fun t ht => ⟨variationalSolution_model_nonneg ht.1.le,
      ⟨0, variationalSolution_model_zero t ht.1.le⟩⟩
  exact ⟨Hm, gm, fun _ => 0, fun _ => 0, h0, h1, h2, h3, h4, h5, hg,
    boundedVariationOn_zero _, boundedVariationOn_zero _, hV, hV⟩

/-- The solution `V(t, x) = |x|²/(1 + 4t)` of `∂ₜV + |∇V|² = 0`, `V(0) = |x|²`. -/
noncomputable def Vm (t : ℝ) (x : 𝔼) : ℝ := ‖x‖ ^ 2 / (1 + 4 * t)

theorem locallyLipschitzOn_Vm (T : ℝ) :
    LocallyLipschitzOn (Set.Ico 0 T ×ˢ Set.univ) (fun z : ℝ × 𝔼 => Vm z.1 z.2) := by
  refine ContDiffOn.locallyLipschitzOn ((convex_Ico 0 T).prod convex_univ) ?_
  refine ((contDiff_norm_sq ℝ).comp contDiff_snd).contDiffOn.div
    ((contDiff_const.add (contDiff_const.mul contDiff_fst)).contDiffOn) ?_
  rintro ⟨t, x⟩ ⟨ht, -⟩
  have : 0 ≤ t := ht.1
  positivity

end CalvezLam.NonVacuity

/-! ### The sub/supersolution conditions for `V = |x|²/(1 + 4t)` (completing `thm5`) -/

namespace CalvezLam.NonVacuity

open ReactionDiffusionLib.Viscosity Filter MeasureTheory Set Topology

/-- **Envelope identity.** If `m` is Lipschitz on `(a, b)`, `S = −m'` at every point of `(a, b)`
where `m` is differentiable, and `S` is bounded on `(a, b)`, then `m` and `S` are locally
integrable on `(a, b)` and `∫ S ψ = ∫ m ψ'` for every `C¹` test function `ψ` supported in
`(a, b)`. -/
theorem envelope_identity {m S : ℝ → ℝ} {a b C : ℝ} {K : NNReal}
    (hlip : LipschitzOnWith K m (Ioo a b))
    (hS : ∀ t ∈ Ioo a b, DifferentiableAt ℝ m t → S t = -deriv m t)
    (hSb : ∀ t ∈ Ioo a b, |S t| ≤ C) :
    LocallyIntegrableOn m (Ioo a b) ∧ LocallyIntegrableOn S (Ioo a b) ∧
      ∀ ψ : ℝ → ℝ, ContDiff ℝ 1 ψ → HasCompactSupport ψ → tsupport ψ ⊆ Ioo a b →
        ∫ t, S t * ψ t = ∫ t, m t * deriv ψ t := by
  have hdiff : ∀ᵐ t, t ∈ Ioo a b → DifferentiableAt ℝ m t := by
    filter_upwards [hlip.ae_differentiableWithinAt_of_mem_real] with t ht hmem
    exact (ht hmem).differentiableAt (isOpen_Ioo.mem_nhds hmem)
  have hae : ∀ᵐ t, t ∈ Ioo a b → S t = -deriv m t := by
    filter_upwards [hdiff] with t ht hmem
    exact hS t hmem (ht hmem)
  have hSloc : LocallyIntegrableOn S (Ioo a b) := by
    rw [locallyIntegrableOn_iff isOpen_Ioo.isLocallyClosed]
    intro k hk hkc
    have h1 : IntegrableOn (fun t => -deriv m t) k := by
      refine Measure.integrableOn_of_bounded (M := C) hkc.measure_lt_top.ne
        (measurable_deriv m).neg.aestronglyMeasurable ?_
      rw [ae_restrict_iff' hkc.measurableSet]
      filter_upwards [hae] with t ht htk
      rw [Real.norm_eq_abs, ← ht (hk htk)]
      exact hSb t (hk htk)
    refine h1.congr_fun_ae ?_
    rw [EventuallyEq, ae_restrict_iff' hkc.measurableSet]
    filter_upwards [hae] with t ht htk
    exact (ht (hk htk)).symm
  refine ⟨hlip.continuousOn.locallyIntegrableOn measurableSet_Ioo, hSloc, ?_⟩
  intro ψ hψ hψc hψs
  by_cases hne : (tsupport ψ).Nonempty
  swap
  · have h0 : ∀ t, ψ t = 0 := fun t => by
      by_contra h
      exact hne ⟨t, subset_tsupport _ h⟩
    have h0' : ∀ t, deriv ψ t = 0 := fun t => by
      by_contra h
      exact hne ⟨t, support_deriv_subset h⟩
    simp [h0, h0']
  set k := tsupport ψ
  have hkc : IsCompact k := hψc
  set c := sInf k
  set d := sSup k
  have hc : c ∈ k := hkc.sInf_mem hne
  have hd : d ∈ k := hkc.sSup_mem hne
  have hkcd : ∀ t ∈ k, c ≤ t ∧ t ≤ d := fun t ht =>
    ⟨csInf_le hkc.bddBelow ht, le_csSup hkc.bddAbove ht⟩
  have hac := (hψs hc).1
  have hdb := (hψs hd).2
  have hcd : c ≤ d := (hkcd c hc).2
  obtain ⟨c', hac', hc'c⟩ := exists_between hac
  obtain ⟨d', hdd', hd'b⟩ := exists_between hdb
  have hc'd' : c' ≤ d' := by linarith
  have hout : ∀ t, t ∉ Ioo c' d' → t ∉ k := fun t ht htk => by
    obtain ⟨h1, h2⟩ := hkcd t htk
    exact ht ⟨by linarith, by linarith⟩
  have hψ0 : ∀ t, t ∉ Ioo c' d' → ψ t = 0 := fun t ht =>
    image_eq_zero_of_notMem_tsupport (hout t ht)
  have hψ'0 : ∀ t, t ∉ Ioo c' d' → deriv ψ t = 0 := fun t ht => by
    by_contra h
    exact hout t ht (support_deriv_subset h)
  have hsub : uIcc c' d' ⊆ Ioo a b := by
    rw [uIcc_of_le hc'd']
    intro t ht
    exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hL : ∫ t, S t * ψ t = ∫ t in c'..d', S t * ψ t := by
    rw [intervalIntegral.integral_of_le hc'd', setIntegral_eq_integral_of_forall_compl_eq_zero]
    intro t ht
    rw [hψ0 t fun h => ht (Ioo_subset_Ioc_self h), mul_zero]
  have hR : ∫ t, m t * deriv ψ t = ∫ t in c'..d', m t * deriv ψ t := by
    rw [intervalIntegral.integral_of_le hc'd', setIntegral_eq_integral_of_forall_compl_eq_zero]
    intro t ht
    rw [hψ'0 t fun h => ht (Ioo_subset_Ioc_self h), mul_zero]
  have hmac : AbsolutelyContinuousOnInterval m c' d' :=
    (hlip.mono hsub).absolutelyContinuousOnInterval
  have hψac : AbsolutelyContinuousOnInterval ψ c' d' :=
    hψ.contDiffOn.absolutelyContinuousOnInterval
  have key := hmac.integral_mul_deriv_eq_deriv_mul hψac
  have hc'0 : ψ c' = 0 := hψ0 c' fun h => (lt_irrefl _ h.1)
  have hd'0 : ψ d' = 0 := hψ0 d' fun h => (lt_irrefl _ h.2)
  have hcongr : ∫ t in c'..d', deriv m t * ψ t = ∫ t in c'..d', -(S t * ψ t) := by
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [hae] with t ht htI
    rw [uIoc_of_le hc'd'] at htI
    have : t ∈ Ioo a b := hsub (by rw [uIcc_of_le hc'd']; exact Ioc_subset_Icc_self htI)
    rw [ht this]
    ring
  rw [hL, hR, key, hc'0, hd'0, hcongr, intervalIntegral.integral_neg]
  ring

variable {d : ℕ}

local notation "𝔼" => EuclideanSpace ℝ (Fin d)

theorem Vm_sub_le (y : 𝔼) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    |Vm t y - Vm s y| ≤ 4 * ‖y‖ ^ 2 * |t - s| := by
  have h1 : 0 < 1 + 4 * t := by linarith
  have h2 : 0 < 1 + 4 * s := by linarith
  have he : Vm t y - Vm s y = ‖y‖ ^ 2 * (4 * (s - t)) / ((1 + 4 * t) * (1 + 4 * s)) := by
    unfold Vm
    field_simp
    ring
  rw [he, abs_div, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ ‖y‖ ^ 2),
    abs_of_pos (by positivity : (0 : ℝ) < (1 + 4 * t) * (1 + 4 * s)), div_le_iff₀ (by positivity),
    abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4), abs_sub_comm s t]
  have h3 : 1 ≤ (1 + 4 * t) * (1 + 4 * s) := by nlinarith
  have h4 : 0 ≤ ‖y‖ ^ 2 * (4 * |t - s|) := by positivity
  nlinarith

theorem hasDerivAt_Vm_time (y : 𝔼) {t : ℝ} (ht : 0 < 1 + 4 * t) :
    HasDerivAt (fun s => Vm s y) (-(4 * ‖y‖ ^ 2) / (1 + 4 * t) ^ 2) t := by
  have h1 : HasDerivAt (fun s : ℝ => 1 + 4 * s) 4 t := by
    simpa using ((hasDerivAt_id t).const_mul (4 : ℝ)).const_add 1
  have h2 := (hasDerivAt_const t (‖y‖ ^ 2)).div h1 ht.ne'
  refine h2.congr_deriv ?_
  ring

/-- First-order condition: at an extremum `y` of `V(t, ·) − φ`, `|∇φ(y)|² = 4|y|²/(1 + 4t)²`. -/
theorem norm_gradient_sq_of_extr {φ : 𝔼 → ℝ} (hφ : ContDiff ℝ 1 φ) {t : ℝ} (ht : 0 < 1 + 4 * t)
    {y : 𝔼} (hy : IsLocalExtr (fun z => Vm t z - φ z) y) :
    ‖gradient φ y‖ ^ 2 - 0 = 4 * ‖y‖ ^ 2 / (1 + 4 * t) ^ 2 := by
  have hV : HasFDerivAt (fun z : 𝔼 => Vm t z) ((1 + 4 * t)⁻¹ • (2 • innerSL ℝ y)) y := by
    have := ((hasStrictFDerivAt_norm_sq y).hasFDerivAt).const_mul (1 + 4 * t)⁻¹
    refine this.congr_of_eventuallyEq (Eventually.of_forall fun z => ?_)
    simp only [Vm]
    ring
  have hφd : HasFDerivAt φ (fderiv ℝ φ y) y :=
    ((hφ.differentiable one_ne_zero) y).hasFDerivAt
  have h0 := hy.hasFDerivAt_eq_zero (hV.sub hφd)
  have hf : fderiv ℝ φ y = (1 + 4 * t)⁻¹ • (2 • innerSL ℝ y) := (sub_eq_zero.mp h0).symm
  have hn : ‖gradient φ y‖ = ‖fderiv ℝ φ y‖ := by
    unfold gradient
    exact (InnerProductSpace.toDual ℝ 𝔼).symm.norm_map _
  rw [hn, hf, norm_smul, two_smul, ← two_smul ℝ ((innerSL ℝ) y), norm_smul, innerSL_apply_norm,
    Real.norm_eq_abs, Real.norm_eq_abs, abs_inv, abs_of_pos ht, abs_two]
  field_simp
  ring

/-- `V` satisfies the localised Lions–Perthame subsolution condition for `F = |p|² − 0`. -/
theorem isSubsolution_Vm (T : ℝ) :
    IsTimeMeasurableHJSubsolution (fun t x p => Hm (d := d) ((fun _ : ℝ => (0 : ℝ)) t) x p) T
      Vm := by
  intro a b ha hab _ φ R m S hφ hmax hball hglb
  have hpos : ∀ t ∈ Ioo a b, 0 < 1 + 4 * t := fun t ht => by linarith [ht.1]
  have hnn : ∀ t ∈ Ioo a b, 0 ≤ t := fun t ht => by linarith [ht.1]
  have hle : ∀ t ∈ Ioo a b, ∀ z, Vm t z - φ z ≤ m t := fun t ht z =>
    (hmax t ht).2 ⟨z, rfl⟩
  have hex : ∀ t ∈ Ioo a b, ∃ y, Vm t y - φ y = m t := fun t ht => (hmax t ht).1
  have hR : ∀ t ∈ Ioo a b, ∀ y, Vm t y - φ y = m t → ‖y‖ ^ 2 ≤ R ^ 2 := by
    intro t ht y hy
    have : ‖y‖ < R := by
      by_contra h
      have := hball t ht y (not_lt.mp h)
      linarith
    nlinarith [norm_nonneg y]
  have hgrad : ∀ t ∈ Ioo a b, ∀ y, Vm t y - φ y = m t →
      ‖gradient φ y‖ ^ 2 - 0 = 4 * ‖y‖ ^ 2 / (1 + 4 * t) ^ 2 := by
    intro t ht y hy
    refine norm_gradient_sq_of_extr hφ (hpos t ht) (Or.inr (Eventually.of_forall fun z => ?_))
    change Vm t z - φ z ≤ Vm t y - φ y
    rw [hy]
    exact hle t ht z
  -- Lipschitz bound
  have hlip : LipschitzOnWith (Real.toNNReal (4 * R ^ 2)) m (Ioo a b) := by
    have hone : ∀ s ∈ Ioo a b, ∀ t ∈ Ioo a b, m t - m s ≤ 4 * R ^ 2 * |t - s| := by
      intro s hs t ht
      obtain ⟨y, hy⟩ := hex t ht
      have h1 := hle s hs y
      have h2 := (abs_le.mp (Vm_sub_le y (hnn s hs) (hnn t ht))).2
      have h3 : 4 * ‖y‖ ^ 2 * |t - s| ≤ 4 * R ^ 2 * |t - s| := by
        have := hR t ht y hy
        have := abs_nonneg (t - s)
        nlinarith
      linarith
    refine LipschitzOnWith.of_dist_le_mul fun t ht s hs => ?_
    rw [Real.dist_eq, Real.dist_eq, Real.coe_toNNReal _ (by positivity), abs_le]
    constructor
    · have := hone t ht s hs
      rw [abs_sub_comm] at this
      linarith
    · exact hone s hs t ht
  have hS : ∀ t ∈ Ioo a b, DifferentiableAt ℝ m t → S t = -deriv m t := by
    intro t ht hdt
    obtain ⟨y, hy⟩ := hex t ht
    have hmin : IsLocalMin (fun s => m s - (Vm s y - φ y)) t := by
      filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
      simp only [hy, sub_self]
      linarith [hle s hs y]
    have hd0 := hmin.hasDerivAt_eq_zero
      (hdt.hasDerivAt.sub ((hasDerivAt_Vm_time y (hpos t ht)).sub_const (φ y)))
    have himg : (fun y => Hm (d := d) ((fun _ : ℝ => (0 : ℝ)) t) y (gradient φ y)) ''
        {y | Vm t y - φ y = m t} = {-deriv m t} := by
      refine Set.eq_singleton_iff_unique_mem.mpr ⟨⟨y, hy, ?_⟩, ?_⟩
      · simp only [Hm]
        rw [hgrad t ht y hy]
        rw [neg_div] at hd0
        linarith
      · rintro _ ⟨z, hz, rfl⟩
        have hmin' : IsLocalMin (fun s => m s - (Vm s z - φ z)) t := by
          filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
          simp only [show Vm t z - φ z = m t from hz, sub_self]
          linarith [hle s hs z]
        have hd0' := hmin'.hasDerivAt_eq_zero
          (hdt.hasDerivAt.sub ((hasDerivAt_Vm_time z (hpos t ht)).sub_const (φ z)))
        simp only [Hm]
        rw [hgrad t ht z hz]
        rw [neg_div] at hd0'
        linarith
    have := hglb t ht
    rw [himg] at this
    exact this.unique isGLB_singleton
  have hSb : ∀ t ∈ Ioo a b, |S t| ≤ 4 * R ^ 2 := by
    intro t ht
    obtain ⟨y, hy⟩ := hex t ht
    have hlow : 0 ≤ S t := (hglb t ht).2 fun _ ⟨z, _, hz⟩ => by
      rw [← hz]; simp only [Hm, sub_zero]; positivity
    have hup : S t ≤ 4 * ‖y‖ ^ 2 / (1 + 4 * t) ^ 2 := by
      have := (hglb t ht).1 ⟨y, hy, rfl⟩
      simp only [Hm] at this
      rwa [hgrad t ht y hy] at this
    have h1 : 1 ≤ (1 + 4 * t) ^ 2 := by nlinarith [hnn t ht]
    have h2 : 4 * ‖y‖ ^ 2 / (1 + 4 * t) ^ 2 ≤ 4 * R ^ 2 := by
      rw [div_le_iff₀ (by positivity)]
      nlinarith [hR t ht y hy, norm_nonneg y]
    rw [abs_of_nonneg hlow]
    linarith
  obtain ⟨h1, h2, h3⟩ := envelope_identity hlip hS hSb
  exact ⟨h1, h2, fun ψ hψ hψc hψs _ => (h3 ψ (hψ.of_le (by exact_mod_cast le_top)) hψc hψs).le⟩

/-- `V` satisfies the localised supersolution condition (mirror of Lions–Perthame) for
`F = |p|² − 0`. -/
theorem isSupersolution_Vm (T : ℝ) :
    IsTimeMeasurableHJSupersolution (fun t x p => Hm (d := d) ((fun _ : ℝ => (0 : ℝ)) t) x p) T
      Vm := by
  intro a b ha hab _ φ R m S hφ hmin hball hlub
  have hpos : ∀ t ∈ Ioo a b, 0 < 1 + 4 * t := fun t ht => by linarith [ht.1]
  have hnn : ∀ t ∈ Ioo a b, 0 ≤ t := fun t ht => by linarith [ht.1]
  have hge : ∀ t ∈ Ioo a b, ∀ z, m t ≤ Vm t z - φ z := fun t ht z =>
    (hmin t ht).2 ⟨z, rfl⟩
  have hex : ∀ t ∈ Ioo a b, ∃ y, Vm t y - φ y = m t := fun t ht => (hmin t ht).1
  have hR : ∀ t ∈ Ioo a b, ∀ y, Vm t y - φ y = m t → ‖y‖ ^ 2 ≤ R ^ 2 := by
    intro t ht y hy
    have := hball t ht y hy
    nlinarith [norm_nonneg y]
  have hgrad : ∀ t ∈ Ioo a b, ∀ y, Vm t y - φ y = m t →
      ‖gradient φ y‖ ^ 2 - 0 = 4 * ‖y‖ ^ 2 / (1 + 4 * t) ^ 2 := by
    intro t ht y hy
    refine norm_gradient_sq_of_extr hφ (hpos t ht) (Or.inl (Eventually.of_forall fun z => ?_))
    change Vm t y - φ y ≤ Vm t z - φ z
    rw [hy]
    exact hge t ht z
  have hlip : LipschitzOnWith (Real.toNNReal (4 * R ^ 2)) m (Ioo a b) := by
    have hone : ∀ s ∈ Ioo a b, ∀ t ∈ Ioo a b, m t - m s ≤ 4 * R ^ 2 * |t - s| := by
      intro s hs t ht
      obtain ⟨y, hy⟩ := hex s hs
      have h1 := hge t ht y
      have h2 := (abs_le.mp (Vm_sub_le y (hnn s hs) (hnn t ht))).2
      have h3 : 4 * ‖y‖ ^ 2 * |t - s| ≤ 4 * R ^ 2 * |t - s| := by
        have := hR s hs y hy
        have := abs_nonneg (t - s)
        nlinarith
      linarith
    refine LipschitzOnWith.of_dist_le_mul fun t ht s hs => ?_
    rw [Real.dist_eq, Real.dist_eq, Real.coe_toNNReal _ (by positivity), abs_le]
    constructor
    · have := hone t ht s hs
      rw [abs_sub_comm] at this
      linarith
    · exact hone s hs t ht
  have hS : ∀ t ∈ Ioo a b, DifferentiableAt ℝ m t → S t = -deriv m t := by
    intro t ht hdt
    obtain ⟨y, hy⟩ := hex t ht
    have himg : (fun y => Hm (d := d) ((fun _ : ℝ => (0 : ℝ)) t) y (gradient φ y)) ''
        {y | Vm t y - φ y = m t} = {-deriv m t} := by
      refine Set.eq_singleton_iff_unique_mem.mpr ⟨⟨y, hy, ?_⟩, ?_⟩
      · have hmax : IsLocalMax (fun s => m s - (Vm s y - φ y)) t := by
          filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
          simp only [hy, sub_self]
          linarith [hge s hs y]
        have hd0 := hmax.hasDerivAt_eq_zero
          (hdt.hasDerivAt.sub ((hasDerivAt_Vm_time y (hpos t ht)).sub_const (φ y)))
        simp only [Hm]
        rw [hgrad t ht y hy]
        rw [neg_div] at hd0
        linarith
      · rintro _ ⟨z, hz, rfl⟩
        have hmax' : IsLocalMax (fun s => m s - (Vm s z - φ z)) t := by
          filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
          simp only [show Vm t z - φ z = m t from hz, sub_self]
          linarith [hge s hs z]
        have hd0' := hmax'.hasDerivAt_eq_zero
          (hdt.hasDerivAt.sub ((hasDerivAt_Vm_time z (hpos t ht)).sub_const (φ z)))
        simp only [Hm]
        rw [hgrad t ht z hz]
        rw [neg_div] at hd0'
        linarith
    have := hlub t ht
    rw [himg] at this
    exact this.unique isLUB_singleton
  have hSb : ∀ t ∈ Ioo a b, |S t| ≤ 4 * R ^ 2 := by
    intro t ht
    obtain ⟨y, hy⟩ := hex t ht
    have h1 : 1 ≤ (1 + 4 * t) ^ 2 := by nlinarith [hnn t ht]
    have hlow : 0 ≤ S t := by
      have := (hlub t ht).1 ⟨y, hy, rfl⟩
      simp only [Hm] at this
      rw [hgrad t ht y hy] at this
      exact le_trans (by positivity) this
    have hup : S t ≤ 4 * R ^ 2 := (hlub t ht).2 fun _ ⟨z, hz, hx⟩ => by
      rw [← hx]
      simp only [Hm]
      rw [hgrad t ht z hz, div_le_iff₀ (by positivity)]
      nlinarith [hR t ht z hz, norm_nonneg z]
    rw [abs_of_nonneg hlow]
    exact hup
  obtain ⟨h1, h2, h3⟩ := envelope_identity hlip hS hSb
  exact ⟨h1, h2, fun ψ hψ hψc hψs _ => (h3 ψ (hψ.of_le (by exact_mod_cast le_top)) hψc hψs).ge⟩

/-- `(V, 0)` is a solution pair: `IsSolutionPair (|p|² − I) |x|² T V 0`. -/
theorem isSolutionPair_model (T : ℝ) :
    IsSolutionPair (Hm (d := d)) gm T Vm (fun _ => 0) := by
  refine ⟨locallyLipschitzOn_Vm T, isSubsolution_Vm T, isSupersolution_Vm T,
    fun x => by simp [Vm], fun t ht => ⟨fun x => ?_, ⟨0, by simp [Vm]⟩⟩,
    boundedVariationOn_zero _⟩
  have : 0 < 1 + 4 * t := by linarith [ht.1]
  unfold Vm
  positivity

/-- **Non-vacuity of `CalvezLam.thm5`**: all its hypotheses hold simultaneously
(`H = |p|² − I`, `g = |x|²`, `u = V = |x|²/(1 + 4t)`, `I ≡ 0`, any `T`). -/
theorem thm5_nonvacuous (T : ℝ) :
    ∃ (H : ℝ → 𝔼 → 𝔼 → ℝ) (g : 𝔼 → ℝ) (u : ℝ → 𝔼 → ℝ) (I : ℝ → ℝ),
    ContDiff ℝ 2 (fun z : ℝ × 𝔼 × 𝔼 => H z.1 z.2.1 z.2.2) ∧ SatisfiesH1 H ∧
      SatisfiesL1 (lagrangian H) ∧ SatisfiesL2 (lagrangian H) ∧
      SatisfiesL3 (lagrangian H) ∧ SatisfiesL4 (lagrangian H) ∧
      SatisfiesL5 (lagrangian H) ∧ SatisfiesG g ∧ IsSolutionPair H g T u I := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, hg⟩ := structural_model (d := d)
  exact ⟨Hm, gm, Vm, fun _ => 0, h0, h1, h2, h3, h4, h5, h6, hg, isSolutionPair_model T⟩

end CalvezLam.NonVacuity

/-! ### Theorem 2 applied to the model -/

namespace CalvezLam.NonVacuity

open ReactionDiffusionLib.Viscosity

variable {d : ℕ}

local notation "𝔼" => EuclideanSpace ℝ (Fin d)

/-- Non-vacuity, applied to `CalvezLam.thm2_v2`: for the model data and any `T > 0`, the
hypotheses of `thm2_v2` hold, there is a function satisfying every premise of the uniqueness
clause, and the uniqueness clause has content: every such `u` vanishes at `x = 0`. -/
theorem thm2_v2_nonvacuous (T : ℝ) (_hT : 0 < T) :
    (∃ u : ℝ → 𝔼 → ℝ,
      (∀ t ∈ Set.Ico 0 T, ∀ x, 0 ≤ u t x) ∧
      LocallyLipschitzOn (Set.Ico 0 T ×ˢ Set.univ) (fun z : ℝ × 𝔼 => u z.1 z.2) ∧
      IsTimeMeasurableHJSubsolution (fun t x p => Hm (d := d) ((fun _ => (0:ℝ)) t) x p) T u ∧
      IsTimeMeasurableHJSupersolution (fun t x p => Hm (d := d) ((fun _ => (0:ℝ)) t) x p) T u ∧
      (∀ x, u 0 x = gm x)) ∧
    ∀ u : ℝ → 𝔼 → ℝ,
      (∀ t ∈ Set.Ico 0 T, ∀ x, 0 ≤ u t x) →
      LocallyLipschitzOn (Set.Ico 0 T ×ˢ Set.univ) (fun z : ℝ × 𝔼 => u z.1 z.2) →
      IsTimeMeasurableHJSubsolution (fun t x p => Hm (d := d) ((fun _ => (0:ℝ)) t) x p) T u →
      IsTimeMeasurableHJSupersolution (fun t x p => Hm (d := d) ((fun _ => (0:ℝ)) t) x p) T u →
      (∀ x, u 0 x = gm x) → ∀ t ∈ Set.Ico 0 T, u t 0 = 0 := by
  obtain ⟨h0, h1, h2, h3, h4, h5, -, hg⟩ := structural_model (d := d)
  obtain ⟨⟨v, hvV, hvL, hvsub, hvsup, hv0⟩, huniq⟩ :=
    CalvezLam.thm2_v2 (Hm (d := d)) gm T (fun _ => 0) h0 h1 h2 h3 h4
      h5 hg (boundedVariationOn_zero _)
  refine ⟨⟨v, fun t ht x => ?_, hvL, hvsub, hvsup, hv0⟩, fun u hu0 hu hsub hsup hug t ht => ?_⟩
  · have := variationalSolution_model_nonneg (d := d) ht.1 x
    rw [hvV t ht x] at this
    exact_mod_cast this
  · have h := huniq u hu0 hu hsub hsup hug t ht 0
    rw [variationalSolution_model_zero t ht.1] at h
    exact_mod_cast h.symm

end CalvezLam.NonVacuity

end
