/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.BerestyckiFangForcedWaves.MaximalProfileExistence
public import ReactionDiffusionLib.BerestyckiFangForcedWaves.CausalKernelLeftHalfLine

/-!
# The continuum of forced profiles

For `0 < θ < Umax 0` there is a profile with `U 0 = θ`. Two applications of
`SubSuper.exists_minimal_maximal_of_kernel`.

* Stage 1 (`bf_half_exists`): the Dirichlet problem on `(−∞, 0]` with `U(0) = θ`, kernel
  `SubSuper.greenHalf 1 3`, boundary term `θ e^x`, barriers `0` and `Umax`. The solution `W` is
  `C²` on `(−∞, 0)`, continuous on `(−∞, 0]`, `0 ≤ W ≤ Umax`, `W(0) = θ`.
* Stage 2 (`exists_forcedProfile_apply_zero_eq`): continuation to the right. By identity (C),
  bounded solutions on a left half-line are the solutions of `U = causalConv (U (1 − g + U))` there
  (`eq_causalConv_of_ode`), and `u ↦ u (1 − g + u)` is nondecreasing for `u ≥ 0`. The operator
  `v ↦ causalConv (F̃(·, W on (−∞, 0], v on (0, ∞)))` is a kernel operator (kernel
  `causalKernelPos`, boundary term `causalConv (F̃(·, W) 1_{(−∞,0]})`), with barriers `0` and
  `Umax`. A fixed point equals `W` on `(−∞, 0]`, hence solves `U = causalConv (F̃(·, U))` on the
  line: it is a `C²` solution on the line, with no matching of derivatives at `0`.
* Positivity by uniqueness for the initial-value problem, the limit at `−∞` by
  `tendsto_atBot_of_le_forcedProfile`.
-/

public section
namespace ReactionDiffusionLib.ForcedWave

open Set Filter Topology MeasureTheory ODE.SubSuper

variable {a : ℝ} {g : ℝ → ℝ}

/-! ## Stage 1: the half-line `(−∞, 0]` -/

/-- The boundary term of the Dirichlet problem on `(−∞, 0]`. -/
@[expose] noncomputable def halfLineBoundary (θ x : ℝ) : ℝ :=
    if x ≤ 0 then θ * Real.exp (1 * x) else 0

private theorem bf_hHalf_measurable (θ : ℝ) : Measurable (halfLineBoundary θ) :=
  Measurable.ite measurableSet_Iic (measurable_const.mul (measurable_exp_mul 1)) measurable_const

/-- **The half-line problem**: a solution on `(−∞, 0)` with `W(0) = θ` and `0 ≤ W ≤ Umax`. -/
private theorem bf_half_exists (hg : IsEnvironment a g) (hgc : Continuous g) {Umax Umax' : ℝ → ℝ}
    (hmax : IsForcedProfile a g Umax Umax') (hmax1 : ∀ y, Umax y ≤ 1)
    (hfixmax : lineOp g Umax = Umax) {θ : ℝ} (hθ : 0 < θ) (hθ' : θ < Umax 0) :
    ∃ W W' : ℝ → ℝ, Continuous W ∧ W 0 = θ ∧ (∀ x, x ≤ 0 → 0 ≤ W x ∧ W x ≤ Umax x) ∧
      ∀ x, x < 0 → HasDerivAt W (W' x) x ∧
        HasDerivAt W' (-(2 * W' x) - W x * (g x - W x)) x := by
  have hgm := hg.mono.measurable
  have hUm : Measurable Umax := (IsForcedProfile.isForcedSol hmax).continuous.measurable
  have hU0 : ∀ y, 0 ≤ Umax y := fun y => (hmax.pos y).le
  have D := kernelData_halfLine hg (h := halfLineBoundary θ) (lo := fun _ => 0) (hi := Umax)
    (bf_hHalf_measurable θ) measurable_const hUm (fun _ => le_rfl) hmax1 hU0
  have hsub : (fun _ => (0 : ℝ)) ≤ kernelOp volume (greenHalf 1 3) (halfLineBoundary θ)
      (lineReaction g)
      (fun _ => 0) := by
    intro x
    have e : ∫ z, greenHalf 1 3 x z * lineReaction g z 0 = 0 := by
      have : ∀ z, greenHalf 1 3 x z * lineReaction g z 0 = 0 :=
          fun z => by unfold lineReaction; ring
      simp [this]
    change (0 : ℝ) ≤ halfLineBoundary θ x + ∫ z, greenHalf 1 3 x z * lineReaction g z 0
    rw [e, add_zero]
    unfold halfLineBoundary
    split_ifs
    · exact mul_nonneg hθ.le (Real.exp_pos _).le
    · exact le_rfl
  have hfU : Measurable fun z => lineReaction g z (Umax z) := measurable_lineReaction_comp hgm hUm
  have hbU : ∀ z, |lineReaction g z (Umax z)| ≤ 4 := fun z =>
      abs_lineReaction_le hg z (hU0 z) (hmax1 z)
  have hUline : ∀ x, Umax x = lineSol 1 3 (fun z => lineReaction g z (Umax z)) x := fun x => by
    have := congrFun hfixmax x
    rw [lineOp_apply, integral_greenLine_mul one_pos three_pos hfU hbU] at this
    exact this.symm
  have hsuper : kernelOp volume (greenHalf 1 3) (halfLineBoundary θ) (lineReaction g)
      Umax ≤ Umax := by
    intro x
    change halfLineBoundary θ x + ∫ z, greenHalf 1 3 x z * lineReaction g z (Umax z) ≤ Umax x
    by_cases hx : x ≤ 0
    · have e : halfLineBoundary θ x = θ * Real.exp
        (1 * x) := by unfold halfLineBoundary; rw [ite_eq_left hx]
      rw [e, integral_greenHalf_mul one_pos three_pos hfU hbU hx θ]
      unfold halfSol
      rw [← hUline 0, ← hUline x]
      have : (θ - Umax 0) * Real.exp (1 * x) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (by linarith) (Real.exp_pos _).le
      linarith
    · have e : halfLineBoundary θ x = 0 := by unfold halfLineBoundary; rw [ite_eq_right hx]
      have e2 : ∫ z, greenHalf 1 3 x z * lineReaction g z (Umax z) = 0 := by
        have : ∀ z, greenHalf 1 3 x z * lineReaction g z (Umax z) = 0 := fun z => by
          unfold greenHalf; rw [ite_eq_right hx, zero_mul]
        simp [this]
      rw [e, e2, add_zero]
      exact hU0 x
  obtain ⟨umin, u, -, hfix, -, hu, hlomin, hminmax, hhi, -⟩ :=
    exists_minimal_maximal_of_kernel D hsub hsuper
  have hu0 : ∀ x, 0 ≤ u x := fun x => (hlomin x).trans (hminmax x)
  have hu1 : ∀ x, u x ≤ 1 := fun x => (hhi x).trans (hmax1 x)
  have hfm : Measurable fun z => lineReaction g z (u z) := measurable_lineReaction_comp hgm hu
  have hfb : ∀ z, |lineReaction g z (u z)| ≤ 4 := fun z => abs_lineReaction_le hg z (hu0 z) (hu1 z)
  have key : ∀ W W' : ℝ → ℝ, (∀ x, x ≤ 0 → u x = W x) → Continuous W → W 0 = θ →
      (∀ x, ContinuousAt (fun z => lineReaction g z (u z)) x → HasDerivAt W (W' x) x ∧
        HasDerivAt W' (1 * 3 * W x - (3 - 1) * W' x - lineReaction g x (u x)) x) →
      ∃ W W' : ℝ → ℝ, Continuous W ∧ W 0 = θ ∧ (∀ x, x ≤ 0 → 0 ≤ W x ∧ W x ≤ Umax x) ∧
        ∀ x, x < 0 → HasDerivAt W (W' x) x ∧
          HasDerivAt W' (-(2 * W' x) - W x * (g x - W x)) x := by
    intro W W' hW hWc hW0 hWd
    refine ⟨W, W', hWc, hW0, fun x hx => ?_, fun x hx => ?_⟩
    · rw [← hW x hx]; exact ⟨hu0 x, hhi x⟩
    · have hca : ContinuousAt (fun z => lineReaction g z (u z)) x := by
        have hc1 : Continuous fun z => lineReaction g z (W z) := by
          change Continuous fun z => 3 * W z + W z * (g z - W z)
          exact (continuous_const.mul hWc).add (hWc.mul (hgc.sub hWc))
        refine hc1.continuousAt.congr ?_
        filter_upwards [Iio_mem_nhds hx] with z hz
        rw [hW z hz.le]
      obtain ⟨d1, d2⟩ := hWd x hca
      refine ⟨d1, ?_⟩
      convert d2 using 1
      rw [hW x hx.le]
      unfold lineReaction; ring
  obtain ⟨hW, hWc, hW0, hWd⟩ := greenHalf_fixedPoint (M := 4) (θ := θ) one_pos three_pos
    (F := lineReaction g) (u := u) hfm hfb (fun x hx => by
      have := congrFun hfix x
      unfold kernelOp halfLineBoundary at this
      rw [ite_eq_left hx] at this
      exact this.symm)
  exact key _ _ hW hWc hW0 hWd

/-! ## Stage 2: continuation to the right -/

/-- The nonlinearity of identity (C): `F̃(z, u) = u (1 − g(z) + u)`, nondecreasing in `u ≥ 0`. -/
@[expose] noncomputable def causalReaction (g : ℝ → ℝ) (z u : ℝ) : ℝ := u * (1 - g z + u)

/-- The causal kernel restricted to sources `z > 0`. -/
@[expose] noncomputable def causalKernelPos (x z : ℝ) : ℝ := if 0 < z then causalKernel x z else 0

/-- `W` on `(−∞, 0]`, `v` on `(0, ∞)`. -/
@[expose] noncomputable def halfLineGlue (W v : ℝ → ℝ) (z : ℝ) : ℝ := if z ≤ 0 then W z else v z

/-- The source term of the half-line solution: `F̃(z, W(z))` for `z ≤ 0`, `0` for `z > 0`. -/
@[expose] noncomputable def halfLineSource (g W : ℝ → ℝ) (z : ℝ) : ℝ :=
    if z ≤ 0 then causalReaction g z (W z) else 0

private theorem bf_Fc_measurable (hg : Measurable g) : Measurable
    (Function.uncurry (causalReaction g)) := by
  have e : Function.uncurry (causalReaction g) = fun p : ℝ × ℝ => p.2 * (1 - g p.1 + p.2) := by
    funext p; rfl
  rw [e]
  exact measurable_snd.mul ((measurable_const.sub (hg.comp measurable_fst)).add measurable_snd)

private theorem bf_Fc_comp_measurable (hg : Measurable g) {u : ℝ → ℝ} (hu : Measurable u) :
    Measurable fun z => causalReaction g z (u z) :=
  (bf_Fc_measurable hg).comp (measurable_id.prodMk hu)

private theorem bf_Fc_mono (hg : IsEnvironment a g) (z : ℝ) {u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ v) :
    causalReaction g z u ≤ causalReaction g z v := by
  have := IsEnvironment.le_one hg z
  have h := mul_nonneg (sub_nonneg.2 huv) (by linarith : (0 : ℝ) ≤ 1 - g z + u + v)
  unfold causalReaction
  nlinarith [h]

private theorem bf_Fc_continuous (g : ℝ → ℝ) (z : ℝ) : Continuous (causalReaction g z) := by
  change Continuous fun u => u * (1 - g z + u)
  fun_prop

private theorem bf_Fc_bounds (hg : IsEnvironment a g) (z : ℝ) {u : ℝ} (hu : 0 ≤ u) (hu1 : u ≤ 1) :
    0 ≤ causalReaction g z u ∧ causalReaction g z u ≤ 2 := by
  have h0 := IsEnvironment.nonneg hg z
  have h1 := IsEnvironment.le_one hg z
  unfold causalReaction
  constructor
  · exact mul_nonneg hu (by linarith)
  · have := mul_le_mul hu1 (by linarith : 1 - g z + u ≤ 2) (by linarith) (by norm_num)
    linarith

private theorem bf_Fc_abs_le (hg : IsEnvironment a g) (z : ℝ) {u : ℝ} (hu : 0 ≤ u) (hu1 : u ≤ 1) :
    |causalReaction g z u| ≤ 2 := by
  have := bf_Fc_bounds hg z hu hu1
  rw [abs_le]; constructor <;> linarith

private theorem bf_measurable_K2 : Measurable (Function.uncurry causalKernelPos) := by
  have e : Function.uncurry causalKernelPos = fun p : ℝ × ℝ =>
      if 0 < p.2 then Function.uncurry causalKernel p else 0 := by
    funext p; rfl
  rw [e]
  exact Measurable.ite (measurableSet_lt measurable_const measurable_snd) measurable_causalKernel
    measurable_const

private theorem bf_K2_nonneg (x z : ℝ) : 0 ≤ causalKernelPos x z := by
  unfold causalKernelPos
  split_ifs
  · exact causalKernel_nonneg x z
  · exact le_rfl

private theorem bf_integrable_K2 (x : ℝ) : Integrable (causalKernelPos x) := by
  have hm : Measurable (causalKernelPos x) :=
      bf_measurable_K2.comp (measurable_const.prodMk measurable_id)
  refine Integrable.mono' (integrable_causalKernel x) hm.aestronglyMeasurable
      (ae_of_all _ fun z => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (bf_K2_nonneg x z)]
  unfold causalKernelPos
  split_ifs
  · exact le_rfl
  · exact causalKernel_nonneg x z

/-- `KernelData` for the continuation problem, barriers `0` and `hi ≤ 1`. -/
private theorem bf_kernelData_K2 (hg : IsEnvironment a g) {h hi : ℝ → ℝ} (hh : Measurable h)
    (hhi : Measurable hi) (h0 : ∀ z, 0 ≤ hi z) (h1 : ∀ z, hi z ≤ 1) :
    KernelData volume causalKernelPos h (causalReaction g) (fun _ => 0) hi where
  measurable_G := bf_measurable_K2
  nonneg_G := bf_K2_nonneg
  integrable_G := bf_integrable_K2
  measurable_h := hh
  measurable_F := bf_Fc_measurable hg.mono.measurable
  mono_F := fun z _ _ hu huv _ => bf_Fc_mono hg z hu huv
  continuousOn_F := fun z => (bf_Fc_continuous g z).continuousOn
  bound_F := ⟨2, fun z _ hu hv => bf_Fc_abs_le hg z hu (hv.trans (h1 z))⟩
  measurable_lo := measurable_const
  measurable_hi := hhi
  le := h0

/-- **Bounded solutions are fixed points of the causal operator** (identity (C)). -/
private theorem bf_sol_repr (hg : IsEnvironment a g) (hgc : Continuous g) {U U' : ℝ → ℝ}
    (h : IsForcedSol g U U') (h0 : ∀ y, 0 ≤ U y) (h1 : ∀ y, U y ≤ 1) (x : ℝ) :
    U x = causalConv (fun z => causalReaction g z (U z)) x := by
  have hc : Continuous fun z => causalReaction g z (U z) := by
    change Continuous fun z => U z * (1 - g z + U z)
    exact h.continuous.mul ((continuous_const.sub hgc).add h.continuous)
  refine eq_causalConv_of_ode (M := 2) (C := 1) (b := x + 1) (U' := U')
    (bf_Fc_comp_measurable hg.mono.measurable h.continuous.measurable)
    (fun z => bf_Fc_abs_le hg z (h0 z) (h1 z)) (fun y _ => hc.continuousAt)
    (fun y _ => by rw [abs_of_nonneg (h0 y)]; exact h1 y) (fun y _ => h.hasDerivAt y)
    (fun y _ => ?_) x (by linarith)
  convert h.hasDerivAt_deriv hgc y using 1
  simp only [causalReaction]
  ring

/-- **The continuum** (fifth clause of `forcedProfile_orderedContinuum`). -/
theorem exists_forcedProfile_apply_zero_eq (hg : IsEnvironment a g) (hgc : Continuous g)
    {Umax Umax' : ℝ → ℝ}
    (hmax : IsForcedProfile a g Umax Umax') (hmax1 : ∀ y, Umax y ≤ 1)
    (hfixmax : lineOp g Umax = Umax) {θ : ℝ} (hθ : 0 < θ) (hθ' : θ < Umax 0) :
    ∃ U U' : ℝ → ℝ, IsForcedProfile a g U U' ∧ U 0 = θ := by
  obtain ⟨W, W', hWc, hW0, hWb, hWd⟩ := bf_half_exists hg hgc hmax hmax1 hfixmax hθ hθ'
  have hgm := hg.mono.measurable
  have smax := IsForcedProfile.isForcedSol hmax
  have hUc : Continuous Umax := smax.continuous
  have hU0 : ∀ y, 0 ≤ Umax y := fun y => (hmax.pos y).le
  -- the source term of `W`
  have hfLm : Measurable (halfLineSource g W) :=
    Measurable.ite measurableSet_Iic (bf_Fc_comp_measurable hgm hWc.measurable) measurable_const
  have hfL0 : ∀ z, 0 ≤ halfLineSource g W z ∧ halfLineSource g W z ≤ 2 := by
    intro z
    unfold halfLineSource
    split_ifs with hz
    · exact bf_Fc_bounds hg z (hWb z hz).1 ((hWb z hz).2.trans (hmax1 z))
    · exact ⟨le_rfl, by norm_num⟩
  have hfLb : ∀ z, |halfLineSource g W z| ≤ 2 := fun z => by
    rw [abs_of_nonneg (hfL0 z).1]; exact (hfL0 z).2
  -- representation of `W` on `(−∞, 0]`
  have hWrep : ∀ x, x ≤ 0 → W x = causalConv (halfLineSource g W) x := by
    have h1 : ∀ x, x < 0 → W x = causalConv (halfLineSource g W) x := by
      refine eq_causalConv_of_ode (M := 2) (C := 1) (b := 0) (U' := W') hfLm hfLb (fun x hx => ?_)
        (fun x hx => ?_) (fun x hx => (hWd x hx).1) (fun x hx => ?_)
      · have hc1 : Continuous fun z => causalReaction g z (W z) := by
          change Continuous fun z => W z * (1 - g z + W z)
          exact hWc.mul ((continuous_const.sub hgc).add hWc)
        refine hc1.continuousAt.congr ?_
        filter_upwards [Iio_mem_nhds hx] with z hz
        unfold halfLineSource
        rw [ite_eq_left hz.le]
      · rw [abs_of_nonneg (hWb x hx.le).1]
        exact (hWb x hx.le).2.trans (hmax1 x)
      · convert (hWd x hx).2 using 1
        unfold halfLineSource
        rw [ite_eq_left hx.le]
        unfold causalReaction
        ring
    intro x hx
    rcases hx.lt_or_eq with h | h
    · exact h1 x h
    · have hcl : (0 : ℝ) ∈ closure (Iio (0 : ℝ)) := by rw [closure_Iio]; exact mem_Iic.2 le_rfl
      have := closure_minimal (s := Iio (0 : ℝ))
          (t := {x | W x = causalConv (halfLineSource g W) x})
        (fun y hy => h1 y hy) (isClosed_eq hWc (continuous_causalConv hfLm hfLb)) hcl
      rw [h]; exact this
  -- the continuation operator
  have D := bf_kernelData_K2 hg (h := causalConv (halfLineSource g W)) (hi := Umax)
    (continuous_causalConv hfLm hfLb).measurable hUc.measurable hU0 hmax1
  have hglue : ∀ v : ℝ → ℝ, (∀ z, 0 ≤ v z) → (∀ z, v z ≤ Umax z) →
      ∀ z, 0 ≤ halfLineGlue W v z ∧ halfLineGlue W v z ≤ Umax z := by
    intro v hv0 hvU z
    unfold halfLineGlue
    split_ifs with hz
    · exact hWb z hz
    · exact ⟨hv0 z, hvU z⟩
  have hgluem : ∀ v : ℝ → ℝ, Measurable v → Measurable (halfLineGlue W v) := fun v hv =>
    Measurable.ite measurableSet_Iic hWc.measurable hv
  have hT2 : ∀ v : ℝ → ℝ, Measurable v → (∀ z, 0 ≤ v z) → (∀ z, v z ≤ Umax z) → ∀ x,
      kernelOp volume causalKernelPos (causalConv (halfLineSource g W)) (causalReaction g) v x =
        ∫ z, causalKernel x z * causalReaction g z (halfLineGlue W v z) := by
    intro v hv hv0 hvU x
    have e1 := integral_causalKernel_mul hfLm hfLb x
    have e2 := integral_add (integrable_causalKernel_mul hfLm hfLb x)
      (D.integrable_integrand hv hv0 hvU x)
    change causalConv (halfLineSource g W) x + ∫ z, causalKernelPos x z *
        causalReaction g z (v z) = _
    rw [← e1, ← e2]
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    simp only
    unfold causalKernelPos halfLineGlue halfLineSource
    by_cases hz : z ≤ 0
    · rw [ite_eq_left hz, ite_eq_left hz, ite_eq_right (not_lt.2 hz)]; ring
    · rw [ite_eq_right hz, ite_eq_right hz, ite_eq_left (not_le.1 hz)]; ring
  have hsub : (fun _ => (0 : ℝ)) ≤ kernelOp volume causalKernelPos (causalConv (halfLineSource g W))
      (causalReaction g)
      (fun _ => 0) := by
    intro x
    rw [hT2 (fun _ => 0) measurable_const (fun _ => le_rfl) hU0 x]
    refine integral_nonneg fun z => mul_nonneg (causalKernel_nonneg x z) ?_
    have := hglue (fun _ => 0) (fun _ => le_rfl) hU0 z
    exact (bf_Fc_bounds hg z this.1 (this.2.trans (hmax1 z))).1
  have hintg : ∀ v : ℝ → ℝ, Measurable v → (∀ z, 0 ≤ v z) → (∀ z, v z ≤ Umax z) → ∀ x,
      Integrable fun z => causalKernel x z * causalReaction g z (halfLineGlue W v z) :=
          fun v hv hv0 hvU x =>
    integrable_causalKernel_mul (M := 2) (bf_Fc_comp_measurable hgm (hgluem v hv))
      (fun z => bf_Fc_abs_le hg z (hglue v hv0 hvU z).1 ((hglue v hv0 hvU z).2.trans (hmax1 z))) x
  have hsuper : kernelOp volume causalKernelPos (causalConv (halfLineSource g W)) (causalReaction g)
      Umax ≤ Umax := by
    intro x
    rw [hT2 Umax hUc.measurable hU0 (fun _ => le_rfl) x]
    have e : Umax x = ∫ z, causalKernel x z * causalReaction g z (Umax z) := by
      rw [integral_causalKernel_mul (M := 2) (bf_Fc_comp_measurable hgm hUc.measurable)
        (fun z => bf_Fc_abs_le hg z (hU0 z) (hmax1 z)) x]
      exact bf_sol_repr hg hgc smax hU0 hmax1 x
    rw [e]
    refine integral_mono (hintg Umax hUc.measurable hU0 (fun _ => le_rfl) x)
      (integrable_causalKernel_mul (M := 2) (bf_Fc_comp_measurable hgm hUc.measurable)
        (fun z => bf_Fc_abs_le hg z (hU0 z) (hmax1 z)) x) (fun z => ?_)
    have := hglue Umax hU0 (fun _ => le_rfl) z
    exact mul_le_mul_of_nonneg_left (bf_Fc_mono hg z this.1 this.2) (causalKernel_nonneg x z)
  obtain ⟨vmin, v, -, hfix, -, hv, hlomin, hminmax, hvU, -⟩ :=
    exists_minimal_maximal_of_kernel D hsub hsuper
  have hv0 : ∀ z, 0 ≤ v z := fun z => (hlomin z).trans (hminmax z)
  have hv1 : ∀ z, v z ≤ 1 := fun z => (hvU z).trans (hmax1 z)
  have hveq : ∀ x, v x = ∫ z, causalKernel x z *
      causalReaction g z (halfLineGlue W v z) := fun x => by
    rw [← hT2 v hv hv0 hvU x, hfix]
  -- the fixed point is `W` on `(−∞, 0]`
  have hvW : ∀ x, x ≤ 0 → v x = W x := by
    intro x hx
    rw [hveq x, hWrep x hx, ← integral_causalKernel_mul hfLm hfLb x]
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    simp only
    by_cases hz : z ≤ 0
    · unfold halfLineGlue halfLineSource
      rw [ite_eq_left hz, ite_eq_left hz]
    · rw [causalKernel_of_lt (lt_of_le_of_lt hx (not_le.1 hz)), zero_mul, zero_mul]
  have hgl : halfLineGlue W v = v := by
    funext z
    unfold halfLineGlue
    split_ifs with hz
    · exact (hvW z hz).symm
    · rfl
  rw [hgl] at hveq
  have hfm : Measurable fun z => causalReaction g z (v z) := bf_Fc_comp_measurable hgm hv
  have hfb : ∀ z, |causalReaction g z (v z)| ≤ 2 := fun z => bf_Fc_abs_le hg z (hv0 z) (hv1 z)
  have hvc : v = causalConv (fun z => causalReaction g z (v z)) := by
    funext x
    rw [hveq x, integral_causalKernel_mul hfm hfb x]
  have hvcont : Continuous v := by
    rw [hvc]; exact continuous_causalConv hfm hfb
  have hfc : Continuous fun z => causalReaction g z (v z) := by
    change Continuous fun z => v z * (1 - g z + v z)
    exact hvcont.mul ((continuous_const.sub hgc).add hvcont)
  have hd : ∀ x,
      HasDerivAt v (causalConvDeriv (fun z => causalReaction g z (v z)) x) x := fun x => by
    have := hasDerivAt_causalConv hfm hfb (hfc.continuousAt (x := x))
    rwa [← hvc] at this
  have hd' : ∀ x, HasDerivAt (causalConvDeriv (fun z => causalReaction g z (v z)))
      (-(2 * causalConvDeriv (fun z => causalReaction g z (v z)) x) - v x * (g x - v x))
          x := fun x => by
    have := hasDerivAt_causalConvDeriv hfm hfb (hfc.continuousAt (x := x))
    rw [← hvc] at this
    convert this using 1
    simp only [causalReaction]
    ring
  have sol := isForcedSol_of_hasDerivAt hgc hd hd'
  have hvθ : v 0 = θ := by rw [hvW 0 le_rfl, hW0]
  have hpos : ∀ y, 0 < v y := by
    intro y
    rcases (hv0 y).lt_or_eq with h | h
    · exact h
    · exfalso
      have h00 : (0 : ℝ) = v 0 :=
        (IsForcedSol.eq_of_le hg (isForcedSol_zero g) sol (C := 1) (fun y => by simp)
          (fun y => by rw [abs_of_nonneg (hv0 y)]; exact hv1 y) (fun y => hv0 y) (y₀ := y) h 0).1
      linarith
  exact ⟨v, _, ⟨sol.hasDerivAt, sol.continuous_deriv, sol.deriv_eq_integral, hpos, ⟨1, hv1⟩,
    tendsto_atBot_of_le_forcedProfile hg hgc hmax sol hv0 hvU (y₀ := 0)
        (by rw [hvθ]; exact hθ)⟩, hvθ⟩

end ReactionDiffusionLib.ForcedWave
