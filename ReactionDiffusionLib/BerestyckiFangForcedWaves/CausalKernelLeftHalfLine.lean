/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.Foundations.LinearODETools.SubSuperGreenKernelLine

/-!
# The causal kernel of `(d/dx + 1)²`

Identity (C): `V = e^x U` satisfies `V'' = e^x (U'' + 2U' + U)`. Hence a bounded
solution of `U'' + 2U' + U = f` on a left half-line is
`U(x) = ∫_{−∞}^x (x − z) e^{−(x−z)} f(z) dz`.

* `causalKernel x z = (x − z) e^{−(x−z)}` for `z ≤ x`, `0` otherwise: nonnegative, measurable,
  integrable in `z`.
* `causalConv f x = ∫ causalKernel x z f(z) dz` in closed form (`integral_causalKernel_mul`), its
  derivative `causalConvDeriv`, the equation `U'' + 2U' + U = f` at continuity points of `f`
  (`hasDerivAt_causalConv`, `hasDerivAt_causalConvDeriv`), the bound `|causalConv f| ≤ 4 sup |f|`.
* `eq_causalConv_of_ode`: a bounded solution of `U'' + 2U' + U = f` on `(−∞, b)` equals
  `causalConv f` there (the homogeneous solutions `e^{−x}`, `x e^{−x}` are unbounded at `−∞`).
-/

public section
namespace ReactionDiffusionLib.ForcedWave

open Set Filter Topology MeasureTheory

/-- The kernel of `(d/dx + 1)²` with zero data at `−∞`. -/
@[expose] noncomputable def causalKernel (x z : ℝ) : ℝ := if z ≤ x then (x - z) * Real.exp
    (-(x - z)) else 0

/-- `causalConv f x = ∫_{−∞}^x (x − z) e^{−(x−z)} f(z) dz` in closed form. -/
@[expose] noncomputable def causalConv (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  Real.exp (-x) * (x * (∫ z in Iic x, Real.exp z * f z) - ∫ z in Iic x, z * (Real.exp z * f z))

/-- The derivative of `causalConv f`. -/
@[expose] noncomputable def causalConvDeriv (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  Real.exp (-x) * (∫ z in Iic x, Real.exp z * f z) - causalConv f x

theorem causalKernel_nonneg (x z : ℝ) : 0 ≤ causalKernel x z := by
  unfold causalKernel
  split_ifs with h
  · exact mul_nonneg (by linarith) (Real.exp_pos _).le
  · exact le_rfl

theorem measurable_causalKernel : Measurable (Function.uncurry causalKernel) := by
  have e : Function.uncurry causalKernel = fun p : ℝ × ℝ =>
      if p.2 ≤ p.1 then (p.1 - p.2) * Real.exp (-(p.1 - p.2)) else 0 := by
    funext p; rfl
  rw [e]
  refine Measurable.ite (measurableSet_le measurable_snd measurable_fst) ?_ measurable_const
  exact (measurable_fst.sub measurable_snd).mul
    (Real.measurable_exp.comp (measurable_fst.sub measurable_snd).neg)

/-- `t e^{−t} ≤ 2 e^{−t/2}`. -/
private theorem bf_mul_exp_neg_le (t : ℝ) : t * Real.exp (-t) ≤ 2 * Real.exp (-t / 2) := by
  have h1 := Real.add_one_le_exp (t / 2)
  have h2 : Real.exp (t / 2) * Real.exp (-t) = Real.exp (-t / 2) := by
    rw [← Real.exp_add]; congr 1; ring
  have h3 : t * Real.exp (-t) ≤ 2 * Real.exp (t / 2) * Real.exp (-t) :=
    mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le
  calc t * Real.exp (-t) ≤ 2 * Real.exp (t / 2) * Real.exp (-t) := h3
    _ = 2 * Real.exp (-t / 2) := by rw [mul_assoc, h2]

private theorem bf_K_le {x z : ℝ} (h : z ≤ x) :
    causalKernel x z ≤ 2 * Real.exp (-x / 2) * Real.exp (1 / 2 * z) := by
  unfold causalKernel
  rw [ite_eq_left h]
  have h1 := bf_mul_exp_neg_le (x - z)
  have h2 : Real.exp (-(x - z) / 2) = Real.exp (-x / 2) * Real.exp (1 / 2 * z) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [h2] at h1
  linarith

theorem causalKernel_of_lt {x z : ℝ} (h : x < z) : causalKernel x z = 0 := by
  unfold causalKernel; rw [ite_eq_right (not_le.2 h)]

private theorem bf_measurable_K_left (x : ℝ) : Measurable (causalKernel x) :=
  measurable_causalKernel.comp (measurable_const.prodMk measurable_id)

theorem integrable_causalKernel (x : ℝ) : Integrable (causalKernel x) := by
  have h1 : IntegrableOn (causalKernel x) (Iic x) := by
    refine Integrable.mono'
      (Integrable.const_mul (integrableOn_exp_mul_Iic (by norm_num : (0 : ℝ) < 1 / 2) x)
        (2 * Real.exp (-x / 2)))
      (bf_measurable_K_left x).aestronglyMeasurable
      ((ae_restrict_iff' measurableSet_Iic).2 (ae_of_all _ fun z hz => ?_))
    rw [Real.norm_eq_abs, abs_of_nonneg (causalKernel_nonneg x z)]
    exact bf_K_le hz
  have h2 : IntegrableOn (causalKernel x) (Ioi x) :=
    IntegrableOn.congr_fun (integrableOn_zero : IntegrableOn (fun _ => (0 : ℝ)) (Ioi x) volume)
      (fun z hz => (causalKernel_of_lt hz).symm) measurableSet_Ioi
  have := integrableOn_union.2 ⟨h1, h2⟩
  rwa [Iic_union_Ioi, integrableOn_univ] at this

/-- `∫ causalKernel x z dz ≤ 4`. -/
private theorem bf_integral_K_le (x : ℝ) : ∫ z, causalKernel x z ≤ 4 := by
  have h0 : ∫ z, causalKernel x z = ∫ z in Iic x, causalKernel x z := by
    rw [← integral_add_compl (measurableSet_Iic (a := x)) (integrable_causalKernel x), compl_Iic]
    have : ∫ z in Ioi x, causalKernel x z = 0 := by
      rw [setIntegral_congr_fun measurableSet_Ioi (fun z hz => causalKernel_of_lt hz)]
      simp
    rw [this, add_zero]
  rw [h0]
  have h1 : ∫ z in Iic x, causalKernel x z ≤
      ∫ z in Iic x, 2 * Real.exp (-x / 2) * Real.exp (1 / 2 * z) := by
    refine setIntegral_mono_on (integrable_causalKernel x).integrableOn
      (Integrable.const_mul (integrableOn_exp_mul_Iic (by norm_num : (0 : ℝ) < 1 / 2) x) _)
      measurableSet_Iic (fun z hz => bf_K_le hz)
  have h2 : ∫ z in Iic x, 2 * Real.exp (-x / 2) * Real.exp (1 / 2 * z) = 4 := by
    rw [integral_const_mul, integral_exp_mul_Iic (by norm_num : (0 : ℝ) < 1 / 2)]
    have h3 : Real.exp (-x / 2) * Real.exp (1 / 2 * x) = 1 := by
      rw [← Real.exp_add, show -x / 2 + 1 / 2 * x = 0 by ring, Real.exp_zero]
    linear_combination 4 * h3
  linarith

section Bounded

variable {f : ℝ → ℝ} {M : ℝ}

theorem integrable_causalKernel_mul (hf : Measurable f) (hb : ∀ z, |f z| ≤ M) (x : ℝ) :
    Integrable (fun z => causalKernel x z * f z) := by
  refine Integrable.mono' ((integrable_causalKernel x).mul_const M)
    ((bf_measurable_K_left x).mul hf).aestronglyMeasurable (ae_of_all _ fun z => ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (causalKernel_nonneg x z)]
  exact mul_le_mul_of_nonneg_left (hb z) (causalKernel_nonneg x z)

private theorem bf_integrableOn_exp_mul (hf : Measurable f) (hb : ∀ z, |f z| ≤ M) (c : ℝ) :
    IntegrableOn (fun z => Real.exp z * f z) (Iic c) := by
  refine Integrable.mono' (Integrable.mul_const (integrableOn_exp_Iic c) M)
    (Real.measurable_exp.mul hf).aestronglyMeasurable (ae_of_all _ fun z => ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
  exact mul_le_mul_of_nonneg_left (hb z) (Real.exp_pos _).le

private theorem bf_integrableOn_mul_exp_mul (hf : Measurable f) (hb : ∀ z, |f z| ≤ M) (c : ℝ) :
    IntegrableOn (fun z => z * (Real.exp z * f z)) (Iic c) := by
  have h1 : IntegrableOn (fun z => c * (Real.exp z * f z) - Real.exp c * (causalKernel c z * f z))
      (Iic c) :=
    (Integrable.const_mul (bf_integrableOn_exp_mul hf hb c) c).sub
      (Integrable.const_mul (integrable_causalKernel_mul hf hb c).integrableOn (Real.exp c))
  refine h1.congr_fun (fun z hz => ?_) measurableSet_Iic
  have hz' : z ≤ c := hz
  change c * (Real.exp z * f z) - Real.exp c * (causalKernel c z * f z) = z * (Real.exp z * f z)
  unfold causalKernel
  rw [ite_eq_left hz']
  have h2 : Real.exp c * Real.exp (-(c - z)) = Real.exp z := by
    rw [← Real.exp_add]; congr 1; ring
  linear_combination (-(c - z) * f z) * h2

/-- **The causal kernel operator in closed form.** -/
theorem integral_causalKernel_mul (hf : Measurable f) (hb : ∀ z, |f z| ≤ M) (x : ℝ) :
    ∫ z, causalKernel x z * f z = causalConv f x := by
  rw [← integral_add_compl (measurableSet_Iic (a := x))
      (integrable_causalKernel_mul hf hb x), compl_Iic]
  have h2 : ∫ z in Ioi x, causalKernel x z * f z = 0 := by
    have e : EqOn (fun z => causalKernel x z * f z) (fun _ => (0 : ℝ)) (Ioi x) := by
      intro z hz
      change causalKernel x z * f z = 0
      rw [causalKernel_of_lt hz, zero_mul]
    rw [setIntegral_congr_fun measurableSet_Ioi e, integral_zero]
  have h1 : ∫ z in Iic x, causalKernel x z * f z = causalConv f x := by
    have e : EqOn (fun z => causalKernel x z * f z)
        (fun z => Real.exp (-x) * (x * (Real.exp z * f z) - z * (Real.exp z * f z))) (Iic x) := by
      intro z hz
      have hz' : z ≤ x := hz
      change causalKernel x z * f z =
        Real.exp (-x) * (x * (Real.exp z * f z) - z * (Real.exp z * f z))
      unfold causalKernel
      rw [ite_eq_left hz', show -(x - z) = -x + z by ring, Real.exp_add]
      ring
    rw [setIntegral_congr_fun measurableSet_Iic e, integral_const_mul,
      integral_sub (Integrable.const_mul (bf_integrableOn_exp_mul hf hb x) x)
        (bf_integrableOn_mul_exp_mul hf hb x), integral_const_mul]
    rfl
  rw [h1, h2, add_zero]

/-- `|causalConv f| ≤ 4 sup |f|`. -/
private theorem bf_caus_abs_le (hf : Measurable f) (hb : ∀ z, |f z| ≤ M) (x : ℝ) :
    |causalConv f x| ≤ 4 * M := by
  have hM : 0 ≤ M := (abs_nonneg _).trans (hb 0)
  rw [← integral_causalKernel_mul hf hb x]
  have h1 : ‖∫ z, causalKernel x z * f z‖ ≤ ∫ z, causalKernel x z * M :=
    norm_integral_le_of_norm_le ((integrable_causalKernel x).mul_const M) (ae_of_all _ fun z => by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (causalKernel_nonneg x z)]
      exact mul_le_mul_of_nonneg_left (hb z) (causalKernel_nonneg x z))
  rw [Real.norm_eq_abs, integral_mul_const] at h1
  have h2 := bf_integral_K_le x
  nlinarith

theorem continuous_causalConv (hf : Measurable f) (hb : ∀ z, |f z| ≤ M) :
    Continuous (causalConv f) :=
  (Real.continuous_exp.comp continuous_neg).mul
    ((continuous_id.mul
      (ODE.SubSuper.continuous_integral_Iic (bf_integrableOn_exp_mul hf hb))).sub
      (ODE.SubSuper.continuous_integral_Iic (bf_integrableOn_mul_exp_mul hf hb)))

theorem bf_causDeriv_continuous (hf : Measurable f) (hb : ∀ z, |f z| ≤ M) :
    Continuous (causalConvDeriv f) :=
  ((Real.continuous_exp.comp continuous_neg).mul
    (ODE.SubSuper.continuous_integral_Iic (bf_integrableOn_exp_mul hf hb))).sub
      (continuous_causalConv hf hb)

private theorem bf_hasDerivAt_exp_neg (x : ℝ) :
    HasDerivAt (fun u : ℝ => Real.exp (-u)) (-Real.exp (-x)) x := by
  have := (hasDerivAt_neg x).exp
  simpa using this

/-- `(causalConv f)' = causalConvDeriv f` at continuity points of `f`. -/
theorem hasDerivAt_causalConv (hf : Measurable f) (hb : ∀ z, |f z| ≤ M) {x : ℝ}
    (hc : ContinuousAt f x) : HasDerivAt (causalConv f) (causalConvDeriv f x) x := by
  have h0 : HasDerivAt (fun u => ∫ z in Iic u, Real.exp z * f z) (Real.exp x * f x) x :=
    ODE.SubSuper.hasDerivAt_integral_Iic (bf_integrableOn_exp_mul hf hb)
      (Real.measurable_exp.mul hf) (Real.continuous_exp.continuousAt.mul hc)
  have h1 : HasDerivAt (fun u => ∫ z in Iic u, z * (Real.exp z * f z))
      (x * (Real.exp x * f x)) x :=
    ODE.SubSuper.hasDerivAt_integral_Iic (bf_integrableOn_mul_exp_mul hf hb)
      (measurable_id.mul (Real.measurable_exp.mul hf))
      (continuousAt_id.mul (Real.continuous_exp.continuousAt.mul hc))
  have h : HasDerivAt (causalConv f)
      (-Real.exp (-x) * (x * (∫ z in Iic x, Real.exp z * f z) -
          ∫ z in Iic x, z * (Real.exp z * f z)) +
        Real.exp (-x) * ((1 * (∫ z in Iic x, Real.exp z * f z) + x * (Real.exp x * f x)) -
          x * (Real.exp x * f x))) x :=
    (bf_hasDerivAt_exp_neg x).mul (((hasDerivAt_id x).mul h0).sub h1)
  convert h using 1
  unfold causalConvDeriv causalConv
  ring

/-- `U'' + 2U' + U = f` for `U = causalConv f`, at continuity points of `f`. -/
theorem hasDerivAt_causalConvDeriv (hf : Measurable f) (hb : ∀ z, |f z| ≤ M) {x : ℝ}
    (hc : ContinuousAt f x) :
    HasDerivAt (causalConvDeriv f) (f x - 2 * causalConvDeriv f x - causalConv f x) x := by
  have h0 : HasDerivAt (fun u => ∫ z in Iic u, Real.exp z * f z) (Real.exp x * f x) x :=
    ODE.SubSuper.hasDerivAt_integral_Iic (bf_integrableOn_exp_mul hf hb)
      (Real.measurable_exp.mul hf) (Real.continuous_exp.continuousAt.mul hc)
  have h : HasDerivAt (causalConvDeriv f)
      ((-Real.exp (-x) * (∫ z in Iic x, Real.exp z * f z) +
        Real.exp (-x) * (Real.exp x * f x)) - causalConvDeriv f x) x :=
    ((bf_hasDerivAt_exp_neg x).mul h0).sub (hasDerivAt_causalConv hf hb hc)
  convert h using 1
  have he : Real.exp (-x) * Real.exp x = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  unfold causalConvDeriv
  linear_combination (-(f x)) * he

end Bounded

/-! ## Representation of bounded solutions on a left half-line -/

/-- A function with zero derivative on `(−∞, b)` is constant there. -/
private theorem bf_const_of_deriv_zero {G : ℝ → ℝ} {b : ℝ} (h : ∀ x, x < b → HasDerivAt G 0 x) :
    ∀ x y, x < b → y < b → G x = G y := by
  have key : ∀ x y, x ≤ y → y < b → G y = G x := by
    intro x y hxy hy
    refine constant_of_has_deriv_right_zero (f := G) (a := x) (b := y) (fun z hz => ?_)
      (fun z hz => ?_) y ⟨hxy, le_rfl⟩
    · exact (h z (lt_of_le_of_lt hz.2 hy)).continuousAt.continuousWithinAt
    · exact (h z (lt_trans hz.2 hy)).hasDerivWithinAt
  intro x y hx hy
  rcases le_total x y with hxy | hxy
  · exact (key x y hxy hy).symm
  · exact key y x hxy hx

/-- **Representation.** A bounded solution of `U'' + 2U' + U = f` on `(−∞, b)`, with `f`
bounded, measurable and continuous on `(−∞, b)`, is `causalConv f` there. -/
theorem eq_causalConv_of_ode {f U U' : ℝ → ℝ} {M C b : ℝ} (hf : Measurable f) (hb : ∀ z, |f z| ≤ M)
    (hfc : ∀ x, x < b → ContinuousAt f x) (hU : ∀ x, x < b → |U x| ≤ C)
    (hd : ∀ x, x < b → HasDerivAt U (U' x) x)
    (hd' : ∀ x, x < b → HasDerivAt U' (f x - 2 * U' x - U x) x) :
    ∀ x, x < b → U x = causalConv f x := by
  -- `D = e^x (U − c)`, `E = D'`, `E' = 0`
  have hDd : ∀ x, x < b → HasDerivAt (fun u => Real.exp u * (U u - causalConv f u))
      (Real.exp x * ((U x + U' x) - (causalConv f x + causalConvDeriv f x))) x := by
    intro x hx
    have h : HasDerivAt (fun u => Real.exp u * (U u - causalConv f u))
        (Real.exp x * (U x - causalConv f x) + Real.exp x * (U' x - causalConvDeriv f x)) x :=
      (Real.hasDerivAt_exp x).mul ((hd x hx).sub (hasDerivAt_causalConv hf hb (hfc x hx)))
    convert h using 1
    ring
  have hEd : ∀ x, x < b → HasDerivAt
      (fun u => Real.exp u * ((U u + U' u) - (causalConv f u + causalConvDeriv f u))) 0 x := by
    intro x hx
    have h : HasDerivAt
        (fun u => Real.exp u * ((U u + U' u) - (causalConv f u + causalConvDeriv f u)))
        (Real.exp x * ((U x + U' x) - (causalConv f x + causalConvDeriv f x)) +
          Real.exp x * ((U' x + (f x - 2 * U' x - U x)) -
            (causalConvDeriv f x + (f x - 2 * causalConvDeriv f x - causalConv f x)))) x :=
      (Real.hasDerivAt_exp x).mul
        (((hd x hx).add (hd' x hx)).sub ((hasDerivAt_causalConv hf hb (hfc x hx)).add
          (hasDerivAt_causalConvDeriv hf hb (hfc x hx))))
    convert h using 1
    ring
  have hEc := bf_const_of_deriv_zero hEd
  obtain ⟨c, hc⟩ : ∃ c, c = Real.exp (b - 1) * ((U (b - 1) + U' (b - 1)) -
    (causalConv f (b - 1) + causalConvDeriv f (b - 1))) := ⟨_, rfl⟩
  have hb1 : b - 1 < b := by linarith
  have hD2 : ∀ x, x < b → HasDerivAt
      (fun u => Real.exp u * (U u - causalConv f u) - c * u) 0 x := by
    intro x hx
    have h : HasDerivAt (fun u => Real.exp u * (U u - causalConv f u) - c * u)
        (Real.exp x * ((U x + U' x) - (causalConv f x + causalConvDeriv f x)) - c * 1) x :=
      (hDd x hx).sub ((hasDerivAt_id x).const_mul c)
    convert h using 1
    rw [hEc x (b - 1) hx hb1, ← hc]
    ring
  have hDc := bf_const_of_deriv_zero hD2
  -- `D → 0` at `−∞`
  have hDl : Tendsto (fun u => Real.exp u * (U u - causalConv f u)) atBot (𝓝 0) := by
    have h1 : Tendsto (fun u => Real.exp u * (C + 4 * M)) atBot (𝓝 0) := by
      simpa using Real.tendsto_exp_atBot.mul_const (C + 4 * M)
    refine squeeze_zero_norm' ?_ h1
    filter_upwards [eventually_lt_atBot b] with u hu
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos u)]
    refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos u).le
    calc |U u - causalConv f u| ≤ |U u| + |causalConv f u| := abs_sub _ _
      _ ≤ C + 4 * M := add_le_add (hU u hu) (bf_caus_abs_le hf hb u)
  have hDl' : Tendsto (fun u => Real.exp (u - 1) * (U (u - 1) - causalConv f (u - 1))) atBot
      (𝓝 0) :=
    hDl.comp (tendsto_atBot_mono (fun x => by linarith : ∀ x : ℝ, x - 1 ≤ x) tendsto_id)
  have hc0 : c = 0 := by
    have h1 : Tendsto (fun u => Real.exp u * (U u - causalConv f u) -
        Real.exp (u - 1) * (U (u - 1) - causalConv f (u - 1))) atBot (𝓝 (0 - 0)) := hDl.sub hDl'
    have h2 : ∀ᶠ u in atBot, c = Real.exp u * (U u - causalConv f u) -
        Real.exp (u - 1) * (U (u - 1) - causalConv f (u - 1)) := by
      filter_upwards [eventually_lt_atBot b] with u hu
      have := hDc u (u - 1) hu (by linarith)
      linarith
    have h3 := tendsto_nhds_unique (tendsto_const_nhds.congr' h2) h1
    simpa using h3
  intro x hx
  have h2 : ∀ᶠ u in atBot, Real.exp x * (U x - causalConv f x) =
      Real.exp u * (U u - causalConv f u) := by
    filter_upwards [eventually_lt_atBot b] with u hu
    have := hDc x u hx hu
    simp only [hc0, zero_mul, sub_zero] at this
    exact this
  have h3 := tendsto_nhds_unique (tendsto_const_nhds.congr' h2) hDl
  have h4 : U x - causalConv f x = 0 := by
    rcases mul_eq_zero.1 h3 with h5 | h5
    · exact absurd h5 (Real.exp_pos x).ne'
    · exact h5
  linarith

end ReactionDiffusionLib.ForcedWave
