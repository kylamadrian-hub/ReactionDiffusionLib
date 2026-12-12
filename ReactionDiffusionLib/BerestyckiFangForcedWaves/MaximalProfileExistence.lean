/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.Foundations.LinearODETools.SubSuperGreenKernelLine
public import ReactionDiffusionLib.BerestyckiFangForcedWaves.ProfileOrderingLimits

/-!
# Existence of the maximal forced profile by sub- and supersolutions

`U'' + 2U' + U(g − U) = 0` is written `−U'' − 2U' + 3U = F(y, U)`, `F(y, u) = 3u + u(g(y) − u)`,
nondecreasing in `u` on `[0, 1]`. With the Green's kernel `SubSuper.greenLine 1 3` of
`−w'' − 2w' + 3w` on the line (roots `1` and `−3`), the constants `1 − a` and `1` are a sub- and
a supersolution, and `SubSuper.exists_minimal_maximal_of_kernel` gives the maximal fixed point
`Umax` between them. It is a `C²` solution (`bf_fixed_isSol`), nondecreasing (`bf_max_mono`: a
translate to the right is a subsolution, because `g` is nondecreasing), hence has limits at `±∞`,
which are `1 − a` and `1` by `limit_atBot_eq_zero_or_one_sub`, `limit_atTop_eq_zero_or_one`.
-/

public section
namespace ReactionDiffusionLib.ForcedWave

open Set Filter Topology MeasureTheory ODE.SubSuper

variable {a : ℝ} {g : ℝ → ℝ}

/-- The monotone nonlinearity `F(z, u) = 3u + u (g(z) − u)`. -/
@[expose] noncomputable def lineReaction (g : ℝ → ℝ) (z u : ℝ) : ℝ := 3 * u + u * (g z - u)

private theorem bf_F_measurable (hg : Measurable g) : Measurable
    (Function.uncurry (lineReaction g)) := by
  have e : Function.uncurry (lineReaction g) = fun p : ℝ × ℝ => 3 * p.2 + p.2 * (g p.1 - p.2) := by
    funext p; rfl
  rw [e]
  exact (measurable_const.mul measurable_snd).add
    (measurable_snd.mul ((hg.comp measurable_fst).sub measurable_snd))

theorem measurable_lineReaction_comp (hg : Measurable g) {u : ℝ → ℝ} (hu : Measurable u) :
    Measurable fun z => lineReaction g z (u z) :=
  (bf_F_measurable hg).comp (measurable_id.prodMk hu)

private theorem bf_F_mono (hg : IsEnvironment a g) (z : ℝ) {u v : ℝ} (_hu : 0 ≤ u) (huv : u ≤ v)
    (hv : v ≤ 1) : lineReaction g z u ≤ lineReaction g z v := by
  have := IsEnvironment.nonneg hg z
  have h := mul_nonneg (sub_nonneg.2 huv) (by linarith : (0 : ℝ) ≤ 3 + g z - u - v)
  unfold lineReaction
  nlinarith [h]

private theorem bf_F_continuous (g : ℝ → ℝ) (z : ℝ) : Continuous (lineReaction g z) := by
  change Continuous fun u => 3 * u + u * (g z - u)
  fun_prop

private theorem bf_F_bounds (hg : IsEnvironment a g) (z : ℝ) {u : ℝ} (hu : 0 ≤ u) (hu1 : u ≤ 1) :
    0 ≤ lineReaction g z u ∧ lineReaction g z u ≤ 4 := by
  have h0 := IsEnvironment.nonneg hg z
  have h1 := IsEnvironment.le_one hg z
  have e : lineReaction g z u = u * (3 + g z - u) := by unfold lineReaction; ring
  rw [e]
  constructor
  · exact mul_nonneg hu (by linarith)
  · have := mul_le_mul hu1 (by linarith : 3 + g z - u ≤ 4) (by linarith) (by norm_num)
    linarith

theorem abs_lineReaction_le (hg : IsEnvironment a g) (z : ℝ) {u : ℝ} (hu : 0 ≤ u) (hu1 : u ≤ 1) :
    |lineReaction g z u| ≤ 4 := by
  have := bf_F_bounds hg z hu hu1
  rw [abs_le]; constructor <;> linarith

/-- `KernelData` for the kernel on the line, barriers with values in `[0, 1]`. -/
private theorem bf_kernelData_line (hg : IsEnvironment a g) {h lo hi : ℝ → ℝ} (hh : Measurable h)
    (hlo : Measurable lo) (hhi : Measurable hi) (h0 : ∀ z, 0 ≤ lo z) (h1 : ∀ z, hi z ≤ 1)
    (hle : lo ≤ hi) : KernelData volume (greenLine 1 3) h (lineReaction g) lo hi :=
  kernelData_greenLine one_pos three_pos hh (bf_F_measurable hg.mono.measurable)
    (fun z _ _ hu huv hv => bf_F_mono hg z ((h0 z).trans hu) huv (hv.trans (h1 z)))
    (fun z => (bf_F_continuous g z).continuousOn)
    ⟨4, fun z _ hu hv => abs_lineReaction_le hg z ((h0 z).trans hu) (hv.trans (h1 z))⟩ hlo hhi hle

/-- `KernelData` for the Dirichlet kernel on the half-line, barriers with values in `[0, 1]`. -/
theorem kernelData_halfLine (hg : IsEnvironment a g) {h lo hi : ℝ → ℝ} (hh : Measurable h)
    (hlo : Measurable lo) (hhi : Measurable hi) (h0 : ∀ z, 0 ≤ lo z) (h1 : ∀ z, hi z ≤ 1)
    (hle : lo ≤ hi) : KernelData volume (greenHalf 1 3) h (lineReaction g) lo hi :=
  kernelData_greenHalf one_pos three_pos hh (bf_F_measurable hg.mono.measurable)
    (fun z _ _ hu huv hv => bf_F_mono hg z ((h0 z).trans hu) huv (hv.trans (h1 z)))
    (fun z => (bf_F_continuous g z).continuousOn)
    ⟨4, fun z _ hu hv => abs_lineReaction_le hg z ((h0 z).trans hu) (hv.trans (h1 z))⟩ hlo hhi hle

/-- The operator on the line: `T u = ∫ G(·, z) F(z, u(z)) dz`. -/
@[expose] noncomputable def lineOp (g : ℝ → ℝ) : (ℝ → ℝ) → ℝ → ℝ :=
  kernelOp volume (greenLine 1 3) (fun _ => 0) (lineReaction g)

theorem lineOp_apply (g : ℝ → ℝ) (u : ℝ → ℝ) (x : ℝ) :
    lineOp g u x = ∫ z, greenLine 1 3 x z * lineReaction g z (u z) := by
  unfold lineOp kernelOp
  simp

/-- The constant `1` is a supersolution. -/
private theorem bf_T_one_le (hg : IsEnvironment a g) (x : ℝ) : lineOp g (fun _ => 1) x ≤ 1 := by
  rw [lineOp_apply]
  have h1 : ∫ z, greenLine 1 3 x z * lineReaction g z 1 ≤ ∫ z, greenLine 1 3 x z * 3 := by
    refine integral_mono (integrable_greenLine_mul one_pos three_pos
      (measurable_lineReaction_comp hg.mono.measurable measurable_const) (M := 4)
      (fun z => abs_lineReaction_le hg z zero_le_one le_rfl) x)
      ((integrable_greenLine one_pos three_pos x).mul_const 3) (fun z => ?_)
    refine mul_le_mul_of_nonneg_left ?_ (greenLine_nonneg one_pos three_pos x z)
    have := IsEnvironment.le_one hg z
    unfold lineReaction; linarith
  rw [integral_greenLine_mul_const one_pos three_pos] at h1
  norm_num at h1
  exact h1

/-- The constant `1 − a` is a subsolution. -/
private theorem bf_le_T_const (hg : IsEnvironment a g) (x : ℝ) : 1 - a ≤ lineOp g
    (fun _ => 1 - a) x := by
  have ha : 0 ≤ 1 - a := by linarith [hg.lt_one]
  rw [lineOp_apply]
  have h1 : ∫ z, greenLine 1 3 x z * (3 * (1 - a)) ≤
      ∫ z, greenLine 1 3 x z * lineReaction g z (1 - a) := by
    refine integral_mono ((integrable_greenLine one_pos three_pos x).mul_const _)
      (integrable_greenLine_mul one_pos three_pos
      (measurable_lineReaction_comp hg.mono.measurable measurable_const) (M := 4)
      (fun z => abs_lineReaction_le hg z ha (by linarith [hg.pos])) x) (fun z => ?_)
    refine mul_le_mul_of_nonneg_left ?_ (greenLine_nonneg one_pos three_pos x z)
    have := mul_nonneg ha (sub_nonneg.2 (IsEnvironment.ge hg z))
    unfold lineReaction; linarith
  rw [integral_greenLine_mul_const one_pos three_pos] at h1
  have e : 3 * (1 - a) / (1 * 3) = 1 - a := by ring
  rw [e] at h1
  exact h1

/-- A solution in the classical sense is a solution in the integral sense. -/
theorem isForcedSol_of_hasDerivAt (hgc : Continuous g) {U U' : ℝ → ℝ}
    (hd : ∀ y, HasDerivAt U (U' y) y)
    (hd' : ∀ y, HasDerivAt U' (-(2 * U' y) - U y * (g y - U y)) y) : IsForcedSol g U U' := by
  have hUc : Continuous U := continuous_iff_continuousAt.2 fun y => (hd y).continuousAt
  have hU'c : Continuous U' := continuous_iff_continuousAt.2 fun y => (hd' y).continuousAt
  refine ⟨hd, hU'c, fun y₁ y₂ => ?_⟩
  have hc : Continuous fun y => -(2 * U' y) - U y * (g y - U y) :=
    (continuous_const.mul hU'c).neg.sub (hUc.mul (hgc.sub hUc))
  exact (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ => hd' y)
    (hc.intervalIntegrable _ _)).symm

/-- **Regularity of fixed points**: a measurable fixed point of `T` with values in `[0, 1]` is a
`C²` solution of `U'' + 2U' + U(g − U) = 0`. -/
private theorem bf_fixed_isSol (hg : IsEnvironment a g) (hgc : Continuous g) {u : ℝ → ℝ}
    (hu : Measurable u) (h0 : ∀ x, 0 ≤ u x) (h1 : ∀ x, u x ≤ 1) (hfix : lineOp g u = u) :
    IsForcedSol g u (lineSolDeriv 1 3 (fun z => lineReaction g z (u z))) := by
  obtain ⟨-, hd, hd'⟩ :=
      greenLine_fixedPoint (M := 4) one_pos three_pos (F := lineReaction g) (u := u)
    (measurable_lineReaction_comp hg.mono.measurable hu) (fun z => abs_lineReaction_le hg z
        (h0 z) (h1 z)) hfix
    (fun hc => by
      change Continuous fun z => 3 * u z + u z * (g z - u z)
      exact (continuous_const.mul hc).add (hc.mul (hgc.sub hc)))
  refine isForcedSol_of_hasDerivAt hgc hd (fun y => ?_)
  convert hd' y using 1
  unfold lineReaction; ring

/-- A translate to the right of a fixed point is a subsolution (`g` is nondecreasing). -/
private theorem bf_shift_sub (hg : IsEnvironment a g) {u : ℝ → ℝ} (hu : Measurable u)
    (h0 : ∀ x, 0 ≤ u x) (h1 : ∀ x, u x ≤ 1) (hfix : lineOp g u = u) {s : ℝ} (hs : 0 ≤ s)
    (x : ℝ) : u (x - s) ≤ lineOp g (fun y => u (y - s)) x := by
  have hgm := hg.mono.measurable
  have e1 : u (x - s) = ∫ z, greenLine 1 3 (x - s) z * lineReaction g z (u z) := by
    rw [← lineOp_apply, hfix]
  have e2 : ∫ z, greenLine 1 3 (x - s) z * lineReaction g z (u z) =
      ∫ z, greenLine 1 3 x z * lineReaction g (z - s) (u (z - s)) := by
    have h := integral_add_right_eq_self (μ := volume)
      (fun z => greenLine 1 3 x z * lineReaction g (z - s) (u (z - s))) s
    rw [← h]
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    simp only [add_sub_cancel_right]
    rw [greenLine_sub]
  rw [e1, e2, lineOp_apply]
  refine integral_mono
    (integrable_greenLine_mul one_pos three_pos (M := 4)
      ((measurable_lineReaction_comp hgm hu).comp (measurable_id.sub_const s))
      (fun z => abs_lineReaction_le hg _ (h0 _) (h1 _)) x)
    (integrable_greenLine_mul one_pos three_pos (M := 4)
      (measurable_lineReaction_comp hgm (hu.comp (measurable_id.sub_const s)))
      (fun z => abs_lineReaction_le hg _ (h0 _) (h1 _)) x)
    (fun z => mul_le_mul_of_nonneg_left ?_ (greenLine_nonneg one_pos three_pos x z))
  have h2 := hg.mono (by linarith : z - s ≤ z)
  have h3 := mul_le_mul_of_nonneg_left h2 (h0 (z - s))
  unfold lineReaction
  linarith

/-- **The maximal fixed point between `1 − a` and `1` is nondecreasing.** -/
private theorem bf_max_mono (hg : IsEnvironment a g) {u : ℝ → ℝ} (hu : Measurable u)
    (hlo : ∀ x, 1 - a ≤ u x) (h1 : ∀ x, u x ≤ 1) (hfix : lineOp g u = u)
    (hmax : ∀ w, Measurable w → lineOp g w = w → (∀ x, 1 - a ≤ w x) → (∀ x, w x ≤ 1) →
      ∀ x, w x ≤ u x) : Monotone u := by
  have ha : 0 ≤ 1 - a := by linarith [hg.lt_one]
  have h0 : ∀ x, 0 ≤ u x := fun x => ha.trans (hlo x)
  intro x y hxy
  have hs0 : 0 ≤ y - x := by linarith
  have hus : Measurable fun t => u (t - (y - x)) := hu.comp (measurable_id.sub_const _)
  have D := bf_kernelData_line hg (h := fun _ => 0) (lo := fun t => u (t - (y - x)))
    (hi := fun _ => 1) measurable_const hus measurable_const (fun z => h0 _) (fun _ => le_rfl)
    (fun z => h1 _)
  obtain ⟨vmin, v, -, hfv, -, hmv, hlomin, hminmax, hv1, -⟩ :=
    exists_minimal_maximal_of_kernel D (fun t => bf_shift_sub hg hu h0 h1 hfix hs0 t)
      (fun t => bf_T_one_le hg t)
  have hlov : ∀ t, u (t - (y - x)) ≤ v t := fun t => (hlomin t).trans (hminmax t)
  have h2 := hmax v hmv hfv (fun t => (hlo _).trans (hlov t)) hv1 y
  have h3 := hlov y
  rw [sub_sub_cancel] at h3
  linarith

/-- **Existence of the maximal profile**: a profile with limit `1` at `+∞`,
with values in `[1 − a, 1]`, which is a fixed point of `T`. -/
theorem exists_maximal_forcedProfile (hg : IsEnvironment a g) (hgc : Continuous g) :
    ∃ Umax Umax' : ℝ → ℝ, IsForcedProfile a g Umax Umax' ∧ Tendsto Umax atTop (𝓝 1) ∧
      (∀ y, Umax y ≤ 1) ∧ lineOp g Umax = Umax := by
  have ha : 0 < 1 - a := by linarith [hg.lt_one]
  have D := bf_kernelData_line hg (h := fun _ => 0) (lo := fun _ => 1 - a) (hi := fun _ => 1)
    measurable_const measurable_const measurable_const (fun _ => ha.le) (fun _ => le_rfl)
    (fun _ => by linarith [hg.pos])
  obtain ⟨umin, u, -, hfix, -, hu, hlomin, hminmax, h1, hall⟩ :=
    exists_minimal_maximal_of_kernel D (fun x => bf_le_T_const hg x) (fun x => bf_T_one_le hg x)
  have hlo : ∀ x, 1 - a ≤ u x := fun x => (hlomin x).trans (hminmax x)
  have h0 : ∀ x, 0 ≤ u x := fun x => ha.le.trans (hlo x)
  have hsol := bf_fixed_isSol hg hgc hu h0 h1 hfix
  have hmono := bf_max_mono hg hu hlo h1 hfix
    (fun w hw hfw hw1 hw2 x => (hall w hw hfw hw1 hw2).2 x)
  have hbddA : BddAbove (range u) := ⟨1, by rintro _ ⟨x, rfl⟩; exact h1 x⟩
  have hbddB : BddBelow (range u) := ⟨1 - a, by rintro _ ⟨x, rfl⟩; exact hlo x⟩
  have htop := tendsto_atTop_ciSup hmono hbddA
  have hbot := tendsto_atBot_ciInf hmono hbddB
  have e1 : (⨆ x, u x) = 1 := by
    have h4 := limit_atTop_eq_zero_or_one hg hsol h0 h1 htop
    have h5 : 1 - a ≤ ⨆ x, u x := (hlo 0).trans (le_ciSup hbddA 0)
    rcases mul_eq_zero.1 h4 with h6 | h6 <;> linarith
  have e2 : (⨅ x, u x) = 1 - a := by
    have h4 := limit_atBot_eq_zero_or_one_sub hg hsol h0 h1 hbot
    have h5 : 1 - a ≤ ⨅ x, u x := le_ciInf hlo
    rcases mul_eq_zero.1 h4 with h6 | h6 <;> linarith
  rw [e1] at htop
  rw [e2] at hbot
  exact ⟨u, _, ⟨hsol.hasDerivAt, hsol.continuous_deriv, hsol.deriv_eq_integral,
    fun y => lt_of_lt_of_le ha (hlo y), ⟨1, h1⟩, hbot⟩, htop, h1, hfix⟩

end ReactionDiffusionLib.ForcedWave
