/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.ParabolicOblique.Internal.BoundaryStraightening.ConvLineDeriv
public import ReactionDiffusionLib.Krylov.Internal.Ch04d.Prod
public import ReactionDiffusionLib.Krylov.Internal.Ch02.SolvSpace

/-!
# `W^{2,∞}`-type multipliers on `W^{1,2}_p(Ω)`

Boundary-straightening argument (tool for Lemmas R, C, T). Let `f` be real, `C¹`, vanishing outside
a ball, with spatial derivatives `D_i f` Lipschitz in `x` uniformly in `t`. Then for
`u ∈ W^{1,2}_p(Ω)` (`1 ≤ p < ∞`) the product `u f ∈ W^{1,2}_p(Ω)`, with the Leibniz derivatives, the
second spatial derivatives of `f` being the slice derivatives `D_j(D_i f)` (which exist a.e. by
Rademacher's theorem on time slices) (`isW12pSobolev_mul_w2inf`). The multiplier need not be
`C²`: this is what the multipliers `y¹ χ(√λ y¹) E m`, `e^{y¹ E γ}` and the straightening
map of the boundary-straightening argument require. Proof: approximate `f` by `f_k = ρ_k ⋆ f`
(`C^∞`, the derivatives converge everywhere, the second ones a.e., with uniform bounds), apply the
smooth Leibniz rule `Ch04d.isW12pSobolev_mul_loc`, and pass to the limit by dominated convergence
and the closedness of `W^{1,2}_p(Ω)` (`IsW12pSobolev.of_tendsto_p`, the `L_p` version of the `L_2`
result `IsW12pSobolev.of_tendsto`).
-/

@[expose] public section

namespace ReactionDiffusionLib.ParabolicOblique.BoundaryStraightening

open MeasureTheory Filter Topology Set Function ContinuousLinearMap Metric
  ReactionDiffusionLib.Krylov ReactionDiffusionLib.Krylov.Ch04d
open scoped ENNReal NNReal Convolution

variable {d : ℕ}

/-- Closedness of `W^{1,2}_p(Ω)` (`1 ≤ p < ∞`). -/
theorem IsW12pSobolev.of_tendsto_p {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hpt : p ≠ ⊤)
    {Ω : Set (ℝ × (Fin d → ℝ))} {u ut : ℝ × (Fin d → ℝ) → ℂ}
    {ux : Fin d → ℝ × (Fin d → ℝ) → ℂ} {uxx : Fin d → Fin d → ℝ × (Fin d → ℝ) → ℂ}
    {un utn : ℕ → ℝ × (Fin d → ℝ) → ℂ} {uxn : ℕ → Fin d → ℝ × (Fin d → ℝ) → ℂ}
    {uxxn : ℕ → Fin d → Fin d → ℝ × (Fin d → ℝ) → ℂ}
    (hn : ∀ n, IsW12pSobolev p Ω (un n) (utn n) (uxn n) (uxxn n))
    (h1 : MemLp u p (volume.restrict Ω)) (h2 : MemLp ut p (volume.restrict Ω))
    (h3 : ∀ i, MemLp (ux i) p (volume.restrict Ω))
    (h4 : ∀ i j, MemLp (uxx i j) p (volume.restrict Ω))
    (hlim : Tendsto (fun n => w12pNorm p Ω (un n - u) (utn n - ut) (uxn n - ux) (uxxn n - uxx))
      atTop (𝓝 0)) :
    IsW12pSobolev p Ω u ut ux uxx := by
  have happ := fun n => (hn n).exists_C0_seq hp1 hpt
  choose W Wt Wx Wxx hW _ hWL hWt using happ
  have hk : ∀ n, ∃ k, w12pNorm p Ω (W n k - un n) (Wt n k - utn n) (Wx n k - uxn n)
      (Wxx n k - uxxn n) ≤ ENNReal.ofReal (1 / ((n : ℝ) + 1)) := fun n =>
    ((ENNReal.tendsto_nhds_zero.1 (hWt n)) _ (by
      simp only [one_div, gt_iff_lt, ENNReal.ofReal_pos, inv_pos]; positivity)).exists
  choose k hk using hk
  set D : ℕ → ℝ≥0∞ := fun n => w12pNorm p Ω (W n (k n) - u) (Wt n (k n) - ut)
    (Wx n (k n) - ux) (Wxx n (k n) - uxx)
  have hε : Tendsto (fun n : ℕ => ENNReal.ofReal (1 / ((n : ℝ) + 1))) atTop (𝓝 0) := by
    simpa using ENNReal.tendsto_ofReal tendsto_one_div_add_atTop_nhds_zero_nat
  have hD : Tendsto D atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa using hε.add hlim) (fun _ => zero_le) fun n => ?_
    exact (w12pNorm_sub_le hp1 Ω _ _ (un n) (utn n) _ _ _ (uxn n) _ _ (uxxn n) _).trans
      (add_le_add (by simpa using hk n) le_rfl)
  have sq : ∀ {e : ℕ → ℝ≥0∞}, (∀ n, e n ≤ D n) → Tendsto e atTop (𝓝 0) := fun he =>
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hD (fun _ => zero_le) he
  refine ⟨h1, h2, h3, h4, fun n => W n (k n), fun n => Wt n (k n), fun n => Wx n (k n),
    fun n => Wxx n (k n), fun n => hW n (k n), fun n => hWL n (k n), sq fun n => ?_,
    sq fun n => ?_, fun i => sq fun n => ?_, fun i j => sq fun n => ?_⟩
  · exact (le_w12pNorm (p := p) (Ω := Ω) (u := W n (k n) - u) (ut := Wt n (k n) - ut)
      (ux := Wx n (k n) - ux) (uxx := Wxx n (k n) - uxx)).1
  · exact (le_w12pNorm (p := p) (Ω := Ω) (u := W n (k n) - u) (ut := Wt n (k n) - ut)
      (ux := Wx n (k n) - ux) (uxx := Wxx n (k n) - uxx)).2.1
  · exact (le_w12pNorm (p := p) (Ω := Ω) (u := W n (k n) - u) (ut := Wt n (k n) - ut)
      (ux := Wx n (k n) - ux) (uxx := Wxx n (k n) - uxx)).2.2.1 i
  · exact (le_w12pNorm (p := p) (Ω := Ω) (u := W n (k n) - u) (ut := Wt n (k n) - ut)
      (ux := Wx n (k n) - ux) (uxx := Wxx n (k n) - uxx)).2.2.2 i j

/-- `g c_k → g c` in `L_p` for uniformly bounded `c_k → c` a.e. (`p < ∞`). -/
theorem tendsto_eLpNorm_mul_ofReal_sub {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {p : ℝ≥0∞} (hp0 : p ≠ 0) (hp : p ≠ ∞) {g : α → ℂ} (hg : MemLp g p μ)
    {c : ℕ → α → ℝ} {c₀ : α → ℝ} {B : ℝ} (hc : ∀ k, AEStronglyMeasurable (c k) μ)
    (hc₀ : AEStronglyMeasurable c₀ μ) (hB : ∀ k, ∀ᵐ a ∂μ, |c k a - c₀ a| ≤ B)
    (hlim : ∀ᵐ a ∂μ, Tendsto (fun k => c k a) atTop (𝓝 (c₀ a))) :
    Tendsto (fun k => eLpNorm ((fun a => g a * c k a) - fun a => g a * c₀ a) p μ) atTop
      (𝓝 0) := by
  have h := tendsto_eLpNorm_mul_of_tendsto_zero_ae hp0 hp hg (c := fun k a => c k a - c₀ a)
    (fun k => (hc k).sub hc₀) hB (by
      filter_upwards [hlim] with a ha; simpa using ha.sub_const (c₀ a))
  refine h.congr fun k => ?_
  congr 1
  funext a
  simp only [Pi.sub_apply]
  push_cast
  ring

theorem memLp_mul_ofReal {α : Type*} [MeasurableSpace α] {μ : Measure α} {p : ℝ≥0∞}
    {g : α → ℂ} {c : α → ℝ} {B : ℝ} (hg : MemLp g p μ) (hc : AEStronglyMeasurable c μ)
    (hB : ∀ᵐ a ∂μ, |c a| ≤ B) : MemLp (fun a => g a * c a) p μ := by
  have h := memLp_ofReal_mul hc hB hg
  refine h.congr_norm ?_ (Eventually.of_forall fun a => by simp only [mul_comm])
  exact hg.aestronglyMeasurable.mul (Complex.continuous_ofReal.comp_aestronglyMeasurable hc)

theorem hasDerivAt_line_of_differentiableAt {g : ℝ × (Fin d → ℝ) → ℝ}
    {p : ℝ × (Fin d → ℝ)} (hg : DifferentiableAt ℝ g p) (w : ℝ × (Fin d → ℝ)) :
    HasDerivAt (fun h : ℝ => g (p + h • w)) (fderiv ℝ g p w) 0 := by
  have hline : HasDerivAt (fun h : ℝ => p + h • w) w 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const w).const_add p
  exact hg.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hline (by simp)

theorem fderiv_eq_zero_of_far {g : ℝ × (Fin d → ℝ) → ℝ} {R : ℝ}
    (hg : ∀ z, R < ‖z‖ → g z = 0) {z : ℝ × (Fin d → ℝ)} (hz : R < ‖z‖) :
    fderiv ℝ g z = 0 := by
  have : g =ᶠ[𝓝 z] fun _ => 0 := by
    filter_upwards [isOpen_lt continuous_const continuous_norm |>.mem_nhds hz] with y hy
    exact hg y hy
  rw [this.fderiv_eq]
  simp

theorem sliceDeriv_eq_zero_of_far {g : ℝ × (Fin d → ℝ) → ℝ} {R : ℝ}
    (hg : ∀ z, R < ‖z‖ → g z = 0) (j : Fin d) {z : ℝ × (Fin d → ℝ)} (hz : R < ‖z‖) :
    sliceDeriv g j z = 0 := by
  have : (fun x => g (z.1, x)) =ᶠ[𝓝 z.2] fun _ => 0 := by
    have hc : Continuous fun x : Fin d → ℝ => ((z.1, x) : ℝ × (Fin d → ℝ)) := by fun_prop
    filter_upwards [(isOpen_lt continuous_const (continuous_norm.comp hc)).mem_nhds
      (show R < ‖((z.1, z.2) : ℝ × (Fin d → ℝ))‖ from hz)] with y hy
    exact hg _ hy
  rw [sliceDeriv, this.fderiv_eq]
  simp

theorem norm_dirT_le : ‖(dirT : ℝ × (Fin d → ℝ))‖ ≤ 1 := by
  simp [dirT, Prod.norm_def]

theorem norm_dirX_le (i : Fin d) : ‖dirX i‖ ≤ 1 := by
  rw [dirX, Prod.norm_def, norm_zero]
  refine max_le zero_le_one ((pi_norm_le_iff_of_nonneg zero_le_one).2 fun l => ?_)
  by_cases hl : l = i
  · subst hl; simp
  · simp [hl]

/-- **`W^{2,∞}`-multiplier.** For `f` real, `C¹`, vanishing outside a ball, with `D_i f`
`L`-Lipschitz in `x` uniformly in `t`, and `u ∈ W^{1,2}_p(Ω)` (`1 ≤ p < ∞`):
`u f ∈ W^{1,2}_p(Ω)` with the Leibniz derivatives, `D_{ij} f` being the slice derivatives. -/
theorem isW12pSobolev_mul_w2inf {Ω : Set (ℝ × (Fin d → ℝ))} {p : ℝ≥0∞} (hp1 : 1 ≤ p)
    (hpt : p ≠ ∞) {u ut : ℝ × (Fin d → ℝ) → ℂ}
    {ux : Fin d → ℝ × (Fin d → ℝ) → ℂ} {uxx : Fin d → Fin d → ℝ × (Fin d → ℝ) → ℂ}
    (hu : IsW12pSobolev p Ω u ut ux uxx) {f : ℝ × (Fin d → ℝ) → ℝ} (hf : ContDiff ℝ 1 f)
    {R : ℝ} (hR : ∀ z, R < ‖z‖ → f z = 0) {L : ℝ} (hL0 : 0 ≤ L)
    (hlip : ∀ i t (x y : Fin d → ℝ), |dX f i (t, x) - dX f i (t, y)| ≤ L * ‖x - y‖) :
    IsW12pSobolev p Ω (fun z => u z * f z) (fun z => ut z * f z + u z * dT f z)
      (fun i z => ux i z * f z + u z * dX f i z)
      (fun i j z => uxx i j z * f z + ux i z * dX f j z + (ux j z * dX f i z +
        u z * sliceDeriv (dX f i) j z)) := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp1).ne'
  have hcs : HasCompactSupport f := HasCompactSupport.intro (isCompact_closedBall 0 R)
    fun z hz => hR z (by rw [mem_closedBall, dist_zero_right, not_le] at hz; exact hz)
  obtain ⟨M₁, hM₁⟩ := hf.continuous.bounded_above_of_compact_support hcs
  obtain ⟨M₂, hM₂⟩ := (hf.continuous_fderiv one_ne_zero).bounded_above_of_compact_support
    (hcs.fderiv (𝕜 := ℝ))
  set M := max (max M₁ M₂) 0 with hM
  have hM0 : 0 ≤ M := le_max_right _ _
  have hfM : ∀ z, |f z| ≤ M := fun z =>
    (by simpa [Real.norm_eq_abs] using hM₁ z : |f z| ≤ M₁).trans
      ((le_max_left _ _).trans (le_max_left _ _))
  have hDM : ∀ z, ‖fderiv ℝ f z‖ ≤ M := fun z =>
    (hM₂ z).trans ((le_max_right _ _).trans (le_max_left _ _))
  have hdir : ∀ (w : ℝ × (Fin d → ℝ)), ‖w‖ ≤ 1 → ∀ z, |fderiv ℝ f z w| ≤ M := by
    intro w hw z
    rw [← Real.norm_eq_abs]
    exact ((fderiv ℝ f z).le_opNorm w).trans
      ((mul_le_mul (hDM z) hw (norm_nonneg _) hM0).trans (le_of_eq (mul_one M)))
  have hflip : LipschitzWith (Real.toNNReal M) f := by
    refine lipschitzWith_of_nnNorm_fderiv_le (hf.differentiable one_ne_zero) fun z => ?_
    rw [← NNReal.coe_le_coe, coe_nnNorm, Real.coe_toNNReal _ hM0]
    exact hDM z
  have hline_lip : ∀ (w : ℝ × (Fin d → ℝ)), ‖w‖ ≤ 1 → ∀ z (h h' : ℝ),
      |f (z + h • w) - f (z + h' • w)| ≤ M * |h - h'| := by
    intro w hw z h h'
    have := hflip.dist_le_mul (z + h • w) (z + h' • w)
    rw [Real.dist_eq, dist_eq_norm, Real.coe_toNNReal _ hM0, add_sub_add_left_eq_sub,
      ← sub_smul, norm_smul, Real.norm_eq_abs] at this
    exact this.trans (mul_le_mul_of_nonneg_left
      (mul_le_of_le_one_right (abs_nonneg _) hw) hM0)
  have hdTc : Continuous (dT f) := (hf.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hdXc : ∀ i, Continuous (dX f i) := fun i =>
    (hf.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hdir_conv : ∀ (w : ℝ × (Fin d → ℝ)), ‖w‖ ≤ 1 → ∀ k z,
      fderiv ℝ (lipApprox f k) z w =
        lipApprox (fun z => fderiv ℝ f z w) k z := by
    intro w hw k z
    rw [fderiv_lipApprox_dir hf.continuous
      (((hf.continuous_fderiv one_ne_zero).clm_apply continuous_const).measurable) w hM0
      (hline_lip w hw) (Eventually.of_forall fun q =>
        hasDerivAt_line_of_differentiableAt ((hf.differentiable one_ne_zero) q) w) k z]
    rfl
  have hdT : ∀ k, dT (lipApprox f k) = lipApprox (dT f) k := fun k => funext fun z =>
    hdir_conv dirT norm_dirT_le k z
  have hdX : ∀ k i, dX (lipApprox f k) i = lipApprox (dX f i) k := fun k i => funext fun z =>
    hdir_conv (dirX i) (norm_dirX_le i) k z
  have hdXX : ∀ k i j z, dXX (lipApprox f k) i j z =
      ((approxBump k).normed volume ⋆[lsmul ℝ ℝ, volume] sliceDeriv (dX f i) j) z := by
    intro k i j z
    rw [dXX, hdX k i]
    exact fderiv_lipApprox_apply (hdXc i) hL0 (hlip i) k j z
  have hFm : ∀ i j, Measurable (sliceDeriv (dX f i) j) := fun i j =>
    measurable_fderiv_apply_const_with_param ℝ (f := fun t x => dX f i (t, x)) (hdXc i)
      (Pi.single j 1)
  have hFb : ∀ i j z, |sliceDeriv (dX f i) j z| ≤ L := fun i j z =>
    abs_sliceDeriv_le hL0 (hlip i) j z
  have hdTb : ∀ z, |dT f z| ≤ M := hdir dirT norm_dirT_le
  have hdXb : ∀ i z, |dX f i z| ≤ M := fun i => hdir (dirX i) (norm_dirX_le i)
  have hdT0 : ∀ z, R < ‖z‖ → dT f z = 0 := fun z hz => by
    rw [dT, fderiv_eq_zero_of_far hR hz, zero_apply]
  have hdX0 : ∀ i z, R < ‖z‖ → dX f i z = 0 := fun i z hz => by
    rw [dX, fderiv_eq_zero_of_far hR hz, zero_apply]
  -- the smooth approximants
  have hC2 : ∀ k, IsC2Bdd (lipApprox f k) := fun k =>
    ⟨(contDiff_lipApprox hf.continuous k).of_le (by simp), ⟨M, abs_lipApprox_le hfM k⟩,
      ⟨M, fun z => by rw [hdT]; exact abs_lipApprox_le hdTb k z⟩,
      fun i => ⟨M, fun z => by rw [hdX]; exact abs_lipApprox_le (hdXb i) k z⟩,
      fun i j => ⟨L, fun z => by rw [hdXX]; exact abs_conv_le (hFb i j) k z⟩⟩
  have hloc : ∀ k, IsLoc (R + 2) (lipApprox f k) ∧ IsLoc (R + 2) (dT (lipApprox f k)) ∧
      (∀ i, IsLoc (R + 2) (dX (lipApprox f k) i)) ∧
      ∀ i j, IsLoc (R + 2) (dXX (lipApprox f k) i j) := by
    intro k
    refine ⟨⟨(hC2 k).1.continuous, (hC2 k).2.1, fun z hz => conv_eq_zero_of_far hR k hz⟩,
      ⟨(hC2 k).continuous_dT, (hC2 k).2.2.1, fun z hz => by
        rw [hdT]; exact conv_eq_zero_of_far hdT0 k hz⟩,
      fun i => ⟨(hC2 k).differentiable_dX i |>.continuous, (hC2 k).2.2.2.1 i, fun z hz => by
        rw [hdX]; exact conv_eq_zero_of_far (hdX0 i) k hz⟩,
      fun i j => ⟨(hC2 k).continuous_dXX i j, (hC2 k).2.2.2.2 i j, fun z hz => by
        rw [hdXX]
        exact conv_eq_zero_of_far (fun z hz => sliceDeriv_eq_zero_of_far (hdX0 i) j hz) k hz⟩⟩
  have hn : ∀ k, IsW12pSobolev p Ω (fun z => u z * lipApprox f k z)
      (fun z => ut z * lipApprox f k z + u z * dT (lipApprox f k) z)
      (fun i z => ux i z * lipApprox f k z + u z * dX (lipApprox f k) i z)
      (fun i j z => uxx i j z * lipApprox f k z + ux i z * dX (lipApprox f k) j z +
        (ux j z * dX (lipApprox f k) i z + u z * dXX (lipApprox f k) i j z)) := fun k =>
    isW12pSobolev_mul_loc hp1 le_rfl hpt hu (hC2 k) (hloc k).1 (hloc k).2.1 (hloc k).2.2.1
      (hloc k).2.2.2
  obtain ⟨hu1, hu2, hu3, hu4, -⟩ := hu
  -- limits
  set μ := volume.restrict Ω
  have hfm : AEStronglyMeasurable f μ := hf.continuous.aestronglyMeasurable
  have hdTm : AEStronglyMeasurable (dT f) μ := hdTc.aestronglyMeasurable
  have hdXm : ∀ i, AEStronglyMeasurable (dX f i) μ := fun i => (hdXc i).aestronglyMeasurable
  have T : ∀ {g : ℝ × (Fin d → ℝ) → ℂ}, MemLp g p μ → ∀ {c : ℕ → ℝ × (Fin d → ℝ) → ℝ}
      {c₀ : ℝ × (Fin d → ℝ) → ℝ} {B : ℝ}, (∀ k, Continuous (c k)) →
      AEStronglyMeasurable c₀ μ → (∀ k z, |c k z| ≤ B) → (∀ z, |c₀ z| ≤ B) →
      (∀ᵐ z ∂μ, Tendsto (fun k => c k z) atTop (𝓝 (c₀ z))) →
      Tendsto (fun k => eLpNorm ((fun z => g z * c k z) - fun z => g z * c₀ z) p μ) atTop
        (𝓝 0) := by
    intro g hg c c₀ B hc hc₀ hcB hc₀B hlim
    refine tendsto_eLpNorm_mul_ofReal_sub hp0 hpt hg (B := B + B)
      (fun k => (hc k).aestronglyMeasurable) hc₀ (fun k => Eventually.of_forall fun z => ?_)
      hlim
    exact (abs_sub _ _).trans (add_le_add (hcB k z) (hc₀B z))
  have L0 := fun {g : ℝ × (Fin d → ℝ) → ℂ} (hg : MemLp g p μ) =>
    T hg (c := fun k => lipApprox f k) (fun k => (hC2 k).1.continuous) hfm
      (fun k => abs_lipApprox_le hfM k) hfM
      (Eventually.of_forall fun z => tendsto_lipApprox hf.continuous z)
  have L1 := fun {g : ℝ × (Fin d → ℝ) → ℂ} (hg : MemLp g p μ) =>
    T hg (c := fun k => dT (lipApprox f k)) (fun k => (hC2 k).continuous_dT) hdTm
      (fun k z => by rw [hdT]; exact abs_lipApprox_le hdTb k z) hdTb
      (Eventually.of_forall fun z => by
        simp_rw [hdT]; exact tendsto_lipApprox hdTc z)
  have L2 := fun (i : Fin d) {g : ℝ × (Fin d → ℝ) → ℂ} (hg : MemLp g p μ) =>
    T hg (c := fun k => dX (lipApprox f k) i)
      (fun k => ((hC2 k).differentiable_dX i).continuous) (hdXm i)
      (fun k z => by rw [hdX]; exact abs_lipApprox_le (hdXb i) k z) (hdXb i)
      (Eventually.of_forall fun z => by
        simp_rw [hdX]; exact tendsto_lipApprox (hdXc i) z)
  have L3 := fun (i j : Fin d) {g : ℝ × (Fin d → ℝ) → ℂ} (hg : MemLp g p μ) =>
    T hg (c := fun k => dXX (lipApprox f k) i j) (fun k => (hC2 k).continuous_dXX i j)
      (hFm i j).aestronglyMeasurable
      (fun k z => by rw [hdXX]; exact abs_conv_le (hFb i j) k z) (hFb i j)
      (by
        filter_upwards [ae_restrict_of_ae (μ := volume) (s := Ω)
          (ae_tendsto_conv (hFm i j) (hFb i j))] with z hz
        simp_rw [hdXX]; exact hz)
  refine IsW12pSobolev.of_tendsto_p hp1 hpt hn
    (memLp_mul_ofReal hu1 hfm (Eventually.of_forall hfM))
    ((memLp_mul_ofReal hu2 hfm (Eventually.of_forall hfM)).add
      (memLp_mul_ofReal hu1 hdTm (Eventually.of_forall hdTb)))
    (fun i => (memLp_mul_ofReal (hu3 i) hfm (Eventually.of_forall hfM)).add
      (memLp_mul_ofReal hu1 (hdXm i) (Eventually.of_forall (hdXb i))))
    (fun i j => ((memLp_mul_ofReal (hu4 i j) hfm (Eventually.of_forall hfM)).add
      (memLp_mul_ofReal (hu3 i) (hdXm j) (Eventually.of_forall (hdXb j)))).add
      ((memLp_mul_ofReal (hu3 j) (hdXm i) (Eventually.of_forall (hdXb i))).add
        (memLp_mul_ofReal hu1 (hFm i j).aestronglyMeasurable
          (Eventually.of_forall (hFb i j))))) ?_
  have c1 := L0 hu1
  have c2 := tendsto_eLpNorm_add_sub_add (L0 hu2) (L1 hu1)
  have c3 := fun i => tendsto_eLpNorm_add_sub_add (L0 (hu3 i)) (L2 i hu1)
  have c4 := fun i j => tendsto_eLpNorm_add_sub_add
    (tendsto_eLpNorm_add_sub_add (L0 (hu4 i j)) (L2 j (hu3 i)))
    (tendsto_eLpNorm_add_sub_add (L2 i (hu3 j)) (L3 i j hu1))
  have h3 : Tendsto (fun k => ∑ i, eLpNorm (((fun i z => ux i z * lipApprox f k z +
      u z * dX (lipApprox f k) i z) - fun i z => ux i z * f z + u z * dX f i z) i) p μ)
      atTop (𝓝 0) := by
    have h := tendsto_finsetSum Finset.univ fun i _ => c3 i
    simp only [Finset.sum_const_zero] at h
    exact h
  have h4 : Tendsto (fun k => ∑ i, ∑ j, eLpNorm (((fun i j z => uxx i j z * lipApprox f k z +
      ux i z * dX (lipApprox f k) j z + (ux j z * dX (lipApprox f k) i z +
        u z * dXX (lipApprox f k) i j z)) - fun i j z => uxx i j z * f z + ux i z * dX f j z +
          (ux j z * dX f i z + u z * sliceDeriv (dX f i) j z)) i j) p μ) atTop (𝓝 0) := by
    have h := tendsto_finsetSum Finset.univ fun i _ =>
      tendsto_finsetSum Finset.univ fun j _ => c4 i j
    simp only [Finset.sum_const_zero] at h
    exact h
  have hall := ((c1.add c2).add h3).add h4
  simp only [add_zero] at hall
  unfold w12pNorm
  exact hall

end ReactionDiffusionLib.ParabolicOblique.BoundaryStraightening
