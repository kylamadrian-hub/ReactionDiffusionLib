/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.ParabolicOblique.Internal.ChangeOfVariables.W01pZeroComp
public import ReactionDiffusionLib.ParabolicOblique.IsLiftClassG
public import ReactionDiffusionLib.Krylov.Internal.Ch02.Density

/-!
# Transport of the boundary data class `G` under `Ψ(t, x) = (t, Φ(x))`

Let `Q` be measurable, `g ∈ G(Q)` (`IsLiftClassG`: `g, g_t, D g ∈ L_p(Q)` as limits of smooth
functions on `ℝ^{d+1}`) and `Φ` as in `ChainRule`. Then `g ∘ Ψ ∈ G(Ψ⁻¹(Q))` with
`∂_t(g ∘ Ψ) = g_t ∘ Ψ` and `D_i(g ∘ Ψ) = Σ_k (D_k g ∘ Ψ) D_iΦ^k`
(`IsLiftClassG.comp_spaceMap`).

Proof: for a smooth approximant `ψ` of `g`, `ψ ∘ Ψ` is only `C¹`; it is cut off
(`Krylov.cutoff`, errors `→ 0` by `tendsto_mul_cutoff_sub`, `tendsto_mul_small`) and then
mollified (`exists_smooth_approx_C1_support_dir`); the chain rule and the `L_p` bound for
composition with `Ψ` control the rest.

## References

* N. V. Krylov, *Lectures on Elliptic and Parabolic Equations in Sobolev Spaces*, GSM 96,
  Definition 2.2.1 and p. 51 (density by cut-off).
-/

@[expose] public section

namespace ReactionDiffusionLib.ParabolicOblique.ChangeOfVariables

open MeasureTheory Filter Topology Set Function Metric
  ReactionDiffusionLib.Krylov ReactionDiffusionLib.ParabolicOblique.BoundaryStraightening
open scoped ENNReal NNReal

variable {d : ℕ}

/-- The chain rule for `φ ∘ Ψ` along the time axis. -/
theorem fderiv_comp_spaceMap_dirT {φ : ℝ × (Fin d → ℝ) → ℂ} (hφ : Differentiable ℝ φ)
    {Φ : (Fin d → ℝ) → Fin d → ℝ} {DΦ : (Fin d → ℝ) → (Fin d → ℝ) →L[ℝ] (Fin d → ℝ)}
    (hΦ : ∀ x, HasFDerivAt Φ (DΦ x) x) (z : ℝ × (Fin d → ℝ)) :
    fderiv ℝ (fun z => φ (spaceMap Φ z)) z dirT = cDT φ (spaceMap Φ z) := by
  have hΨ : HasFDerivAt (spaceMap Φ)
      ((ContinuousLinearMap.fst ℝ ℝ (Fin d → ℝ)).prod
        ((DΦ z.2).comp (ContinuousLinearMap.snd ℝ ℝ (Fin d → ℝ)))) z :=
    (hasFDerivAt_fst).prodMk ((hΦ z.2).comp z hasFDerivAt_snd)
  have h := (hφ (spaceMap Φ z)).hasFDerivAt.comp z hΨ
  rw [show (fun z => φ (spaceMap Φ z)) = φ ∘ spaceMap Φ from rfl, h.fderiv]
  simp [cDT, dirT]

/-- The class `G` is closed under approximation within `1/n` by smooth functions. -/
theorem isLiftClassG_of_approx {p : ℝ≥0∞} {Q : Set (ℝ × (Fin d → ℝ))}
    {g gt : ℝ × (Fin d → ℝ) → ℂ} {gx : Fin d → ℝ × (Fin d → ℝ) → ℂ}
    (h0 : MemLp g p (volume.restrict Q)) (h1 : MemLp gt p (volume.restrict Q))
    (h2 : ∀ i, MemLp (gx i) p (volume.restrict Q))
    (happrox : ∀ n : ℕ, ∃ θ : ℝ × (Fin d → ℝ) → ℂ, ContDiff ℝ (⊤ : ℕ∞) θ ∧
      eLpNorm (θ - g) p (volume.restrict Q) ≤ (n : ℝ≥0∞)⁻¹ ∧
      eLpNorm (fun z => fderiv ℝ θ z (1, 0) - gt z) p (volume.restrict Q) ≤ (n : ℝ≥0∞)⁻¹ ∧
      ∀ i, eLpNorm (fun z => fderiv ℝ θ z (0, Pi.single i 1) - gx i z) p
        (volume.restrict Q) ≤ (n : ℝ≥0∞)⁻¹) :
    ParabolicOblique.IsLiftClassG p Q g gt gx := by
  choose θ hθ e0 e1 e2 using happrox
  have sq : ∀ {e : ℕ → ℝ≥0∞}, (∀ n, e n ≤ (n : ℝ≥0∞)⁻¹) → Tendsto e atTop (𝓝 0) := fun he =>
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      ENNReal.tendsto_inv_nat_nhds_zero (fun _ => zero_le) he
  exact ⟨h0, h1, h2, θ, hθ, sq e0, sq e1, fun i => sq fun n => e2 n i⟩

/-- The directions `dirT` (`none`) and `dirX i` (`some i`). -/
def dirTX : Option (Fin d) → ℝ × (Fin d → ℝ)
  | none => dirT
  | some i => dirX i

theorem norm_dirTX_le (a : Option (Fin d)) : ‖(dirTX a : ℝ × (Fin d → ℝ))‖ ≤ 1 := by
  cases a with
  | none => exact norm_dirT_le
  | some i => exact norm_dirX_le i

/-- **Cut-off and mollification of a `C¹` function**: if `F` is `C¹` with `F` and its first
derivatives in `L_p(μ)`, `μ = volume.restrict Q`, it is approximated by `C^∞` functions with
these derivatives. -/
theorem exists_smooth_approx_C1 {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp : p ≠ ∞)
    {Q : Set (ℝ × (Fin d → ℝ))} {F : ℝ × (Fin d → ℝ) → ℂ} (hF : ContDiff ℝ 1 F)
    (hF0 : MemLp F p (volume.restrict Q))
    (hF1 : ∀ a, MemLp (fun z => fderiv ℝ F z (dirTX a)) p (volume.restrict Q))
    {δ : ℝ≥0∞} (hδ : 0 < δ) :
    ∃ θ : ℝ × (Fin d → ℝ) → ℂ, ContDiff ℝ (⊤ : ℕ∞) θ ∧
      eLpNorm (θ - F) p (volume.restrict Q) ≤ δ + δ ∧
      ∀ a, eLpNorm (fun z => fderiv ℝ θ z (dirTX a) - fderiv ℝ F z (dirTX a)) p
        (volume.restrict Q) ≤ δ + δ := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp1).ne'
  obtain ⟨C, hC0, hC⟩ := cutoff_props (d := d)
  set χ : ℕ → ℝ × (Fin d → ℝ) → ℝ := fun k => cutoff (d := d) (scale k)
  have hχ : ∀ k, IsC2Bdd (χ k) := fun k => (hC _ (scale_pos k).le).1
  have hχd : ∀ k, Differentiable ℝ (χ k) := fun k => (hχ k).1.differentiable (by norm_num)
  have hFd : Differentiable ℝ F := hF.differentiable one_ne_zero
  set G : ℕ → ℝ × (Fin d → ℝ) → ℂ := fun k z => F z * χ k z
  have hG1 : ∀ k, ContDiff ℝ 1 (G k) := fun k =>
    hF.mul (Complex.ofRealCLM.contDiff.comp ((hχ k).1.of_le (by norm_num)))
  have hGc : ∀ k, HasCompactSupport (G k) := fun k => by
    refine HasCompactSupport.intro (isCompact_closedBall 0 (2 / scale k)) fun z hz => ?_
    rw [mem_closedBall, dist_zero_right, not_le] at hz
    have h2 : ‖scale k • z‖ ≥ 2 := by
      rw [norm_smul, Real.norm_of_nonneg (scale_pos k).le]
      have := (div_lt_iff₀' (scale_pos k)).1 hz
      linarith
    simp [G, χ, (hC _ (scale_pos k).le).2.2.2.1 z h2]
  have hGd : ∀ k z w, fderiv ℝ (G k) z w =
      fderiv ℝ F z w * χ k z + F z * (fderiv ℝ (χ k) z w : ℂ) := by
    intro k z w
    have h := (hFd z).hasFDerivAt.mul
      ((Complex.ofRealCLM.hasFDerivAt).comp z (hχd k z).hasFDerivAt)
    rw [show G k = F * (Complex.ofRealCLM ∘ χ k) from rfl, h.fderiv]
    simp only [add_apply, smul_apply, smul_eq_mul,
      ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply, Function.comp_apply]
    ring
  -- cut-off errors
  have c0 := tendsto_mul_cutoff_sub (μ := volume.restrict Q) hp0 hp hF0
  have c1 : ∀ a, Tendsto (fun k => eLpNorm (fun z => fderiv ℝ (G k) z (dirTX a) -
      fderiv ℝ F z (dirTX a)) p (volume.restrict Q)) atTop (𝓝 0) := by
    intro a
    have t1 := tendsto_mul_cutoff_sub (μ := volume.restrict Q) hp0 hp (hF1 a)
    have hb : ∀ k z, |fderiv ℝ (χ k) z (dirTX a)| ≤ scale k * C := fun k z => by
      cases a with
      | none => exact (hC _ (scale_pos k).le).2.2.2.2.1 z
      | some i => exact (hC _ (scale_pos k).le).2.2.2.2.2.1 i z
    have t2 := tendsto_mul_small (μ := volume.restrict Q) hp0 hp hF0
      (ψ := fun k z => fderiv ℝ (χ k) z (dirTX a))
      (fun k => ((hχ k).1.continuous_fderiv (by norm_num)).clm_apply continuous_const) hC0 hb
    have t3 := (t1.add t2)
    rw [add_zero] at t3
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds t3 (fun _ => zero_le)
      fun k => ?_
    have e : (fun z => fderiv ℝ (G k) z (dirTX a) - fderiv ℝ F z (dirTX a)) =
        (fun z => fderiv ℝ F z (dirTX a) * χ k z - fderiv ℝ F z (dirTX a)) +
          fun z => F z * (fderiv ℝ (χ k) z (dirTX a) : ℂ) := by
      funext z; simp only [hGd, Pi.add_apply]; ring
    rw [e]
    exact eLpNorm_add_le hp1
  have hδ2 : ∀ᶠ k in atTop, eLpNorm (G k - F) p (volume.restrict Q) ≤ δ ∧
      ∀ a, eLpNorm (fun z => fderiv ℝ (G k) z (dirTX a) - fderiv ℝ F z (dirTX a)) p
        (volume.restrict Q) ≤ δ := by
    refine (ENNReal.tendsto_nhds_zero.1 c0 δ hδ).and
      (eventually_all.2 fun a => ENNReal.tendsto_nhds_zero.1 (c1 a) δ hδ) |>.mono ?_
    intro k ⟨hk0, hk1⟩
    exact ⟨by simpa [G, Pi.sub_def] using hk0, hk1⟩
  obtain ⟨k, hk0, hk1⟩ := hδ2.exists
  obtain ⟨θ, hθ, -, -, hθ0, hθ1⟩ := exists_smooth_approx_C1_support_dir hp1 hp (hG1 k)
    (hGc k) isOpen_univ (subset_univ _) dirTX norm_dirTX_le hδ
  refine ⟨θ, hθ, ?_, fun a => ?_⟩
  · have e : θ - F = (θ - G k) + (G k - F) := by abel
    rw [e]
    refine (eLpNorm_add_le hp1).trans (add_le_add ?_ hk0)
    exact (eLpNorm_mono_measure _ (Measure.restrict_mono (subset_univ Q) le_rfl)).trans
      (by simpa using hθ0)
  · have e : (fun z => fderiv ℝ θ z (dirTX a) - fderiv ℝ F z (dirTX a)) =
        (fun z => fderiv ℝ θ z (dirTX a) - fderiv ℝ (G k) z (dirTX a)) +
          (fun z => fderiv ℝ (G k) z (dirTX a) - fderiv ℝ F z (dirTX a)) := by
      funext z; simp
    rw [e]
    refine (eLpNorm_add_le hp1).trans (add_le_add ?_ (hk1 a))
    exact (eLpNorm_mono_measure _ (Measure.restrict_mono (subset_univ Q) le_rfl)).trans
      (by simpa using hθ1 a)

/-- **Transport of the class `G`.** -/
theorem IsLiftClassG.comp_spaceMap {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp : p ≠ ∞)
    {Q : Set (ℝ × (Fin d → ℝ))} (hQ : MeasurableSet Q) {g gt : ℝ × (Fin d → ℝ) → ℂ}
    {gx : Fin d → ℝ × (Fin d → ℝ) → ℂ} (hg : ParabolicOblique.IsLiftClassG p Q g gt gx)
    {Φ : (Fin d → ℝ) → Fin d → ℝ} {DΦ : (Fin d → ℝ) → (Fin d → ℝ) →L[ℝ] (Fin d → ℝ)}
    {K L : ℝ≥0} {M : ℝ} (hΦ : ∀ x, HasFDerivAt Φ (DΦ x) x) (hDΦ : LipschitzWith K DΦ)
    (hM : ∀ x, ‖DΦ x‖ ≤ M) (hanti : AntilipschitzWith L Φ) :
    ParabolicOblique.IsLiftClassG p (spaceMap Φ ⁻¹' Q) (fun z => g (spaceMap Φ z))
      (fun z => gt (spaceMap Φ z)) (chainDX gx Φ DΦ) := by
  obtain ⟨hg0, hg1, hg2, ψ, hψ, l0, l1, l2⟩ := hg
  have hΦc : Continuous Φ := continuous_iff_continuousAt.2 fun x => (hΦ x).continuousAt
  have hΦm : Measurable Φ := hΦc.measurable
  have hfd : fderiv ℝ Φ = DΦ := funext fun x => (hΦ x).fderiv
  have hΦ1 : ContDiff ℝ 1 Φ := contDiff_one_iff_fderiv.2
    ⟨fun x => (hΦ x).differentiableAt, by rw [hfd]; exact hDΦ.continuous⟩
  have hΨ1 : ContDiff ℝ 1 (spaceMap Φ) := contDiff_fst.prodMk (hΦ1.comp contDiff_snd)
  have hdP : ∀ i k z, |dPhi DΦ i k (z : ℝ × (Fin d → ℝ)).2| ≤ M.toNNReal := fun i k z =>
    (abs_dPhi_le hM i k z.2).trans (Real.le_coe_toNNReal M)
  have hdPm : ∀ i k, Measurable fun z : ℝ × (Fin d → ℝ) => dPhi DΦ i k z.2 := fun i k =>
    (continuous_dPhi hDΦ.continuous i k).measurable
  set μ' := volume.restrict (spaceMap Φ ⁻¹' Q)
  set F : ℕ → ℝ × (Fin d → ℝ) → ℂ := fun n z => ψ n (spaceMap Φ z) with hF_def
  have hF1 : ∀ n, ContDiff ℝ 1 (F n) := fun n => ((hψ n).of_le (by simp)).comp hΨ1
  have hψd : ∀ n, Differentiable ℝ (ψ n) := fun n => (hψ n).differentiable (by simp)
  -- convergence of the composed approximants
  have E0 : Tendsto (fun n => eLpNorm (F n - fun z => g (spaceMap Φ z)) p μ') atTop (𝓝 0) := by
    have h1 := tendsto_eLpNorm_comp_mul hΦm hanti hQ hp (f := fun n => ψ n - g)
      (fun n => ((hψ n).continuous.aestronglyMeasurable.sub hg0.aestronglyMeasurable)) l0
      (c := fun _ => 1) (B := 1) measurable_const (fun _ => by simp)
    refine h1.congr fun n => ?_
    congr 1
    funext z
    simp [hF_def]
  have E1 : Tendsto (fun n => eLpNorm (fun z => fderiv ℝ (F n) z dirT - gt (spaceMap Φ z)) p
      μ') atTop (𝓝 0) := by
    have h1 := tendsto_eLpNorm_comp_mul hΦm hanti hQ hp
      (f := fun n z => fderiv ℝ (ψ n) z (1, 0) - gt z)
      (fun n => (((hψ n).continuous_fderiv (by simp)).clm_apply continuous_const
        |>.aestronglyMeasurable.sub hg1.aestronglyMeasurable)) l1
      (c := fun _ => 1) (B := 1) measurable_const (fun _ => by simp)
    refine h1.congr fun n => ?_
    congr 1
    funext z
    rw [hF_def]
    simp only [Complex.ofReal_one, mul_one]
    rw [fderiv_comp_spaceMap_dirT (hψd n) hΦ]
    rfl
  have E2 : ∀ i, Tendsto (fun n => eLpNorm (fun z => fderiv ℝ (F n) z (0, Pi.single i 1) -
      chainDX gx Φ DΦ i z) p μ') atTop (𝓝 0) := by
    intro i
    have h1 := tendsto_eLpNorm_finset_sum hp1 Finset.univ
      (g := fun k n z => (cDX (ψ n) k - gx k) (spaceMap Φ z) * dPhi DΦ i k z.2)
      fun k _ => tendsto_eLpNorm_comp_mul hΦm hanti hQ hp
        (fun n => (differentiable_cDX ((hψ n).of_le (by simp)) k).continuous.aestronglyMeasurable
          |>.sub (hg2 k).aestronglyMeasurable) (l2 k) (hdPm i k) (hdP i k)
    refine h1.congr fun n => ?_
    congr 1
    funext z
    rw [hF_def]
    simp only
    rw [fderiv_comp_spaceMap_dirX (hψd n) hΦ]
    simp only [chainDX, Finset.sum_apply, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]
  -- the limits belong to `L_p`
  have hG0 : MemLp (fun z => g (spaceMap Φ z)) p μ' := MemLp.comp_spaceMap hΦm hanti hQ hp hg0
  have hG1 : MemLp (fun z => gt (spaceMap Φ z)) p μ' := MemLp.comp_spaceMap hΦm hanti hQ hp hg1
  have hG2 : ∀ i, MemLp (chainDX gx Φ DΦ i) p μ' := by
    intro i
    have e : chainDX gx Φ DΦ i = ∑ k, fun z => gx k (spaceMap Φ z) * dPhi DΦ i k z.2 := by
      funext z; simp [chainDX, Finset.sum_apply]
    rw [e]
    exact memLp_iff.2 ((eLpNorm_sum_le hp1).trans_lt (ENNReal.sum_lt_top.2 fun k _ =>
      (memLp_mul_ofReal (MemLp.comp_spaceMap hΦm hanti hQ hp (hg2 k))
        (hdPm i k).aestronglyMeasurable (Eventually.of_forall (hdP i k))).eLpNorm_lt_top))
  refine isLiftClassG_of_approx hG0 hG1 hG2 fun n => ?_
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact ⟨0, contDiff_const, by simp, by simp, fun i => by simp⟩
  set η : ℝ≥0∞ := (n : ℝ≥0∞)⁻¹ / 2
  have hninv : (n : ℝ≥0∞)⁻¹ ≠ ∞ := ENNReal.inv_ne_top.2 (Nat.cast_ne_zero.2 hn.ne')
  have hη : 0 < η := ENNReal.half_pos (ENNReal.inv_ne_zero.2 (ENNReal.natCast_ne_top n))
  have hηt : η ≠ ∞ := ENNReal.div_ne_top hninv two_ne_zero
  obtain ⟨m, ⟨hm0, hm1⟩, hm2⟩ := (((ENNReal.tendsto_nhds_zero.1 E0 η hη).and
    (ENNReal.tendsto_nhds_zero.1 E1 η hη)).and
    (eventually_all.2 fun i => ENNReal.tendsto_nhds_zero.1 (E2 i) η hη)).exists
  have memOf : ∀ {f h : ℝ × (Fin d → ℝ) → ℂ}, eLpNorm (f - h) p μ' ≤ η → MemLp h p μ' →
      MemLp f p μ' := fun {f h} hle hh => by
    have h1 : MemLp (f - h) p μ' := memLp_iff.2 (hle.trans_lt hηt.lt_top)
    simpa using h1.add hh
  have hFm0 : MemLp (F m) p μ' := memOf hm0 hG0
  have hFm1 : ∀ a, MemLp (fun z => fderiv ℝ (F m) z (dirTX a)) p μ' := by
    intro a
    cases a with
    | none => exact memOf (h := fun z => gt (spaceMap Φ z)) hm1 hG1
    | some i => exact memOf (h := chainDX gx Φ DΦ i) (hm2 i) (hG2 i)
  obtain ⟨θ, hθ, hθ0, hθ1⟩ := exists_smooth_approx_C1 hp1 hp (hF1 m) hFm0 hFm1
    (ENNReal.half_pos hη.ne')
  have hsum : η / 2 + η / 2 + η = (n : ℝ≥0∞)⁻¹ := by
    rw [ENNReal.add_halves, ENNReal.add_halves]
  refine ⟨θ, hθ, ?_, ?_, fun i => ?_⟩
  · have e : θ - (fun z => g (spaceMap Φ z)) =
        (θ - F m) + (F m - fun z => g (spaceMap Φ z)) := by abel
    rw [e, ← hsum]
    exact (eLpNorm_add_le hp1).trans (add_le_add hθ0 hm0)
  · have e : (fun z => fderiv ℝ θ z (1, 0) - gt (spaceMap Φ z)) =
        (fun z => fderiv ℝ θ z (dirTX none) - fderiv ℝ (F m) z (dirTX none)) +
          (fun z => fderiv ℝ (F m) z dirT - gt (spaceMap Φ z)) := by
      funext z; simp only [Pi.add_apply, dirTX, dirT]; ring
    rw [e, ← hsum]
    exact (eLpNorm_add_le hp1).trans (add_le_add (hθ1 none) hm1)
  · have e : (fun z => fderiv ℝ θ z (0, Pi.single i 1) - chainDX gx Φ DΦ i z) =
        (fun z => fderiv ℝ θ z (dirTX (some i)) - fderiv ℝ (F m) z (dirTX (some i))) +
          (fun z => fderiv ℝ (F m) z (0, Pi.single i 1) - chainDX gx Φ DΦ i z) := by
      funext z; simp only [Pi.add_apply, dirTX, dirX]; ring
    rw [e, ← hsum]
    exact (eLpNorm_add_le hp1).trans (add_le_add (hθ1 (some i)) (hm2 i))

end ReactionDiffusionLib.ParabolicOblique.ChangeOfVariables
