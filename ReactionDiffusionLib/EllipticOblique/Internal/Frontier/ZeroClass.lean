/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.EllipticOblique.Internal.Frontier.Mollify
public import ReactionDiffusionLib.EllipticOblique.IsW1pZeroOn

/-!
# The class `W̊^1_p(Ω)`: closure properties and compactly supported functions

For `IsW1pZeroOn p Ω` (smooth compactly supported approximants in `Ω`):
* `IsW1pZeroOnWith p Ω h Dh`: the approximation property with prescribed derivatives `Dh`;
* closure under `L_p(Ω)`-limits of the function and its derivatives
  (`isW1pZeroOnWith_of_approx`), under sums (`IsW1pZeroOn.add`, `isW1pZeroOn_finsetSum`) and
  under a.e. equality on `Ω` (`IsW1pZeroOn.congr_ae`);
* a function with compact support in `Ω` and continuous partial derivatives on `Ω` belongs to
  the class, with those derivatives (`isW1pZeroOnWith_of_compactSupport`), by mollification.

## References

* N. V. Krylov, *Lectures on Elliptic and Parabolic Equations in Sobolev Spaces*, GSM 96,
  Definition 8.1.1 (the space `W̊^1_p(Ω)`).
* D. Gilbarg, N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*, §7.5.
-/

@[expose] public section

namespace ReactionDiffusionLib.EllipticOblique.Internal

open MeasureTheory Filter Topology Set Function Metric
open scoped ENNReal NNReal

/-- Dominated convergence in `L_p` (`0 < p < ∞`) on a finite measure with a uniform bound. -/
theorem tendsto_eLpNorm_of_bound {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsFiniteMeasure μ] {p : ℝ≥0∞} (hp0 : p ≠ 0) (hp : p ≠ ∞) {f : ℕ → α → ℂ}
    (hf : ∀ n, AEStronglyMeasurable (f n) μ) {B : ℝ} (hB : ∀ n, ∀ᵐ a ∂μ, ‖f n a‖ ≤ B)
    (hlim : ∀ᵐ a ∂μ, Tendsto (fun n => f n a) atTop (𝓝 0)) :
    Tendsto (fun n => eLpNorm (f n) p μ) atTop (𝓝 0) := by
  have hpr : 0 < p.toReal := ENNReal.toReal_pos hp0 hp
  have heq : ∀ n, eLpNorm (f n) p μ = (∫⁻ a, ‖f n a‖ₑ ^ p.toReal ∂μ) ^ (1 / p.toReal) :=
    fun n => eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp (hf n)
  simp_rw [heq]
  have hfin : ∫⁻ _a, ENNReal.ofReal B ^ p.toReal ∂μ ≠ ∞ := by
    rw [lintegral_const]
    exact ENNReal.mul_ne_top (by simp [ENNReal.rpow_eq_top_iff]) (measure_ne_top μ _)
  have hlint : Tendsto (fun n => ∫⁻ a, ‖f n a‖ₑ ^ p.toReal ∂μ) atTop (𝓝 0) := by
    have h := tendsto_lintegral_of_dominated_convergence' (μ := μ)
      (F := fun n a => ‖f n a‖ₑ ^ p.toReal) (f := fun _ => 0)
      (fun _ => ENNReal.ofReal B ^ p.toReal) (fun n => ((hf n).eNorm).pow_const _)
      (fun n => ?_) hfin ?_
    · simpa using h
    · filter_upwards [hB n] with a ha
      refine ENNReal.rpow_le_rpow ?_ hpr.le
      rw [← ofReal_norm]
      exact ENNReal.ofReal_le_ofReal ha
    · filter_upwards [hlim] with a ha
      have h1' := ha.eNorm
      rw [eNorm_zero] at h1'
      have h2 := (ENNReal.continuous_rpow_const (y := p.toReal)).tendsto 0 |>.comp h1'
      rw [ENNReal.zero_rpow_of_pos hpr] at h2
      exact h2
  have h3 := (ENNReal.continuous_rpow_const (y := 1 / p.toReal)).tendsto 0 |>.comp hlint
  rw [ENNReal.zero_rpow_of_pos (by positivity : 0 < 1 / p.toReal)] at h3
  exact h3

variable {d : ℕ}

/-- `h ∈ W̊^1_p(Ω)` with derivatives `Dh`: smooth functions with compact support in `Ω`
converge to `h` in `L_p(Ω)`, with first derivatives converging to `Dh i`. -/
def IsW1pZeroOnWith (p : ℝ≥0∞) (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (h : EuclideanSpace ℝ (Fin d) → ℂ) (Dh : Fin d → EuclideanSpace ℝ (Fin d) → ℂ) : Prop :=
  ∃ φ : ℕ → EuclideanSpace ℝ (Fin d) → ℂ,
    (∀ n, ContDiff ℝ (⊤ : ℕ∞) (φ n) ∧ HasCompactSupport (φ n) ∧ tsupport (φ n) ⊆ Ω) ∧
    Tendsto (fun n => eLpNorm (φ n - h) p (volume.restrict Ω)) atTop (𝓝 0) ∧
    ∀ i, Tendsto (fun n => eLpNorm (fun x =>
      fderiv ℝ (φ n) x (EuclideanSpace.single i 1) - Dh i x) p (volume.restrict Ω))
      atTop (𝓝 0)

variable {p : ℝ≥0∞} {Ω : Set (EuclideanSpace ℝ (Fin d))}

theorem IsW1pZeroOnWith.isW1pZeroOn {h : EuclideanSpace ℝ (Fin d) → ℂ}
    {Dh : Fin d → EuclideanSpace ℝ (Fin d) → ℂ} (hW : IsW1pZeroOnWith p Ω h Dh)
    (hh : MemLp h p (volume.restrict Ω)) (hDh : ∀ i, MemLp (Dh i) p (volume.restrict Ω)) :
    IsW1pZeroOn p Ω h := by
  obtain ⟨φ, hφ, h1, h2⟩ := hW
  exact ⟨hh, Dh, φ, hDh, hφ, h1, h2⟩

theorem IsW1pZeroOn.exists_with {h : EuclideanSpace ℝ (Fin d) → ℂ} (hW : IsW1pZeroOn p Ω h) :
    ∃ Dh : Fin d → EuclideanSpace ℝ (Fin d) → ℂ,
      (∀ i, MemLp (Dh i) p (volume.restrict Ω)) ∧ IsW1pZeroOnWith p Ω h Dh := by
  obtain ⟨_, Dh, φ, hDh, hφ, h1, h2⟩ := hW
  exact ⟨Dh, hDh, φ, hφ, h1, h2⟩

theorem continuous_fderiv_apply_of_contDiff {φ : EuclideanSpace ℝ (Fin d) → ℂ}
    (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (v : EuclideanSpace ℝ (Fin d)) :
    Continuous fun x => fderiv ℝ φ x v :=
  (hφ.continuous_fderiv (by simp)).clm_apply continuous_const

/-- Closure of `W̊^1_p(Ω)` (with derivatives) under `L_p(Ω)`-limits. -/
theorem isW1pZeroOnWith_of_approx (hp1 : 1 ≤ p) {h : EuclideanSpace ℝ (Fin d) → ℂ}
    {Dh : Fin d → EuclideanSpace ℝ (Fin d) → ℂ}
    (happrox : ∀ ε : ℝ≥0∞, 0 < ε → ∃ (h' : EuclideanSpace ℝ (Fin d) → ℂ)
      (Dh' : Fin d → EuclideanSpace ℝ (Fin d) → ℂ), IsW1pZeroOnWith p Ω h' Dh' ∧
      eLpNorm (h' - h) p (volume.restrict Ω) ≤ ε ∧
      ∀ i, eLpNorm (Dh' i - Dh i) p (volume.restrict Ω) ≤ ε) :
    IsW1pZeroOnWith p Ω h Dh := by
  set μ := volume.restrict Ω
  have key : ∀ N : ℕ, ∃ ψ : EuclideanSpace ℝ (Fin d) → ℂ,
      (ContDiff ℝ (⊤ : ℕ∞) ψ ∧ HasCompactSupport ψ ∧ tsupport ψ ⊆ Ω) ∧
      eLpNorm (ψ - h) p μ ≤ 2 * (N : ℝ≥0∞)⁻¹ ∧
      ∀ i, eLpNorm (fun x => fderiv ℝ ψ x (EuclideanSpace.single i 1) - Dh i x) p μ ≤
        2 * (N : ℝ≥0∞)⁻¹ := by
    intro N
    have hq : 0 < (N : ℝ≥0∞)⁻¹ := ENNReal.inv_pos.2 (ENNReal.natCast_ne_top N)
    obtain ⟨h', Dh', ⟨φ, hφ, h1, h2⟩, e1, e2⟩ := happrox _ hq
    obtain ⟨n, hn1, hn2⟩ := ((ENNReal.tendsto_nhds_zero.1 h1 _ hq).and
      (eventually_all.2 fun i => ENNReal.tendsto_nhds_zero.1 (h2 i) _ hq)).exists
    refine ⟨φ n, hφ n, ?_, fun i => ?_⟩
    · have hφm : AEStronglyMeasurable (φ n) μ := (hφ n).1.continuous.aestronglyMeasurable
      calc eLpNorm (φ n - h) p μ = eLpNorm ((φ n - h') + (h' - h)) p μ := by
            congr 1; abel
        _ ≤ eLpNorm (φ n - h') p μ + eLpNorm (h' - h) p μ :=
            eLpNorm_add_le hp1
        _ ≤ (N : ℝ≥0∞)⁻¹ + (N : ℝ≥0∞)⁻¹ := add_le_add hn1 e1
        _ = 2 * (N : ℝ≥0∞)⁻¹ := (two_mul _).symm
    · have hdm : AEStronglyMeasurable
          (fun x => fderiv ℝ (φ n) x (EuclideanSpace.single i 1)) μ :=
        (continuous_fderiv_apply_of_contDiff (hφ n).1 _).aestronglyMeasurable
      calc eLpNorm (fun x => fderiv ℝ (φ n) x (EuclideanSpace.single i 1) - Dh i x) p μ =
            eLpNorm ((fun x => fderiv ℝ (φ n) x (EuclideanSpace.single i 1) - Dh' i x) +
              (Dh' i - Dh i)) p μ := by
            congr 1; funext x; simp only [Pi.add_apply, Pi.sub_apply]; abel
        _ ≤ eLpNorm (fun x => fderiv ℝ (φ n) x (EuclideanSpace.single i 1) - Dh' i x) p μ +
            eLpNorm (Dh' i - Dh i) p μ :=
            eLpNorm_add_le hp1
        _ ≤ (N : ℝ≥0∞)⁻¹ + (N : ℝ≥0∞)⁻¹ := add_le_add (hn2 i) (e2 i)
        _ = 2 * (N : ℝ≥0∞)⁻¹ := (two_mul _).symm
  choose ψ hψ h1 h2 using key
  have hlim : Tendsto (fun n : ℕ => 2 * (n : ℝ≥0∞)⁻¹) atTop (𝓝 0) := by
    simpa using ENNReal.Tendsto.const_mul ENNReal.tendsto_inv_nat_nhds_zero
      (Or.inr ENNReal.ofNat_ne_top)
  exact ⟨ψ, hψ, tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
    (fun n => bot_le) h1, fun i => tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    hlim (fun n => bot_le) fun n => h2 n i⟩

theorem IsW1pZeroOnWith.add (hp1 : 1 ≤ p) {f g : EuclideanSpace ℝ (Fin d) → ℂ}
    {Df Dg : Fin d → EuclideanSpace ℝ (Fin d) → ℂ} (hfW : IsW1pZeroOnWith p Ω f Df)
    (hgW : IsW1pZeroOnWith p Ω g Dg) :
    IsW1pZeroOnWith p Ω (fun x => f x + g x) (fun i x => Df i x + Dg i x) := by
  set μ := volume.restrict Ω
  obtain ⟨φ, hφ, hφ1, hφ2⟩ := hfW
  obtain ⟨ψ, hψ, hψ1, hψ2⟩ := hgW
  refine ⟨fun n => φ n + ψ n, fun n => ⟨(hφ n).1.add (hψ n).1, (hφ n).2.1.add (hψ n).2.1,
    (tsupport_add _ _).trans (union_subset (hφ n).2.2 (hψ n).2.2)⟩, ?_, fun i => ?_⟩
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa using hφ1.add hψ1) (fun n => bot_le) fun n => ?_
    have hφm : AEStronglyMeasurable (φ n) μ := (hφ n).1.continuous.aestronglyMeasurable
    have hψm : AEStronglyMeasurable (ψ n) μ := (hψ n).1.continuous.aestronglyMeasurable
    calc eLpNorm ((φ n + ψ n) - fun x => f x + g x) p μ =
          eLpNorm ((φ n - f) + (ψ n - g)) p μ := by
          congr 1; funext x; simp only [Pi.add_apply, Pi.sub_apply]; abel
      _ ≤ _ := eLpNorm_add_le hp1
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa using (hφ2 i).add (hψ2 i)) (fun n => bot_le) fun n => ?_
    have hφm := (continuous_fderiv_apply_of_contDiff (hφ n).1
      (EuclideanSpace.single i 1)).aestronglyMeasurable (μ := μ)
    have hψm := (continuous_fderiv_apply_of_contDiff (hψ n).1
      (EuclideanSpace.single i 1)).aestronglyMeasurable (μ := μ)
    calc eLpNorm (fun x => fderiv ℝ (φ n + ψ n) x (EuclideanSpace.single i 1) -
          (Df i x + Dg i x)) p μ =
          eLpNorm ((fun x => fderiv ℝ (φ n) x (EuclideanSpace.single i 1) - Df i x) +
            (fun x => fderiv ℝ (ψ n) x (EuclideanSpace.single i 1) - Dg i x)) p μ := by
          congr 1; funext x
          rw [fderiv_add ((hφ n).1.differentiable (by simp) x)
            ((hψ n).1.differentiable (by simp) x)]
          simp only [Pi.add_apply, add_apply]; abel
      _ ≤ _ := eLpNorm_add_le hp1

theorem IsW1pZeroOn.add (hp1 : 1 ≤ p) {f g : EuclideanSpace ℝ (Fin d) → ℂ}
    (hf : IsW1pZeroOn p Ω f) (hg : IsW1pZeroOn p Ω g) :
    IsW1pZeroOn p Ω (fun x => f x + g x) := by
  obtain ⟨Df, hDf, hfW⟩ := IsW1pZeroOn.exists_with hf
  obtain ⟨Dg, hDg, hgW⟩ := IsW1pZeroOn.exists_with hg
  exact (hfW.add hp1 hgW).isW1pZeroOn
    (hf.1.add hg.1) fun i => (hDf i).add (hDg i)

theorem isW1pZeroOn_zero : IsW1pZeroOn p Ω (fun _ => 0) := by
  refine ⟨MemLp.zero' , fun _ _ => 0, fun _ _ => 0, fun _ => MemLp.zero', fun _ =>
    ⟨contDiff_const, HasCompactSupport.zero, by simp [tsupport]⟩, ?_, fun i => ?_⟩
  · simp
  · simp

theorem isW1pZeroOn_finsetSum (hp1 : 1 ≤ p) {ι : Type*} (s : Finset ι)
    {f : ι → EuclideanSpace ℝ (Fin d) → ℂ} (hf : ∀ i ∈ s, IsW1pZeroOn p Ω (f i)) :
    IsW1pZeroOn p Ω (fun x => ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (isW1pZeroOn_zero (p := p) (Ω := Ω))
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact IsW1pZeroOn.add hp1 (hf a (Finset.mem_insert_self a s))
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

theorem IsW1pZeroOn.congr_ae {f g : EuclideanSpace ℝ (Fin d) → ℂ} (hf : IsW1pZeroOn p Ω f)
    (hfg : f =ᵐ[volume.restrict Ω] g) : IsW1pZeroOn p Ω g := by
  obtain ⟨hfm, Dh, φ, hDh, hφ, h1, h2⟩ := hf
  refine ⟨hfm.ae_eq hfg, Dh, φ, hDh, hφ, ?_, h2⟩
  refine h1.congr fun n => eLpNorm_congr_ae ?_
  filter_upwards [hfg] with x hx
  simp [hx]

/-- A function with compact support `K ⊆ Ω` and continuous partial derivatives on `Ω` lies in
`W̊^1_p(Ω)`, with these derivatives (mollification). -/
theorem isW1pZeroOnWith_of_compactSupport (hΩ : IsOpen Ω) (hΩf : volume Ω ≠ ∞)
    (hp1 : 1 ≤ p) (hp : p ≠ ∞) {K : Set (EuclideanSpace ℝ (Fin d))} (hK : IsCompact K)
    (hKΩ : K ⊆ Ω) {F : EuclideanSpace ℝ (Fin d) → ℂ} {F' : Fin d → EuclideanSpace ℝ (Fin d) → ℂ}
    (hF0 : ∀ x ∉ K, F x = 0)
    (hFd : ∀ i, ∀ x ∈ Ω,
      HasDerivAt (fun s : ℝ => F (x + s • EuclideanSpace.single i 1)) (F' i x) 0)
    (hFc : ContinuousOn F Ω) (hF'c : ∀ i, ContinuousOn (F' i) Ω) :
    IsW1pZeroOnWith p Ω F F' := by
  classical
  set μ := volume.restrict Ω
  have : IsFiniteMeasure μ := isFiniteMeasure_restrict.2 hΩf
  have hp0 : p ≠ 0 := (lt_of_lt_of_le zero_lt_one hp1).ne'
  have hKc : IsClosed K := hK.isClosed
  have hFnear : ∀ x ∉ K, F =ᶠ[𝓝 x] fun _ => 0 := fun x hx => by
    filter_upwards [hKc.isOpen_compl.mem_nhds hx] with y hy using hF0 y hy
  have hline : ∀ (x v : EuclideanSpace ℝ (Fin d)),
      Tendsto (fun s : ℝ => x + s • v) (𝓝 0) (𝓝 x) := fun x v => by
    have : Continuous fun s : ℝ => x + s • v := by fun_prop
    simpa using this.tendsto 0
  have hFcont : Continuous F := continuous_iff_continuousAt.2 fun x => by
    by_cases hx : x ∈ Ω
    · exact hFc.continuousAt (hΩ.mem_nhds hx)
    · exact (continuousAt_const (y := (0 : ℂ))).congr (hFnear x fun h => hx (hKΩ h)).symm
  have hzero : ∀ i, ∀ x ∉ K,
      HasDerivAt (fun s : ℝ => F (x + s • EuclideanSpace.single i 1)) 0 0 := fun i x hx => by
    refine (hasDerivAt_const (0 : ℝ) (0 : ℂ)).congr_of_eventuallyEq ?_
    exact (hFnear x hx).comp_tendsto (hline x _)
  set G : Fin d → EuclideanSpace ℝ (Fin d) → ℂ := fun i x => if x ∈ Ω then F' i x else 0
    with hG_def
  have hF'0 : ∀ i, ∀ x ∈ Ω, x ∉ K → F' i x = 0 := fun i x hx hxK =>
    (hFd i x hx).unique (hzero i x hxK)
  have hG0 : ∀ i, ∀ x ∉ K, G i x = 0 := fun i x hx => by
    by_cases hxΩ : x ∈ Ω
    · simp [hG_def, hxΩ, hF'0 i x hxΩ hx]
    · simp [hG_def, hxΩ]
  have hGd : ∀ i x, HasDerivAt (fun s : ℝ => F (x + s • EuclideanSpace.single i 1)) (G i x) 0 :=
    fun i x => by
      by_cases hxK : x ∈ K
      · simpa [hG_def, hKΩ hxK] using hFd i x (hKΩ hxK)
      · rw [hG0 i x hxK]; exact hzero i x hxK
  have hGcont : ∀ i, Continuous (G i) := fun i => continuous_iff_continuousAt.2 fun x => by
    by_cases hx : x ∈ Ω
    · refine ((hF'c i).continuousAt (hΩ.mem_nhds hx)).congr ?_
      filter_upwards [hΩ.mem_nhds hx] with y hy
      simp [hG_def, hy]
    · refine (continuousAt_const (y := (0 : ℂ))).congr ?_
      filter_upwards [hKc.isOpen_compl.mem_nhds fun h => hx (hKΩ h)] with y hy
      exact (hG0 i y hy).symm
  have hFs : HasCompactSupport F := HasCompactSupport.intro hK hF0
  have hGs : ∀ i, HasCompactSupport (G i) := fun i => HasCompactSupport.intro hK (hG0 i)
  obtain ⟨CF, hCF⟩ := hFcont.bounded_above_of_compact_support hFs
  have hCG : ∀ i, ∃ C, ∀ x, ‖G i x‖ ≤ C := fun i =>
    (hGcont i).bounded_above_of_compact_support (hGs i)
  choose CG hCG using hCG
  set B : Fin d → ℝ := fun i => max 0 (CG i) with hB_def
  have hB0 : ∀ i, 0 ≤ B i := fun i => le_max_left _ _
  have hGB : ∀ i x, ‖G i x‖ ≤ B i := fun i x => (hCG i x).trans (le_max_right _ _)
  have hlip : ∀ i z (s s' : ℝ), ‖F (z + s • EuclideanSpace.single i 1) -
      F (z + s' • EuclideanSpace.single i 1)‖ ≤ B i * |s - s'| := fun i z s s' => by
    set e : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single i 1
    have hder : ∀ t : ℝ, HasDerivAt (fun s : ℝ => F (z + s • e)) (G i (z + t • e)) t := by
      intro t
      have h1 := hGd i (z + t • e)
      have h2 : HasDerivAt (fun s : ℝ => s - t) 1 t := (hasDerivAt_id t).sub_const t
      have h1' : HasDerivAt (fun s : ℝ => F (z + t • e + s • EuclideanSpace.single i 1))
          (G i (z + t • e)) ((fun s : ℝ => s - t) t) := by simpa using h1
      have h3 := HasDerivAt.scomp (h := fun s : ℝ => s - t) t h1' h2
      simp only [one_smul] at h3
      convert h3 using 1
      funext s; simp only [Function.comp_apply]; congr 1; rw [sub_smul]; abel
    have := Convex.norm_image_sub_le_of_norm_deriv_le (s := univ) (𝕜 := ℝ)
      (f := fun s : ℝ => F (z + s • e)) (C := B i) (fun t _ => (hder t).differentiableAt)
      (fun t _ => by rw [(hder t).deriv]; exact hGB i _) convex_univ (mem_univ s') (mem_univ s)
    simpa [Real.norm_eq_abs] using this
  -- the support of the mollifications
  obtain ⟨δ, hδ, hδΩ⟩ := hK.exists_cthickening_subset_open hΩ hKΩ
  obtain ⟨j0, hj0⟩ := (tendsto_mollBump_rOut (E := EuclideanSpace ℝ (Fin d)).eventually
    (gt_mem_nhds hδ)).exists
  have hsupp : ∀ j z, moll j F z ≠ 0 →
      z ∈ thickening (mollBump (E := EuclideanSpace ℝ (Fin d)) j).rOut K := by
    intro j z hz
    by_contra hzK
    refine hz (moll_eq_zero fun y hy => hF0 y fun hyK => hzK ?_)
    exact mem_thickening_iff.2 ⟨y, hyK, by rw [dist_comm]; exact hy⟩
  have htsupp : ∀ n, tsupport (moll (n + j0) F) ⊆
      cthickening (mollBump (E := EuclideanSpace ℝ (Fin d)) (n + j0)).rOut K := fun n =>
    (closure_mono fun z hz => hsupp _ z hz).trans (closure_thickening_subset_cthickening _ _)
  have hrn : ∀ n, (mollBump (E := EuclideanSpace ℝ (Fin d)) (n + j0)).rOut ≤ δ := fun n =>
    ((mollBump_rOut_anti (Nat.le_add_left j0 n)).trans hj0.le)
  refine ⟨fun n => moll (n + j0) F, fun n => ⟨contDiff_moll hFcont.locallyIntegrable _,
    hK.cthickening.of_isClosed_subset (isClosed_tsupport _) (htsupp n),
    (htsupp n).trans ((cthickening_mono (hrn n) K).trans hδΩ)⟩, ?_, fun i => ?_⟩
  · refine tendsto_eLpNorm_of_bound hp0 hp (B := CF + CF)
      (fun n => ((contDiff_moll hFcont.locallyIntegrable _).continuous.sub
        hFcont).aestronglyMeasurable) (fun n => ae_of_all _ fun x => ?_) (ae_of_all _ fun x => ?_)
    · exact (norm_sub_le _ _).trans (add_le_add (norm_moll_le hCF _ _) (hCF x))
    · have := ((tendsto_moll_of_continuous hFcont x).comp (tendsto_add_atTop_nat j0)).sub_const
        (F x)
      simpa using this
  · have hfd : ∀ n x, fderiv ℝ (moll (n + j0) F) x (EuclideanSpace.single i 1) =
        moll (n + j0) (G i) x := fun n x =>
      fderiv_moll_dir hFcont (hGcont i).aestronglyMeasurable _ (hB0 i) (hlip i)
        (ae_of_all _ (hGd i)) _ x
    have hcongr : ∀ n, (fun x => fderiv ℝ (moll (n + j0) F) x (EuclideanSpace.single i 1) -
        F' i x) =ᵐ[μ] (fun x => moll (n + j0) (G i) x - G i x) := fun n => by
      filter_upwards [ae_restrict_mem hΩ.measurableSet] with x hx
      simp [hfd, hG_def, hx]
    refine (tendsto_eLpNorm_of_bound hp0 hp (B := B i + B i)
      (fun n => ((contDiff_moll (hGcont i).locallyIntegrable _).continuous.sub
        (hGcont i)).aestronglyMeasurable) (fun n => ae_of_all _ fun x => ?_)
        (ae_of_all _ fun x => ?_)).congr fun n => (eLpNorm_congr_ae (hcongr n)).symm
    · exact (norm_sub_le _ _).trans (add_le_add (norm_moll_le (hGB i) _ _) (hGB i x))
    · have := ((tendsto_moll_of_continuous (hGcont i) x).comp
        (tendsto_add_atTop_nat j0)).sub_const (G i x)
      simpa using this

end ReactionDiffusionLib.EllipticOblique.Internal

end
