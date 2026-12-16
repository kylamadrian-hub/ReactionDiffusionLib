/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.Krylov.Internal.Ch04c.Est8
public import ReactionDiffusionLib.ParabolicOblique.ParabolicCyl
public import ReactionDiffusionLib.ParabolicOblique.GradNorm
public import ReactionDiffusionLib.EllipticOblique.IsW2pSobolevOn

/-!
# Lifting functions on `Ω` to the cylinder `(T, ∞) × Ω` by a weight in `t`

Infrastructure for the derivation of the elliptic oblique/Robin estimate from the parabolic one
(Krylov, GSM 96, Exercise 5.2.3: "taking `T = 0` and substituting `e^{−εt}u(x)`"). For a weight
`ζ(t)` and a function `g` on `Ω ⊆ EuclideanSpace ℝ (Fin d)`, `liftE ζ g (t, x) = ζ(t) g(x)` on
Krylov's carrier `ℝ × (Fin d → ℝ)`. The `L_p((T, ∞) × Ω)` norm factors (Tonelli):
`‖ζ(t) g(x)‖ = ‖ζ‖_{L_p(T, ∞)} ‖g‖_{L_p(Ω)}`, and the lift of `u ∈ W^2_p(Ω)` by an admissible
weight is in `W^{1,2}_p((T, ∞) × Ω)`. The elliptic analogue of `Krylov.Ch04c.liftT`.

## References

* N. V. Krylov, *Lectures on Elliptic and Parabolic Equations in Sobolev Spaces*, GSM 96,
  Exercise 5.2.3 (pp. 121–122).
-/

@[expose] public section

namespace ReactionDiffusionLib.EllipticOblique.Internal

open MeasureTheory Filter Topology Set ReactionDiffusionLib.ParabolicOblique
open ReactionDiffusionLib.Krylov hiding gradNorm
open scoped ENNReal NNReal

variable {d : ℕ}

/-- `(t, x) ↦ ζ(t) g(x)`, with `x : Fin d → ℝ` read in `EuclideanSpace ℝ (Fin d)`. -/
noncomputable def liftE (ζ : ℝ → ℝ) (g : EuclideanSpace ℝ (Fin d) → ℂ) :
    ℝ × (Fin d → ℝ) → ℂ :=
  fun z => (ζ z.1 : ℂ) * g (WithLp.toLp 2 z.2)

/-- The spatial base `{x : Fin d → ℝ | toLp x ∈ Ω}` of the cylinder over `Ω`. -/
def cylBase (Ω : Set (EuclideanSpace ℝ (Fin d))) : Set (Fin d → ℝ) := WithLp.toLp 2 ⁻¹' Ω

variable {Ω : Set (EuclideanSpace ℝ (Fin d))}

theorem parabolicCyl_eq_prod (Ω : Set (EuclideanSpace ℝ (Fin d))) (T : WithBot ℝ) :
    parabolicCyl Ω T = halfLine T ×ˢ cylBase Ω := by
  ext z
  simp [parabolicCyl, halfSpace, halfLine, cylBase]

theorem volume_restrict_parabolicCyl (Ω : Set (EuclideanSpace ℝ (Fin d))) (T : WithBot ℝ) :
    volume.restrict (parabolicCyl Ω T) =
      (volume.restrict (halfLine T)).prod (volume.restrict (cylBase Ω)) := by
  rw [parabolicCyl_eq_prod, Measure.volume_eq_prod, Measure.prod_restrict]

theorem measurePreserving_toLp_cylBase (hΩ : MeasurableSet Ω) :
    MeasurePreserving (WithLp.toLp 2 : (Fin d → ℝ) → EuclideanSpace ℝ (Fin d))
      (volume.restrict (cylBase Ω)) (volume.restrict Ω) :=
  (PiLp.volume_preserving_toLp (Fin d)).restrict_preimage hΩ

theorem measurableEmbedding_toLp :
    MeasurableEmbedding (WithLp.toLp 2 : (Fin d → ℝ) → EuclideanSpace ℝ (Fin d)) :=
  (MeasurableEquiv.toLp 2 (Fin d → ℝ)).measurableEmbedding

/-- `(t, x) ↦ x` is quasi-measure-preserving from `(T, ∞) × Ω` to `Ω`. -/
theorem quasiMeasurePreserving_toLp_snd (hΩ : MeasurableSet Ω) (T : WithBot ℝ) :
    QuasiMeasurePreserving (fun z : ℝ × (Fin d → ℝ) => WithLp.toLp 2 z.2)
      (volume.restrict (parabolicCyl Ω T)) (volume.restrict Ω) := by
  rw [volume_restrict_parabolicCyl]
  exact (measurePreserving_toLp_cylBase hΩ).quasiMeasurePreserving.comp
    Measure.quasiMeasurePreserving_snd

theorem continuous_toLp_snd' :
    Continuous (fun z : ℝ × (Fin d → ℝ) => WithLp.toLp 2 z.2) :=
  (PiLp.continuous_toLp 2 _).comp continuous_snd

/-- **Factorisation of `L_p` norms** on the cylinder `(T, ∞) × Ω`. -/
theorem eLpNorm_prod_eqE {E F G : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
    [NormedAddCommGroup G] {p : ℝ≥0∞} (hp0 : p ≠ 0) (hpt : p ≠ ∞) (hΩ : MeasurableSet Ω)
    (T : WithBot ℝ) {f : ℝ × (Fin d → ℝ) → E} {ζ : ℝ → F} {g : EuclideanSpace ℝ (Fin d) → G}
    (hζ : AEStronglyMeasurable ζ (volume.restrict (halfLine T)))
    (hg : AEStronglyMeasurable g (volume.restrict Ω))
    (hf : AEStronglyMeasurable f (volume.restrict (parabolicCyl Ω T)))
    (hfg : ∀ z, ‖f z‖ = ‖ζ z.1‖ * ‖g (WithLp.toLp 2 z.2)‖) :
    eLpNorm f p (volume.restrict (parabolicCyl Ω T)) =
      eLpNorm ζ p (volume.restrict (halfLine T)) * eLpNorm g p (volume.restrict Ω) := by
  have hg' : AEStronglyMeasurable (fun y : Fin d → ℝ => g (WithLp.toLp 2 y))
      (volume.restrict (cylBase Ω)) :=
    hg.comp_measurePreserving (measurePreserving_toLp_cylBase hΩ)
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hpt hf,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hpt hζ,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hpt hg,
    ← ENNReal.mul_rpow_of_nonneg _ _ (by positivity)]
  congr 1
  have he : ∀ z : ℝ × (Fin d → ℝ), ‖f z‖ₑ ^ p.toReal =
      ‖ζ z.1‖ₑ ^ p.toReal * ‖g (WithLp.toLp 2 z.2)‖ₑ ^ p.toReal := fun z => by
    rw [← ENNReal.mul_rpow_of_nonneg _ _ ENNReal.toReal_nonneg]
    congr 1
    rw [← ofReal_norm, ← ofReal_norm, ← ofReal_norm, hfg,
      ENNReal.ofReal_mul (norm_nonneg _)]
  simp_rw [he]
  rw [volume_restrict_parabolicCyl,
    lintegral_prod_mul (hζ.eNorm.pow_const _) (hg'.eNorm.pow_const _)]
  congr 1
  exact (measurePreserving_toLp_cylBase hΩ).lintegral_comp_emb measurableEmbedding_toLp
    (fun x => ‖g x‖ₑ ^ p.toReal)

theorem aestronglyMeasurable_comp_toLp_snd {E : Type*} [TopologicalSpace E]
    (hΩ : MeasurableSet Ω) (T : WithBot ℝ) {g : EuclideanSpace ℝ (Fin d) → E}
    (hg : AEStronglyMeasurable g (volume.restrict Ω)) :
    AEStronglyMeasurable (fun z : ℝ × (Fin d → ℝ) => g (WithLp.toLp 2 z.2))
      (volume.restrict (parabolicCyl Ω T)) :=
  hg.comp_quasiMeasurePreserving (quasiMeasurePreserving_toLp_snd hΩ T)

theorem aestronglyMeasurable_liftE (hΩ : MeasurableSet Ω) (T : WithBot ℝ) {ζ : ℝ → ℝ}
    (hζ : Continuous ζ) {g : EuclideanSpace ℝ (Fin d) → ℂ}
    (hg : AEStronglyMeasurable g (volume.restrict Ω)) :
    AEStronglyMeasurable (liftE ζ g) (volume.restrict (parabolicCyl Ω T)) :=
  ((Complex.continuous_ofReal.comp (hζ.comp continuous_fst)).aestronglyMeasurable).mul
    (aestronglyMeasurable_comp_toLp_snd hΩ T hg)

theorem eLpNorm_liftE {p : ℝ≥0∞} (hp0 : p ≠ 0) (hpt : p ≠ ∞) (hΩ : MeasurableSet Ω)
    (T : WithBot ℝ) {ζ : ℝ → ℝ} (hζ : Continuous ζ) {g : EuclideanSpace ℝ (Fin d) → ℂ}
    (hg : AEStronglyMeasurable g (volume.restrict Ω)) :
    eLpNorm (liftE ζ g) p (volume.restrict (parabolicCyl Ω T)) =
      eLpNorm ζ p (volume.restrict (halfLine T)) * eLpNorm g p (volume.restrict Ω) :=
  eLpNorm_prod_eqE hp0 hpt hΩ T hζ.aestronglyMeasurable hg
    (aestronglyMeasurable_liftE hΩ T hζ hg) fun z => by simp [liftE]

theorem memLp_liftE {p : ℝ≥0∞} (hp0 : p ≠ 0) (hpt : p ≠ ∞) (hΩ : MeasurableSet Ω)
    {T : WithBot ℝ} {ζ : ℝ → ℝ} (hζ : Continuous ζ)
    (hm : MemLp ζ p (volume.restrict (halfLine T))) {g : EuclideanSpace ℝ (Fin d) → ℂ}
    (hg : MemLp g p (volume.restrict Ω)) :
    MemLp (liftE ζ g) p (volume.restrict (parabolicCyl Ω T)) := by
  change eLpNorm _ p _ < ∞
  rw [eLpNorm_liftE hp0 hpt hΩ T hζ hg.aestronglyMeasurable]
  exact ENNReal.mul_lt_top hm.eLpNorm_lt_top hg.eLpNorm_lt_top

theorem liftE_sub (ζ : ℝ → ℝ) (f g : EuclideanSpace ℝ (Fin d) → ℂ) :
    liftE ζ f - liftE ζ g = liftE ζ (f - g) := by
  funext z
  simp [liftE, mul_sub]

theorem tendsto_liftE {p : ℝ≥0∞} (hp0 : p ≠ 0) (hpt : p ≠ ∞) (hΩ : MeasurableSet Ω)
    {T : WithBot ℝ} {ζ : ℝ → ℝ} (hζ : Continuous ζ)
    (hm : MemLp ζ p (volume.restrict (halfLine T))) {f : ℕ → EuclideanSpace ℝ (Fin d) → ℂ}
    {g : EuclideanSpace ℝ (Fin d) → ℂ} (hf : ∀ n, AEStronglyMeasurable (f n) (volume.restrict Ω))
    (hg : AEStronglyMeasurable g (volume.restrict Ω))
    (h : Tendsto (fun n => eLpNorm (f n - g) p (volume.restrict Ω)) atTop (𝓝 0)) :
    Tendsto (fun n => eLpNorm (liftE ζ (f n) - liftE ζ g) p
      (volume.restrict (parabolicCyl Ω T))) atTop (𝓝 0) := by
  simp_rw [liftE_sub]
  simp_rw [eLpNorm_liftE hp0 hpt hΩ T hζ ((hf _).sub hg)]
  simpa using ENNReal.Tendsto.const_mul h (Or.inr hm.eLpNorm_lt_top.ne)

theorem hessNorm_liftE (ζ : ℝ → ℝ) (uxx : Fin d → Fin d → EuclideanSpace ℝ (Fin d) → ℂ)
    (z : ℝ × (Fin d → ℝ)) :
    hessNorm (fun i j => liftE ζ (uxx i j)) z = |ζ z.1| * hessNorm uxx (WithLp.toLp 2 z.2) := by
  have h : ∑ i, ∑ j, ‖liftE ζ (uxx i j) z‖ ^ 2 =
      ζ z.1 ^ 2 * ∑ i, ∑ j, ‖uxx i j (WithLp.toLp 2 z.2)‖ ^ 2 := by
    simp only [liftE, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs,
      Finset.mul_sum]
  rw [hessNorm, hessNorm, h, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs]

theorem gradNorm_liftE (ζ : ℝ → ℝ) (ux : Fin d → EuclideanSpace ℝ (Fin d) → ℂ)
    (z : ℝ × (Fin d → ℝ)) :
    gradNorm (fun i => liftE ζ (ux i)) z = |ζ z.1| * gradNorm ux (WithLp.toLp 2 z.2) := by
  have h : ∑ i, ‖liftE ζ (ux i) z‖ ^ 2 = ζ z.1 ^ 2 * ∑ i, ‖ux i (WithLp.toLp 2 z.2)‖ ^ 2 := by
    simp only [liftE, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs,
      Finset.mul_sum]
  rw [gradNorm, gradNorm, h, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs]

theorem aestronglyMeasurable_hessNormE {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {v : Fin d → Fin d → X → ℂ}
    (hv : ∀ i j, AEStronglyMeasurable (v i j) μ) : AEStronglyMeasurable (hessNorm v) μ :=
  Real.continuous_sqrt.comp_aestronglyMeasurable (Finset.aestronglyMeasurable_fun_sum _
    fun i _ => Finset.aestronglyMeasurable_fun_sum _ fun j _ => ((hv i j).norm.pow 2))

theorem aestronglyMeasurable_gradNormE {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {v : Fin d → X → ℂ}
    (hv : ∀ i, AEStronglyMeasurable (v i) μ) : AEStronglyMeasurable (gradNorm v) μ :=
  Real.continuous_sqrt.comp_aestronglyMeasurable (Finset.aestronglyMeasurable_fun_sum _
    fun i _ => (hv i).norm.pow 2)

/-- The `L_p` norm of `|U_xx|` for `U = ζ(t) u(x)`. -/
theorem eLpNorm_hessNorm_liftE {p : ℝ≥0∞} (hp0 : p ≠ 0) (hpt : p ≠ ∞) (hΩ : MeasurableSet Ω)
    (T : WithBot ℝ) {ζ : ℝ → ℝ} (hζ : Continuous ζ)
    {uxx : Fin d → Fin d → EuclideanSpace ℝ (Fin d) → ℂ}
    (huxx : ∀ i j, AEStronglyMeasurable (uxx i j) (volume.restrict Ω)) :
    eLpNorm (hessNorm fun i j => liftE ζ (uxx i j)) p (volume.restrict (parabolicCyl Ω T)) =
      eLpNorm ζ p (volume.restrict (halfLine T)) *
        eLpNorm (hessNorm uxx) p (volume.restrict Ω) := by
  have hH := aestronglyMeasurable_hessNormE huxx
  refine eLpNorm_prod_eqE hp0 hpt hΩ T hζ.aestronglyMeasurable hH ?_ fun z => by
    rw [hessNorm_liftE]
    simp only [norm_mul, Real.norm_eq_abs, abs_abs]
  exact aestronglyMeasurable_hessNormE (fun i j =>
    aestronglyMeasurable_liftE hΩ T hζ (huxx i j))

/-- The `L_p` norm of `|U_x|` for `U = ζ(t) u(x)`. -/
theorem eLpNorm_gradNorm_liftE {p : ℝ≥0∞} (hp0 : p ≠ 0) (hpt : p ≠ ∞) (hΩ : MeasurableSet Ω)
    (T : WithBot ℝ) {ζ : ℝ → ℝ} (hζ : Continuous ζ)
    {ux : Fin d → EuclideanSpace ℝ (Fin d) → ℂ}
    (hux : ∀ i, AEStronglyMeasurable (ux i) (volume.restrict Ω)) :
    eLpNorm (gradNorm fun i => liftE ζ (ux i)) p (volume.restrict (parabolicCyl Ω T)) =
      eLpNorm ζ p (volume.restrict (halfLine T)) *
        eLpNorm (gradNorm ux) p (volume.restrict Ω) := by
  have hH := aestronglyMeasurable_gradNormE hux
  refine eLpNorm_prod_eqE hp0 hpt hΩ T hζ.aestronglyMeasurable hH ?_ fun z => by
    rw [gradNorm_liftE]
    simp only [norm_mul, Real.norm_eq_abs, abs_abs]
  exact aestronglyMeasurable_gradNormE (fun i => aestronglyMeasurable_liftE hΩ T hζ (hux i))

/-! ### The lift is in `W^{1,2}_p((T, ∞) × Ω)` -/

theorem isBddCont_liftE {T : WithBot ℝ} {ζ : ℝ → ℝ} (hζ : Continuous ζ)
    (hb : ∃ C, ∀ t ∈ halfLine T, |ζ t| ≤ C) {g : EuclideanSpace ℝ (Fin d) → ℂ}
    (hg : IsBddContExtendsToClosureOn Ω g) :
    IsBddContExtendsToClosure (parabolicCyl Ω T) (liftE ζ g) := by
  obtain ⟨C, hC⟩ := hb
  obtain ⟨⟨D, hD⟩, hgc, G, hGc, hGe⟩ := hg
  have hmaps : MapsTo (fun z : ℝ × (Fin d → ℝ) => WithLp.toLp 2 z.2) (parabolicCyl Ω T) Ω :=
    fun z hz => hz.2
  have hmapsc : MapsTo (fun z : ℝ × (Fin d → ℝ) => WithLp.toLp 2 z.2)
      (closure (parabolicCyl Ω T)) (closure Ω) :=
    fun z hz => map_mem_closure (f := fun z : ℝ × (Fin d → ℝ) => WithLp.toLp 2 z.2)
      continuous_toLp_snd' hz hmaps
  have hz1 : Continuous fun z : ℝ × (Fin d → ℝ) => (ζ z.1 : ℂ) :=
    Complex.continuous_ofReal.comp (hζ.comp continuous_fst)
  refine ⟨⟨max C 0 * max D 0, fun z hz => ?_⟩,
    hz1.continuousOn.mul (hgc.comp continuous_toLp_snd'.continuousOn hmaps),
    fun z => (ζ z.1 : ℂ) * G (WithLp.toLp 2 z.2),
    hz1.continuousOn.mul (hGc.comp continuous_toLp_snd'.continuousOn hmapsc),
    fun z hz => by simp only [liftE, hGe (hmaps hz)]⟩
  rw [liftE, norm_mul, Complex.norm_real, Real.norm_eq_abs]
  exact mul_le_mul ((hC z.1 hz.1).trans (le_max_left _ _))
    ((hD _ (hmaps hz)).trans (le_max_left _ _)) (norm_nonneg _) (le_max_right _ _)

/-- Coordinate lines in `EuclideanSpace` and in `Fin d → ℝ`. -/
theorem hasDerivAt_update_of_line {v : EuclideanSpace ℝ (Fin d) → ℂ} {w : ℂ} {y : Fin d → ℝ}
    {i : Fin d}
    (h : HasDerivAt (fun s : ℝ => v (WithLp.toLp 2 y + s • EuclideanSpace.single i (1 : ℝ)))
      w 0) :
    HasDerivAt (fun s : ℝ => v (WithLp.toLp 2 (Function.update y i s))) w (y i) := by
  have hfun : (fun s : ℝ => v (WithLp.toLp 2 (Function.update y i s))) =
      fun s => (fun r : ℝ => v (WithLp.toLp 2 y + r • EuclideanSpace.single i (1 : ℝ)))
        (s - y i) := by
    funext s
    congr 1
    ext j
    by_cases hj : j = i
    · subst hj; simp
    · simp [hj]
  rw [hfun]
  have h' : HasDerivAt (fun r : ℝ => v (WithLp.toLp 2 y + r • EuclideanSpace.single i (1 : ℝ)))
      w (y i - y i) := by simpa using h
  exact h'.comp_sub_const (y i) (y i)

theorem isC12BarWitness_liftE {p : ℝ≥0∞} {T : WithBot ℝ} {ζ ζ' : ℝ → ℝ}
    (hw : Ch04c.IsWeight p T ζ ζ') {v : EuclideanSpace ℝ (Fin d) → ℂ}
    {vx : Fin d → EuclideanSpace ℝ (Fin d) → ℂ}
    {vxx : Fin d → Fin d → EuclideanSpace ℝ (Fin d) → ℂ} (hv : IsC2BarWitnessOn Ω v vx vxx) :
    IsC12BarWitness (parabolicCyl Ω T) (liftE ζ v) (liftE ζ' v) (fun i => liftE ζ (vx i))
      (fun i j => liftE ζ (vxx i j)) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := hv
  have hc := hw.continuous
  refine ⟨fun z _ => ?_, fun i z hz => ?_, fun i j z hz => ?_, isBddCont_liftE hc hw.bdd h3,
    isBddCont_liftE hw.continuous' hw.bdd' h3, fun i => isBddCont_liftE hc hw.bdd (h4 i),
    fun i j => isBddCont_liftE hc hw.bdd (h5 i j)⟩
  · exact (hw.hasDerivAt z.1).ofReal_comp.mul_const (v (WithLp.toLp 2 z.2))
  · have := hasDerivAt_update_of_line (h1 i _ hz.2)
    exact this.const_mul (ζ z.1 : ℂ)
  · have := hasDerivAt_update_of_line (h2 i j _ hz.2)
    exact this.const_mul (ζ z.1 : ℂ)

/-- **The lift `ζ(t) u(x)` of `u ∈ W^2_p(Ω)` is in `W^{1,2}_p((T, ∞) × Ω)`.** -/
theorem isW12pSobolev_liftE {p : ℝ≥0∞} (hp0 : p ≠ 0) (hpt : p ≠ ∞) (hΩ : MeasurableSet Ω)
    {T : WithBot ℝ} {ζ ζ' : ℝ → ℝ} (hw : Ch04c.IsWeight p T ζ ζ')
    {u : EuclideanSpace ℝ (Fin d) → ℂ} {ux : Fin d → EuclideanSpace ℝ (Fin d) → ℂ}
    {uxx : Fin d → Fin d → EuclideanSpace ℝ (Fin d) → ℂ} (hu : IsW2pSobolevOn p Ω u ux uxx) :
    IsW12pSobolev p (parabolicCyl Ω T) (liftE ζ u) (liftE ζ' u) (fun i => liftE ζ (ux i))
      (fun i j => liftE ζ (uxx i j)) := by
  have hc := hw.continuous
  have hc' := hw.continuous'
  obtain ⟨hu1, hu2, hu3, v, vx, vxx, hv, hvL, c1, c2, c3⟩ := hu
  have m1 := fun n => (hvL n).1.aestronglyMeasurable
  have m2 := fun n i => ((hvL n).2.1 i).aestronglyMeasurable
  have m3 := fun n i j => ((hvL n).2.2 i j).aestronglyMeasurable
  refine ⟨memLp_liftE hp0 hpt hΩ hc hw.memLp hu1, memLp_liftE hp0 hpt hΩ hc' hw.memLp' hu1,
    fun i => memLp_liftE hp0 hpt hΩ hc hw.memLp (hu2 i),
    fun i j => memLp_liftE hp0 hpt hΩ hc hw.memLp (hu3 i j), fun n => liftE ζ (v n),
    fun n => liftE ζ' (v n), fun n i => liftE ζ (vx n i), fun n i j => liftE ζ (vxx n i j),
    fun n => isC12BarWitness_liftE hw (hv n),
    fun n => ⟨memLp_liftE hp0 hpt hΩ hc hw.memLp (hvL n).1,
      memLp_liftE hp0 hpt hΩ hc' hw.memLp' (hvL n).1,
      fun i => memLp_liftE hp0 hpt hΩ hc hw.memLp ((hvL n).2.1 i),
      fun i j => memLp_liftE hp0 hpt hΩ hc hw.memLp ((hvL n).2.2 i j)⟩,
    tendsto_liftE hp0 hpt hΩ hc hw.memLp m1 hu1.aestronglyMeasurable c1,
    tendsto_liftE hp0 hpt hΩ hc' hw.memLp' m1 hu1.aestronglyMeasurable c1,
    fun i => tendsto_liftE hp0 hpt hΩ hc hw.memLp (fun n => m2 n i)
      (hu2 i).aestronglyMeasurable (c2 i),
    fun i j => tendsto_liftE hp0 hpt hΩ hc hw.memLp (fun n => m3 n i j)
      (hu3 i j).aestronglyMeasurable (c3 i j)⟩

end ReactionDiffusionLib.EllipticOblique.Internal

end
