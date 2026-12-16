/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.Krylov.Internal.Ch04c.Space
public import ReactionDiffusionLib.Krylov.Ch02_Parabolic.IsW12pSobolev
public import ReactionDiffusionLib.Krylov.Ch04_Parabolic.HessianNorm
public import ReactionDiffusionLib.Krylov.Internal.Ch02.SliceFourier
public import ReactionDiffusionLib.Krylov.Internal.Ch02.Theorem2_2_12

/-!
# Lifting `W^2_p(ℝ^d)` to `W^{1,2}_p(ℝ^{d+1}_T)` by a weight in `t`

Infrastructure for Krylov, GSM 96, Theorem 4.3.8(ii) (p. 109), which treats the
`t`-independent case of part (i). For a `C^1` weight `ζ(t)` with `ζ, ζ'` bounded in `t > T` and
in `L_p(T, ∞)`, and `u ∈ W^2_p(ℝ^d)`, the function `U(t, x) = ζ(t) u(x)` is in
`W^{1,2}_p(ℝ^{d+1}_T)` with `U_t = ζ' u`, `D_i U = ζ D_i u`, `D_j D_i U = ζ D_j D_i u`, and the
`L_p(ℝ^{d+1}_T)` norms factor: `‖ζ(t) g(x)‖ = ‖ζ‖_{L_p(T,∞)} ‖g‖_{L_p(ℝ^d)}` (Tonelli).
-/

@[expose] public section

namespace ReactionDiffusionLib.Krylov.Ch04c

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

variable {d : ℕ}

/-- `(t, x) ↦ ζ(t) g(x)`. -/
noncomputable def liftT (ζ : ℝ → ℝ) (g : (Fin d → ℝ) → ℂ) : ℝ × (Fin d → ℝ) → ℂ :=
  fun z => (ζ z.1 : ℂ) * g z.2

/-- **Factorisation of `L_p` norms** of functions of product form on `ℝ^{d+1}_T`. -/
theorem eLpNorm_prod_eq {E F G : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
    [NormedAddCommGroup G] {p : ℝ≥0∞} (hp0 : p ≠ 0) (hpt : p ≠ ∞) (T : WithBot ℝ)
    {f : ℝ × (Fin d → ℝ) → E} {ζ : ℝ → F} {g : (Fin d → ℝ) → G}
    (hζ : AEStronglyMeasurable ζ (volume.restrict (halfLine T)))
    (hg : AEStronglyMeasurable g volume)
    (hf : AEStronglyMeasurable f (volume.restrict (halfSpace d T)))
    (hfg : ∀ z, ‖f z‖ = ‖ζ z.1‖ * ‖g z.2‖) :
    eLpNorm f p (volume.restrict (halfSpace d T)) =
      eLpNorm ζ p (volume.restrict (halfLine T)) * eLpNorm g p volume := by
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hpt hf,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hpt hζ,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hpt hg,
    ← ENNReal.mul_rpow_of_nonneg _ _ (by positivity)]
  congr 1
  have he : ∀ z : ℝ × (Fin d → ℝ),
      ‖f z‖ₑ ^ p.toReal = ‖ζ z.1‖ₑ ^ p.toReal * ‖g z.2‖ₑ ^ p.toReal := fun z => by
    rw [← ENNReal.mul_rpow_of_nonneg _ _ ENNReal.toReal_nonneg]
    congr 1
    rw [← ofReal_norm, ← ofReal_norm, ← ofReal_norm, hfg,
      ENNReal.ofReal_mul (norm_nonneg _)]
  simp_rw [he]
  rw [volume_restrict_halfSpace]
  exact lintegral_prod_mul (hζ.eNorm.pow_const _) (hg.eNorm.pow_const _)

theorem aestronglyMeasurable_liftT {T : WithBot ℝ} {ζ : ℝ → ℝ} (hζ : Continuous ζ)
    {g : (Fin d → ℝ) → ℂ} (hg : AEStronglyMeasurable g volume) :
    AEStronglyMeasurable (liftT ζ g) (volume.restrict (halfSpace d T)) := by
  rw [volume_restrict_halfSpace]
  exact (Complex.continuous_ofReal.comp hζ).aestronglyMeasurable.comp_fst.mul hg.comp_snd

theorem eLpNorm_liftT {p : ℝ≥0∞} (hp0 : p ≠ 0) (hpt : p ≠ ∞) (T : WithBot ℝ) {ζ : ℝ → ℝ}
    (hζ : Continuous ζ) {g : (Fin d → ℝ) → ℂ} (hg : AEStronglyMeasurable g volume) :
    eLpNorm (liftT ζ g) p (volume.restrict (halfSpace d T)) =
      eLpNorm ζ p (volume.restrict (halfLine T)) * eLpNorm g p volume :=
  eLpNorm_prod_eq hp0 hpt T hζ.aestronglyMeasurable hg (aestronglyMeasurable_liftT hζ hg)
    fun z => by simp [liftT]

theorem hessNorm_liftT (ζ : ℝ → ℝ) (uxx : Fin d → Fin d → (Fin d → ℝ) → ℂ)
    (z : ℝ × (Fin d → ℝ)) :
    hessNorm (fun i j => liftT ζ (uxx i j)) z = |ζ z.1| * hessNorm uxx z.2 := by
  have h : ∑ i, ∑ j, ‖liftT ζ (uxx i j) z‖ ^ 2 = ζ z.1 ^ 2 * ∑ i, ∑ j, ‖uxx i j z.2‖ ^ 2 := by
    simp only [liftT, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs,
      Finset.mul_sum]
  rw [hessNorm, hessNorm, h, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs]

/-- The `L_p` norm of `|U_xx|` for `U = ζ(t) u(x)`. -/
theorem eLpNorm_hessNorm_liftT {p : ℝ≥0∞} (hp0 : p ≠ 0) (hpt : p ≠ ∞) (T : WithBot ℝ)
    {ζ : ℝ → ℝ} (hζ : Continuous ζ) {uxx : Fin d → Fin d → (Fin d → ℝ) → ℂ}
    (huxx : ∀ i j, AEStronglyMeasurable (uxx i j) volume) :
    eLpNorm (hessNorm fun i j => liftT ζ (uxx i j)) p (volume.restrict (halfSpace d T)) =
      eLpNorm ζ p (volume.restrict (halfLine T)) * eLpNorm (hessNorm uxx) p volume := by
  have hH := aestronglyMeasurable_hessNorm huxx
  have e : (hessNorm fun i j => liftT ζ (uxx i j)) = fun z => |ζ z.1| * hessNorm uxx z.2 :=
    funext (hessNorm_liftT ζ uxx)
  have hm : AEStronglyMeasurable (fun z : ℝ × (Fin d → ℝ) => |ζ z.1| * hessNorm uxx z.2)
      (volume.restrict (halfSpace d T)) := by
    rw [volume_restrict_halfSpace]
    exact (continuous_abs.comp hζ).aestronglyMeasurable.comp_fst.mul hH.comp_snd
  rw [e]
  exact eLpNorm_prod_eq hp0 hpt T hζ.aestronglyMeasurable hH hm fun z => by
    simp only [norm_mul, Real.norm_eq_abs, abs_abs]

/-! ### The lift is in `W^{1,2}_p(ℝ^{d+1}_T)` -/

theorem isBddCont_liftT {T : WithBot ℝ} {ζ : ℝ → ℝ} (hζ : Continuous ζ)
    (hb : ∃ C, ∀ t ∈ halfLine T, |ζ t| ≤ C) {g : (Fin d → ℝ) → ℂ} (hg : Continuous g)
    (hgb : ∃ C : ℝ, ∀ x, ‖g x‖ ≤ C) :
    IsBddContExtendsToClosure (halfSpace d T) (liftT ζ g) := by
  obtain ⟨C, hC⟩ := hb
  obtain ⟨D, hD⟩ := hgb
  have hc : Continuous (liftT ζ g) :=
    (Complex.continuous_ofReal.comp (hζ.comp continuous_fst)).mul (hg.comp continuous_snd)
  refine ⟨⟨max C 0 * max D 0, fun z hz => ?_⟩, hc.continuousOn, liftT ζ g, hc.continuousOn,
    fun _ _ => rfl⟩
  rw [liftT, norm_mul, Complex.norm_real, Real.norm_eq_abs]
  exact mul_le_mul ((hC z.1 hz).trans (le_max_left _ _)) ((hD z.2).trans (le_max_left _ _))
    (norm_nonneg _) (le_max_right _ _)

/-- Hypotheses on the weight `ζ` (with derivative `ζ'`) on `(T, ∞)`. -/
structure IsWeight (p : ℝ≥0∞) (T : WithBot ℝ) (ζ ζ' : ℝ → ℝ) : Prop where
  hasDerivAt : ∀ t, HasDerivAt ζ (ζ' t) t
  continuous' : Continuous ζ'
  bdd : ∃ C, ∀ t ∈ halfLine T, |ζ t| ≤ C
  bdd' : ∃ C, ∀ t ∈ halfLine T, |ζ' t| ≤ C
  memLp : MemLp ζ p (volume.restrict (halfLine T))
  memLp' : MemLp ζ' p (volume.restrict (halfLine T))

theorem IsWeight.continuous {p : ℝ≥0∞} {T : WithBot ℝ} {ζ ζ' : ℝ → ℝ} (hw : IsWeight p T ζ ζ') :
    Continuous ζ :=
  continuous_iff_continuousAt.2 fun t => (hw.hasDerivAt t).continuousAt

theorem isC12BarWitness_liftT {p : ℝ≥0∞} {T : WithBot ℝ} {ζ ζ' : ℝ → ℝ}
    (hw : IsWeight p T ζ ζ') {v : (Fin d → ℝ) → ℂ} {vx : Fin d → (Fin d → ℝ) → ℂ}
    {vxx : Fin d → Fin d → (Fin d → ℝ) → ℂ} (hv : IsC2Witness v vx vxx) :
    IsC12BarWitness (halfSpace d T) (liftT ζ v) (liftT ζ' v) (fun i => liftT ζ (vx i))
      (fun i j => liftT ζ (vxx i j)) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := hv
  have hc := hw.continuous
  refine ⟨fun z _ => ?_, fun i z _ => ?_, fun i j z _ => ?_, isBddCont_liftT hc hw.bdd h3 h6,
    isBddCont_liftT hw.continuous' hw.bdd' h3 h6, fun i => isBddCont_liftT hc hw.bdd (h4 i) (h7 i),
    fun i j => isBddCont_liftT hc hw.bdd (h5 i j) (h8 i j)⟩
  · exact (hw.hasDerivAt z.1).ofReal_comp.mul_const (v z.2)
  · exact (h1 i z.2).const_mul (ζ z.1 : ℂ)
  · exact (h2 i j z.2).const_mul (ζ z.1 : ℂ)

theorem memLp_liftT {p : ℝ≥0∞} (hp0 : p ≠ 0) (hpt : p ≠ ∞) {T : WithBot ℝ} {ζ : ℝ → ℝ}
    (hζ : Continuous ζ) (hm : MemLp ζ p (volume.restrict (halfLine T)))
    {g : (Fin d → ℝ) → ℂ} (hg : MemLp g p volume) :
    MemLp (liftT ζ g) p (volume.restrict (halfSpace d T)) := by
  change eLpNorm _ p _ < ∞
  rw [eLpNorm_liftT hp0 hpt T hζ hg.aestronglyMeasurable]
  exact ENNReal.mul_lt_top hm hg

theorem tendsto_liftT {p : ℝ≥0∞} (hp0 : p ≠ 0) (hpt : p ≠ ∞) {T : WithBot ℝ} {ζ : ℝ → ℝ}
    (hζ : Continuous ζ) (hm : MemLp ζ p (volume.restrict (halfLine T)))
    {f : ℕ → (Fin d → ℝ) → ℂ} {g : (Fin d → ℝ) → ℂ} (hf : ∀ n, MemLp (f n) p volume)
    (hg : MemLp g p volume) (h : Tendsto (fun n => eLpNorm (f n - g) p volume) atTop (𝓝 0)) :
    Tendsto (fun n => eLpNorm (liftT ζ (f n) - liftT ζ g) p (volume.restrict (halfSpace d T)))
      atTop (𝓝 0) := by
  have e : ∀ n, liftT ζ (f n) - liftT ζ g = liftT ζ (f n - g) := fun n => by
    funext z
    simp [liftT, mul_sub]
  simp_rw [e]
  simp_rw [eLpNorm_liftT hp0 hpt T hζ ((hf _).sub hg).aestronglyMeasurable]
  simpa using ENNReal.Tendsto.const_mul h (Or.inr hm.ne)

/-- **The lift `ζ(t) u(x)` of `u ∈ W^2_p(ℝ^d)` is in `W^{1,2}_p(ℝ^{d+1}_T)`.** -/
theorem isW12pSobolev_liftT {p : ℝ≥0∞} (hp0 : p ≠ 0) (hpt : p ≠ ∞) {T : WithBot ℝ}
    {ζ ζ' : ℝ → ℝ} (hw : IsWeight p T ζ ζ') {u : (Fin d → ℝ) → ℂ}
    {ux : Fin d → (Fin d → ℝ) → ℂ} {uxx : Fin d → Fin d → (Fin d → ℝ) → ℂ}
    (hu : IsW2pSobolev p u ux uxx) :
    IsW12pSobolev p (halfSpace d T) (liftT ζ u) (liftT ζ' u) (fun i => liftT ζ (ux i))
      (fun i j => liftT ζ (uxx i j)) := by
  have hc := hw.continuous
  have hc' := hw.continuous'
  obtain ⟨hu1, hu2, hu3, v, vx, vxx, hv, hvL, c1, c2, c3⟩ := hu
  refine ⟨memLp_liftT hp0 hpt hc hw.memLp hu1, memLp_liftT hp0 hpt hc' hw.memLp' hu1,
    fun i => memLp_liftT hp0 hpt hc hw.memLp (hu2 i),
    fun i j => memLp_liftT hp0 hpt hc hw.memLp (hu3 i j), fun n => liftT ζ (v n),
    fun n => liftT ζ' (v n), fun n i => liftT ζ (vx n i), fun n i j => liftT ζ (vxx n i j),
    fun n => isC12BarWitness_liftT hw (hv n), fun n => ⟨memLp_liftT hp0 hpt hc hw.memLp (hvL n).1,
      memLp_liftT hp0 hpt hc' hw.memLp' (hvL n).1,
      fun i => memLp_liftT hp0 hpt hc hw.memLp ((hvL n).2.1 i),
      fun i j => memLp_liftT hp0 hpt hc hw.memLp ((hvL n).2.2 i j)⟩,
    tendsto_liftT hp0 hpt hc hw.memLp (fun n => (hvL n).1) hu1 c1,
    tendsto_liftT hp0 hpt hc' hw.memLp' (fun n => (hvL n).1) hu1 c1,
    fun i => tendsto_liftT hp0 hpt hc hw.memLp (fun n => (hvL n).2.1 i) (hu2 i) (c2 i),
    fun i j => tendsto_liftT hp0 hpt hc hw.memLp (fun n => (hvL n).2.2 i j) (hu3 i j) (c3 i j)⟩

end ReactionDiffusionLib.Krylov.Ch04c

end
