/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.ParabolicOblique.Internal.IVP.ZeroInitialMain
public import ReactionDiffusionLib.ParabolicOblique.Internal.Assembly.Solvability

/-!
# The forward oblique/Robin problem with initial value in Krylov's implicit form

Krylov's reduction (GSM 96, §2.5, proof of Theorem 2.5.3): `w = u − v` solves the problem with
zero initial value, right-hand side `f + Av − v_t` and boundary datum `0`
(`obliqueRobin_ivp_zeroInitial`).

## Main statements

* `obliqueRobin_ivp`: the statement of
  `ReactionDiffusionLib.ParabolicOblique.parabolic_obliqueRobin_ivp`.

## References

* N. V. Krylov, *Lectures on Elliptic and Parabolic Equations in Sobolev Spaces*, Graduate
  Studies in Mathematics 96, AMS 2008, §2.5, Definition 2.5.1 and Theorem 2.5.3, pp. 67–70.
-/

public section

namespace ReactionDiffusionLib.ParabolicOblique.IVP

open MeasureTheory Filter Topology Set TauCeti.PDE ReactionDiffusionLib.Krylov
open scoped NNReal ENNReal

variable {d : ℕ}

theorem hessNorm_add_le' {X : Type*} (v w : Fin d → Fin d → X → ℂ) (z : X) :
    hessNorm (v + w) z ≤ hessNorm v z + hessNorm w z := by
  have e : ∀ u : Fin d → Fin d → X → ℂ,
      hessNorm u z = ‖WithLp.toLp 2 (fun q : Fin d × Fin d => u q.1 q.2 z)‖ := fun u => by
    rw [EuclideanSpace.norm_eq, hessNorm, ← Fintype.sum_prod_type']
  rw [e, e, e]
  exact (norm_add_le _ _).trans_eq' (by congr 1)

theorem gradNorm_add_le' {X : Type*} (v w : Fin d → X → ℂ) (z : X) :
    gradNorm (v + w) z ≤ gradNorm v z + gradNorm w z := by
  rw [Assembly.gradNorm_eq_norm_toLp, Assembly.gradNorm_eq_norm_toLp,
    Assembly.gradNorm_eq_norm_toLp]
  exact (norm_add_le _ _).trans_eq' (by congr 1)

/-- `‖F + G‖_p ≤ ‖F‖_p + ‖G‖_p` for real functions bounded pointwise by a sum. -/
theorem eLpNorm_le_add_of_le {α : Type*} [MeasurableSpace α] {μ : Measure α} {p : ℝ≥0∞}
    (hp1 : 1 ≤ p) {F G H : α → ℝ} (hH : AEStronglyMeasurable H μ)
    (h : ∀ z, ‖H z‖ ≤ F z + G z) :
    eLpNorm H p μ ≤ eLpNorm F p μ + eLpNorm G p μ :=
  (eLpNorm_mono_real (g := F + G) hH h).trans (eLpNorm_add_le hp1)

/-- **The forward oblique/Robin problem with initial value, Krylov's implicit form** (the
statement of `ReactionDiffusionLib.ParabolicOblique.parabolic_obliqueRobin_ivp`). -/
theorem obliqueRobin_ivp
    (d : ℕ) (hd : 0 < d) {p : ℝ≥0∞} (hp : 1 < p) (hp' : p < ∞)
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : IsC11Domain hd Ω)
    {κ K δ θ : ℝ} (hκ : 0 < κ ∧ κ < 1) (hK : 0 ≤ K) (hδ : 0 < δ) (hθ : 1 / 2 < θ ∧ θ ≤ 1)
    (a : ℝ × (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ) (b : Fin d → ℝ × (Fin d → ℝ) → ℝ)
    (c : ℝ × (Fin d → ℝ) → ℝ) (β : Fin d → ℝ × (Fin d → ℝ) → ℝ) (γ : ℝ × (Fin d → ℝ) → ℝ)
    (ha_symm : ∀ z ∈ parabolicCyl Ω ⊥, ∀ i j, a z i j = a z j i)
    (ha_ell : ∀ z ∈ parabolicCyl Ω ⊥, ∀ ξ : Fin d → ℝ,
      κ * ∑ i, ξ i ^ 2 ≤ ∑ i, ∑ j, a z i j * ξ i * ξ j ∧
        ∑ i, ∑ j, a z i j * ξ i * ξ j ≤ κ⁻¹ * ∑ i, ξ i ^ 2)
    (ha_uc : ∀ i j, UniformContinuousOn (fun z => a z i j) (parabolicCyl Ω ⊥))
    (hb_meas : ∀ i, AEMeasurable (b i) (volume.restrict (parabolicCyl Ω ⊥)))
    (hb_bdd : ∀ i, ∀ z ∈ parabolicCyl Ω ⊥, |b i z| ≤ K)
    (hc_meas : AEMeasurable c (volume.restrict (parabolicCyl Ω ⊥)))
    (hc_bdd : ∀ z ∈ parabolicCyl Ω ⊥, |c z| ≤ K)
    (hβ_lipx : ∀ i, ∃ L : ℝ≥0, ∀ t : ℝ, ∀ x ∈ closure Ω, ∀ y ∈ closure Ω,
      |β i (t, WithLp.ofLp x) - β i (t, WithLp.ofLp y)| ≤ L * dist x y)
    (hβ_holt : ∀ i, ∃ L : ℝ≥0, ∀ t s : ℝ, ∀ x ∈ closure Ω,
      |β i (t, WithLp.ofLp x) - β i (s, WithLp.ofLp x)| ≤ L * |t - s| ^ θ)
    (hβ_bdd : ∀ i, ∀ z ∈ closure (parabolicCyl Ω ⊥), |β i z| ≤ K)
    (hγ_lipx : ∃ L : ℝ≥0, ∀ t : ℝ, ∀ x ∈ closure Ω, ∀ y ∈ closure Ω,
      |γ (t, WithLp.ofLp x) - γ (t, WithLp.ofLp y)| ≤ L * dist x y)
    (hγ_holt : ∃ L : ℝ≥0, ∀ t s : ℝ, ∀ x ∈ closure Ω,
      |γ (t, WithLp.ofLp x) - γ (s, WithLp.ofLp x)| ≤ L * |t - s| ^ θ)
    (hγ_bdd : ∀ z ∈ closure (parabolicCyl Ω ⊥), |γ z| ≤ K)
    (hobl : ∀ t : ℝ, ∀ x ∈ frontier Ω,
      δ ≤ |∑ i, β i (t, WithLp.ofLp x) * c1OutwardNormal hd Ω x i|)
    (T : ℝ) (hT : 0 < T) :
    ∃ N : ℝ≥0, ∀ f : ℝ × (Fin d → ℝ) → ℂ,
      MemLp f p (volume.restrict (parabolicCyl Ω (0 : ℝ) ∩ {z | z.1 < T})) →
      ∀ g : ℝ × (Fin d → ℝ) → ℂ, ∀ v vt vx vxx,
        IsW12pSobolev p (parabolicCyl Ω (0 : ℝ) ∩ {z | z.1 < T}) v vt vx vxx →
        IsW01pZero p (parabolicCyl Ω (0 : ℝ) ∩ {z | z.1 < T})
          (fun z => ∑ i, (β i z : ℂ) * vx i z + (γ z : ℂ) * v z - g z) →
        ∃ u ut ux uxx, IsW12pSobolev p (parabolicCyl Ω (0 : ℝ) ∩ {z | z.1 < T}) u ut ux uxx ∧
          (∀ᵐ z ∂(volume.restrict (parabolicCyl Ω (0 : ℝ) ∩ {z | z.1 < T})),
            ut z = ∑ i, ∑ j, (a z i j : ℂ) * uxx i j z + ∑ i, (b i z : ℂ) * ux i z +
              (c z : ℂ) * u z + f z) ∧
          IsW01pZero p (parabolicCyl Ω (0 : ℝ) ∩ {z | z.1 < T})
            (fun z => ∑ i, (β i z : ℂ) * ux i z + (γ z : ℂ) * u z - g z) ∧
          IsW12pZeroInitial p Ω T (u - v) (ut - vt) (ux - vx) (uxx - vxx) ∧
          eLpNorm ut p (volume.restrict (parabolicCyl Ω (0 : ℝ) ∩ {z | z.1 < T})) +
              eLpNorm (hessNorm uxx) p (volume.restrict (parabolicCyl Ω (0 : ℝ) ∩ {z | z.1 < T})) +
              eLpNorm (gradNorm ux) p (volume.restrict (parabolicCyl Ω (0 : ℝ) ∩ {z | z.1 < T})) +
              eLpNorm u p (volume.restrict (parabolicCyl Ω (0 : ℝ) ∩ {z | z.1 < T})) ≤
            (N : ℝ≥0∞) * (eLpNorm f p (volume.restrict (parabolicCyl Ω (0 : ℝ) ∩ {z | z.1 < T})) +
              eLpNorm vt p (volume.restrict (parabolicCyl Ω (0 : ℝ) ∩ {z | z.1 < T})) +
              eLpNorm (hessNorm vxx) p (volume.restrict (parabolicCyl Ω (0 : ℝ) ∩ {z | z.1 < T})) +
              eLpNorm (gradNorm vx) p (volume.restrict (parabolicCyl Ω (0 : ℝ) ∩ {z | z.1 < T})) +
              eLpNorm v p (volume.restrict (parabolicCyl Ω (0 : ℝ) ∩ {z | z.1 < T}))) ∧
          ∀ u' ut' ux' uxx',
            IsW12pSobolev p (parabolicCyl Ω (0 : ℝ) ∩ {z | z.1 < T}) u' ut' ux' uxx' →
            (∀ᵐ z ∂(volume.restrict (parabolicCyl Ω (0 : ℝ) ∩ {z | z.1 < T})),
              ut' z = ∑ i, ∑ j, (a z i j : ℂ) * uxx' i j z + ∑ i, (b i z : ℂ) * ux' i z +
                (c z : ℂ) * u' z + f z) →
            IsW01pZero p (parabolicCyl Ω (0 : ℝ) ∩ {z | z.1 < T})
              (fun z => ∑ i, (β i z : ℂ) * ux' i z + (γ z : ℂ) * u' z - g z) →
            IsW12pZeroInitial p Ω T (u' - v) (ut' - vt) (ux' - vx) (uxx' - vxx) →
            u' =ᵐ[volume.restrict (parabolicCyl Ω (0 : ℝ) ∩ {z | z.1 < T})] u := by
  have hΩo : IsOpen Ω := hΩ.isOpen
  have hp1 : 1 ≤ p := hp.le
  obtain ⟨NA, hAi, hAii⟩ := obliqueRobin_ivp_zeroInitial d hd hp hp' hΩ hκ hK hδ hθ a b c β γ
    ha_symm ha_ell ha_uc hb_meas hb_bdd hc_meas hc_bdd hβ_lipx hβ_holt hβ_bdd hγ_lipx hγ_holt
    hγ_bdd hobl T hT
  set Q := parabolicCyl Ω ((0 : ℝ) : WithBot ℝ) ∩ {z : ℝ × (Fin d → ℝ) | z.1 < T} with hQdef
  have hQm : MeasurableSet Q := (isOpen_cylIoo hΩo 0 T).measurableSet
  have hQS : Q ⊆ parabolicCyl Ω ⊥ := fun z hz =>
    mem_parabolicCyl_bot.2 (mem_parabolicCyl_coe.1 hz.1).2
  set M : ℝ := 1 + κ⁻¹ + K with hMdef
  refine ⟨1 + NA + NA * M.toNNReal * (2 + d + d ^ 2), fun f hf g v vt vx vxx hv hbcv => ?_⟩
  -- the forward operator on `v`
  set Lv := Assembly.obliqueOpL (fun z => -a z) (fun i z => -b i z) (fun z => -c z) 0 v vt vx vxx
    with hLvdef
  have hLv : eLpNorm Lv p (volume.restrict Q) ≤
      ENNReal.ofReal M * w12pNorm p Q v vt vx vxx := by
    have hS := Assembly.measurableSet_parabolicCyl_bot_of_isOpen hΩo
    have hac : volume.restrict Q ≪ volume.restrict (parabolicCyl Ω ⊥) :=
      Measure.absolutelyContinuous_of_le (Measure.restrict_mono hQS le_rfl)
    have hae : ∀ {P : ℝ × (Fin d → ℝ) → Prop}, (∀ z ∈ parabolicCyl Ω ⊥, P z) →
        ∀ᵐ z ∂(volume.restrict Q), P z :=
      fun h => hac (ae_restrict_of_forall_mem hS h)
    have h := Assembly.eLpNorm_obliqueOpL_le (Q := Q) hp1 (inv_nonneg.2 hκ.1.le) hK
      (a := fun z => -a z) (b := fun i z => -b i z) (c := fun z => -c z)
      (fun i j => (((ha_uc i j).continuousOn.aestronglyMeasurable hS).mono_ac hac).neg)
      (fun i => ((hb_meas i).aestronglyMeasurable.mono_ac hac).neg)
      ((hc_meas.aestronglyMeasurable.mono_ac hac).neg)
      (fun i j => hae fun z hz => by
        simpa using Assembly.abs_entry_le_of_ell hκ.1 (ha_symm z hz) (ha_ell z hz) i j)
      (fun i => hae fun z hz => by simpa using hb_bdd i z hz)
      (hae fun z hz => by simpa using hc_bdd z hz) 0 hv
    simpa [hMdef] using h
  have hvfin : w12pNorm p Q v vt vx vxx < ∞ := by
    simp only [w12pNorm]
    refine ENNReal.add_lt_top.2 ⟨ENNReal.add_lt_top.2 ⟨ENNReal.add_lt_top.2
      ⟨hv.1, hv.2.1⟩, ENNReal.sum_lt_top.2 fun i _ => hv.2.2.1 i⟩,
      ENNReal.sum_lt_top.2 fun i _ => ENNReal.sum_lt_top.2 fun j _ => hv.2.2.2.1 i j⟩
  have hLvL : MemLp Lv p (volume.restrict Q) :=
    hLv.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hvfin)
  -- the problem for `w = u − v`
  have hf' : MemLp (fun z => f z - Lv z) p (volume.restrict Q) := hf.sub hLvL
  have hG0 : IsLiftClassG p (parabolicCyl Ω ⊥ ∩ {z | z.1 < T})
      ((halfSpace d (0 : ℝ)).indicator (0 : ℝ × (Fin d → ℝ) → ℂ))
      ((halfSpace d (0 : ℝ)).indicator (0 : ℝ × (Fin d → ℝ) → ℂ))
      (fun i => (halfSpace d (0 : ℝ)).indicator ((0 : Fin d → ℝ × (Fin d → ℝ) → ℂ) i)) := by
    simp only [Set.indicator_zero', Pi.zero_apply]
    exact isLiftClassG_zero' p _
  obtain ⟨w, wt, wx, wxx, hw, hweq, hwbc, hwu⟩ := hAi _ hf' 0 0 0 hG0
  have hwL := hw.1
  refine ⟨v + w, vt + wt, vx + wx, vxx + wxx, hv.add hwL, ?_, ?_, ?_, ?_, ?_⟩
  · -- the equation
    filter_upwards [hweq] with z hz
    simp only [hLvdef, Assembly.obliqueOpL, Matrix.neg_apply, Complex.ofReal_neg,
      Complex.ofReal_zero, zero_mul, sub_zero] at hz
    simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib, neg_mul, Finset.sum_neg_distrib]
      at hz ⊢
    linear_combination hz
  · -- the boundary condition
    refine IsW01pZero.congr_on hQm (hbcv.add' hwbc) fun z _ => ?_
    simp only [Pi.add_apply, Pi.zero_apply, mul_add, Finset.sum_add_distrib]
    ring
  · -- the initial value
    simpa only [add_sub_cancel_left] using hw
  · -- the estimate
    have hA := hAii w wt wx wxx hw 0 0 0 hG0 (IsW01pZero.congr_on hQm hwbc fun z _ => rfl)
    have hgrad0 : eLpNorm (gradNorm (0 : Fin d → ℝ × (Fin d → ℝ) → ℂ)) p
        (volume.restrict Q) = 0 := by
      have : gradNorm (0 : Fin d → ℝ × (Fin d → ℝ) → ℂ) = 0 := by
        funext z
        simp [gradNorm]
      rw [this, eLpNorm_zero]
    have hop : eLpNorm (fun z => wt z - (∑ i, ∑ j, (a z i j : ℂ) * wxx i j z +
        ∑ i, (b i z : ℂ) * wx i z + (c z : ℂ) * w z)) p (volume.restrict Q) =
        eLpNorm (fun z => f z - Lv z) p (volume.restrict Q) := by
      refine eLpNorm_congr_ae ?_
      filter_upwards [hweq] with z hz
      rw [hz]
      ring
    rw [hgrad0, hop] at hA
    simp only [eLpNorm_zero, add_zero] at hA
    have hf'le : eLpNorm (fun z => f z - Lv z) p (volume.restrict Q) ≤
        eLpNorm f p (volume.restrict Q) + eLpNorm Lv p (volume.restrict Q) :=
      eLpNorm_sub_le (f := f) (g := Lv) hp1
    -- the `W^{1,2}_p` norm of `v`
    have hsumx : ∑ i, eLpNorm (vx i) p (volume.restrict Q) ≤
        (d : ℝ≥0∞) * eLpNorm (gradNorm vx) p (volume.restrict Q) := by
      calc _ ≤ ∑ _i : Fin d, eLpNorm (gradNorm vx) p (volume.restrict Q) :=
            Finset.sum_le_sum fun i _ => Assembly.eLpNorm_le_gradNorm
              (fun i => (hv.2.2.1 i).aestronglyMeasurable) i
        _ = _ := by simp
    have hsumxx : ∑ i, ∑ j, eLpNorm (vxx i j) p (volume.restrict Q) ≤
        (d : ℝ≥0∞) ^ 2 * eLpNorm (hessNorm vxx) p (volume.restrict Q) := by
      calc _ ≤ ∑ _i : Fin d, ∑ _j : Fin d, eLpNorm (hessNorm vxx) p (volume.restrict Q) :=
            Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
              Assembly.eLpNorm_entry_le_hessNorm
                (fun i j => (hv.2.2.2.1 i j).aestronglyMeasurable) i j
        _ = _ := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            ring
    set V := eLpNorm vt p (volume.restrict Q) + eLpNorm (hessNorm vxx) p (volume.restrict Q) +
      eLpNorm (gradNorm vx) p (volume.restrict Q) + eLpNorm v p (volume.restrict Q) with hVdef
    have hW : w12pNorm p Q v vt vx vxx ≤ (2 + d + d ^ 2) * V := by
      have h1 : eLpNorm v p (volume.restrict Q) ≤ V := le_add_self
      have h2 : eLpNorm vt p (volume.restrict Q) ≤ V :=
        le_self_add.trans (le_self_add.trans le_self_add)
      have h3 : eLpNorm (gradNorm vx) p (volume.restrict Q) ≤ V := le_add_self.trans le_self_add
      have h4 : eLpNorm (hessNorm vxx) p (volume.restrict Q) ≤ V :=
        le_add_self.trans (le_self_add.trans le_self_add)
      simp only [w12pNorm]
      calc _ ≤ eLpNorm v p (volume.restrict Q) + eLpNorm vt p (volume.restrict Q) +
            (d : ℝ≥0∞) * eLpNorm (gradNorm vx) p (volume.restrict Q) +
            (d : ℝ≥0∞) ^ 2 * eLpNorm (hessNorm vxx) p (volume.restrict Q) := by gcongr
        _ ≤ V + V + (d : ℝ≥0∞) * V + (d : ℝ≥0∞) ^ 2 * V := by gcongr
        _ = (2 + d + d ^ 2) * V := by ring
    -- the sum `u = v + w`
    have hwm := hwL
    have hsum : eLpNorm (vt + wt) p (volume.restrict Q) +
        eLpNorm (hessNorm (vxx + wxx)) p (volume.restrict Q) +
        eLpNorm (gradNorm (vx + wx)) p (volume.restrict Q) +
        eLpNorm (v + w) p (volume.restrict Q) ≤
        V + (eLpNorm wt p (volume.restrict Q) + eLpNorm (hessNorm wxx) p (volume.restrict Q) +
          eLpNorm (gradNorm wx) p (volume.restrict Q) + eLpNorm w p (volume.restrict Q)) := by
      have h1 := eLpNorm_add_le (f := vt) (g := wt) (μ := volume.restrict Q) hp1
      have h2 := eLpNorm_le_add_of_le hp1 (H := hessNorm (vxx + wxx))
        (Assembly.aestronglyMeasurable_hessNorm fun i j =>
          ((hv.2.2.2.1 i j).add (hwm.2.2.2.1 i j)).aestronglyMeasurable)
        fun z => by
          rw [Real.norm_eq_abs, abs_of_nonneg (Assembly.hessNorm_nonneg _ _)]
          exact hessNorm_add_le' vxx wxx z
      have h3 := eLpNorm_le_add_of_le hp1 (H := gradNorm (vx + wx))
        (Assembly.aestronglyMeasurable_gradNorm fun i =>
          ((hv.2.2.1 i).add (hwm.2.2.1 i)).aestronglyMeasurable)
        fun z => by
          rw [Real.norm_eq_abs, abs_of_nonneg (Assembly.gradNorm_nonneg _ _)]
          exact gradNorm_add_le' vx wx z
      have h4 := eLpNorm_add_le (f := v) (g := w) (μ := volume.restrict Q) hp1
      calc _ ≤ (eLpNorm vt p (volume.restrict Q) + eLpNorm wt p (volume.restrict Q)) +
            (eLpNorm (hessNorm vxx) p (volume.restrict Q) +
              eLpNorm (hessNorm wxx) p (volume.restrict Q)) +
            (eLpNorm (gradNorm vx) p (volume.restrict Q) +
              eLpNorm (gradNorm wx) p (volume.restrict Q)) +
            (eLpNorm v p (volume.restrict Q) + eLpNorm w p (volume.restrict Q)) := by
            gcongr
        _ = _ := by
            rw [hVdef]
            ring
    have hNA : (((1 + NA + NA * M.toNNReal * (2 + d + d ^ 2) : ℝ≥0)) : ℝ≥0∞) =
        1 + NA + NA * ENNReal.ofReal M * (2 + d + d ^ 2) := by
      push_cast
      rfl
    rw [hNA]
    calc _ ≤ V + (NA : ℝ≥0∞) * (eLpNorm f p (volume.restrict Q) +
          ENNReal.ofReal M * ((2 + d + d ^ 2) * V)) := by
          refine hsum.trans ?_
          gcongr
          refine hA.trans ?_
          gcongr
          exact hf'le.trans (by gcongr; exact hLv.trans (by gcongr))
      _ ≤ (V + NA * eLpNorm f p (volume.restrict Q) +
            NA * ENNReal.ofReal M * (2 + d + d ^ 2) * V) +
          (eLpNorm f p (volume.restrict Q) + NA * V +
            NA * ENNReal.ofReal M * (2 + d + d ^ 2) * eLpNorm f p (volume.restrict Q)) := by
          rw [mul_add]
          calc _ = V + NA * eLpNorm f p (volume.restrict Q) +
                NA * ENNReal.ofReal M * (2 + d + d ^ 2) * V := by ring
            _ ≤ _ := le_self_add
      _ = (1 + NA + NA * ENNReal.ofReal M * (2 + d + d ^ 2)) *
            (eLpNorm f p (volume.restrict Q) + V) := by ring
      _ = _ := by
          rw [hVdef]
          ring
  · -- uniqueness
    intro u' ut' ux' uxx' hu' heq' hbc' hzi'
    have hw' := hwu (u' - v) (ut' - vt) (ux' - vx) (uxx' - vxx) hzi'
      (by
        filter_upwards [heq'] with z hz
        simp only [hLvdef, Assembly.obliqueOpL, Matrix.neg_apply,
          Complex.ofReal_neg, Complex.ofReal_zero, zero_mul, sub_zero, Pi.sub_apply, mul_sub,
          Finset.sum_sub_distrib, neg_mul, Finset.sum_neg_distrib]
        linear_combination hz)
      (IsW01pZero.congr_on hQm (hbc'.sub hbcv) fun z _ => by
        simp only [Pi.sub_apply, Pi.zero_apply, mul_sub, Finset.sum_sub_distrib]
        ring)
    filter_upwards [hw'] with z hz
    simp only [Pi.sub_apply, Pi.add_apply] at hz ⊢
    rw [← hz]
    ring

end ReactionDiffusionLib.ParabolicOblique.IVP

end
