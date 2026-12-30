/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.LamLou.Internal.Ch02Evol.EvolCompact
public import ReactionDiffusionLib.LamLou.Internal.Ch02Evol.InteriorKrylov
public import ReactionDiffusionLib.LamLou.Internal.Ch02Evol.KrylovToChenGen
import ReactionDiffusionLib.Krylov.Internal.Ch02.Translation

/-!
# The second half-period is controlled by the sup norm (internal)

`shift_bound`: for the homogeneous oblique problem on `(0, 2T) × Ω` in Krylov form, with the
boundary datum `g` vanishing for `t > T/2` (the output of `lift_solution` for the setting on
`(0, 2T)`), the `L_q` norms on `(0, T) × Ω` of the time-`T` translates of `u, ∂_t u, D_i u,
D_j D_i u` are at most `A M`, where `|u| ≤ M` a.e.; `A` does not depend on `u`
(`interior_bound` with the cut-off `cutUp (T/2) T`, which equals `1` for `t ≥ T`).
-/

public section

noncomputable section

namespace ReactionDiffusionLib.LamLou.Internal.Ch02Eig

open MeasureTheory Set Filter Topology TauCeti TauCeti.PDE ReactionDiffusionLib.Krylov
  ReactionDiffusionLib.ParabolicOblique ReactionDiffusionLib.LamLou.Internal.Ch02Evol
open scoped ENNReal NNReal

variable {N : ℕ}

theorem norm_le_gradNorm {X : Type*} (ux : Fin N → X → ℂ) (i : Fin N) (z : X) :
    ‖ux i z‖ ≤ gradNorm ux z := by
  unfold gradNorm
  refine Real.le_sqrt_of_sq_le ?_
  exact Finset.single_le_sum (f := fun i => ‖ux i z‖ ^ 2) (fun _ _ => sq_nonneg _)
    (Finset.mem_univ i)

theorem norm_le_hessNorm {X : Type*} (uxx : Fin N → Fin N → X → ℂ) (i j : Fin N) (z : X) :
    ‖uxx i j z‖ ≤ hessNorm uxx z := by
  unfold hessNorm
  refine Real.le_sqrt_of_sq_le ?_
  calc ‖uxx i j z‖ ^ 2 ≤ ∑ j, ‖uxx i j z‖ ^ 2 :=
        Finset.single_le_sum (f := fun j => ‖uxx i j z‖ ^ 2) (fun _ _ => sq_nonneg _)
          (Finset.mem_univ j)
    _ ≤ _ := Finset.single_le_sum (f := fun i => ∑ j, ‖uxx i j z‖ ^ 2)
        (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ i)

theorem cyl_eq_cylST (Ω : Set (EuclideanSpace ℝ (Fin N))) (T : ℝ) :
    parabolicCyl Ω (0 : ℝ) ∩ {z : ℝ × (Fin N → ℝ) | z.1 < T} = cylST Ω 0 T := by
  ext z
  simp only [cylST, parabolicCyl, halfSpace, mem_inter_iff, mem_ofPred_eq]
  rw [show ((0 : ℝ) : WithBot ℝ) < (z.1 : WithBot ℝ) ↔ 0 < z.1 from WithBot.coe_lt_coe]
  tauto

/-- The time-`T` translate of the cylinder `(T, 2T) × Ω` is `(0, T) × Ω`. -/
theorem preimage_add_cylST (Ω : Set (EuclideanSpace ℝ (Fin N))) (T : ℝ) :
    (· + ((T : ℝ), (0 : Fin N → ℝ))) ⁻¹' cylST Ω T (2 * T) =
      parabolicCyl Ω (0 : ℝ) ∩ {z : ℝ × (Fin N → ℝ) | z.1 < T} := by
  rw [cyl_eq_cylST]
  ext z
  simp only [cylST, mem_preimage, Prod.fst_add, Prod.snd_add, add_zero, mem_ofPred_eq]
  constructor
  · rintro ⟨h1, h2, h3⟩; exact ⟨by linarith, by linarith, h3⟩
  · rintro ⟨h1, h2, h3⟩; exact ⟨by linarith, by linarith, h3⟩

/-- A translated `L_q` norm on `(0, T) × Ω` is the norm on `(T, 2T) × Ω`. -/
theorem eLpNorm_shift (Ω : Set (EuclideanSpace ℝ (Fin N))) (T : ℝ) (f : ℝ × (Fin N → ℝ) → ℂ)
    (r : ℝ≥0∞) :
    eLpNorm (fun z => f (z + ((T : ℝ), (0 : Fin N → ℝ)))) r
        (volume.restrict (parabolicCyl Ω (0 : ℝ) ∩ {z | z.1 < T})) =
      eLpNorm f r (volume.restrict (cylST Ω T (2 * T))) := by
  rw [← preimage_add_cylST]
  exact eLpNorm_comp_add _ f _ r

variable {hN : 0 < N} {Ω : Set (EuclideanSpace ℝ (Fin N))} {α : ℝ≥0} {κ K δ θ : ℝ}
  {aK : ℝ × (Fin N → ℝ) → Matrix (Fin N) (Fin N) ℝ} {bK : Fin N → ℝ × (Fin N → ℝ) → ℝ}
  {cK : ℝ × (Fin N → ℝ) → ℝ} {β : Fin N → ℝ × (Fin N → ℝ) → ℝ} {γ : ℝ × (Fin N → ℝ) → ℝ}
  {q T lam Λ k : ℝ} {a : EuclideanSpace ℝ (Fin N) × ℝ → Matrix (Fin N) (Fin N) ℝ}
  {b p : EuclideanSpace ℝ (Fin N) × ℝ → EuclideanSpace ℝ (Fin N)}
  {c p0 : EuclideanSpace ℝ (Fin N) × ℝ → ℝ}

/-- **The second half-period is controlled by the sup norm** (see the module docstring). -/
theorem shift_bound
    (S₂ : EvolSetting hN Ω α κ K δ θ aK bK cK β γ q (2 * T) lam Λ k a b p c p0) :
    ∃ A : ℝ≥0∞, A ≠ ∞ ∧ ∀ (u ut : ℝ × (Fin N → ℝ) → ℂ) (ux : Fin N → ℝ × (Fin N → ℝ) → ℂ)
      (uxx : Fin N → Fin N → ℝ × (Fin N → ℝ) → ℂ) (g : ℝ × (Fin N → ℝ) → ℂ) (M : ℝ),
      0 ≤ M →
      IsW12pSobolev (ENNReal.ofReal q) (parabolicCyl Ω (0 : ℝ) ∩ {z | z.1 < 2 * T})
        u ut ux uxx →
      (∀ᵐ z ∂(volume.restrict (parabolicCyl Ω (0 : ℝ) ∩ {z | z.1 < 2 * T})),
        ut z = ∑ i, ∑ j, (aK z i j : ℂ) * uxx i j z + ∑ i, (bK i z : ℂ) * ux i z +
          (cK z : ℂ) * u z + 0) →
      IsW01pZero (ENNReal.ofReal q) (parabolicCyl Ω (0 : ℝ) ∩ {z | z.1 < 2 * T})
        (fun z => ∑ i, (β i z : ℂ) * ux i z + (γ z : ℂ) * u z - g z) →
      (∀ z : ℝ × (Fin N → ℝ), 2 * T / 4 < z.1 → g z = 0) →
      (∀ᵐ z ∂(volume.restrict (parabolicCyl Ω (0 : ℝ) ∩ {z | z.1 < 2 * T})), ‖u z‖ ≤ M) →
      eLpNorm (fun z => u (z + ((T : ℝ), (0 : Fin N → ℝ)))) (ENNReal.ofReal q)
          (volume.restrict (parabolicCyl Ω (0 : ℝ) ∩ {z | z.1 < T})) ≤ A * ENNReal.ofReal M ∧
      eLpNorm (fun z => ut (z + ((T : ℝ), (0 : Fin N → ℝ)))) (ENNReal.ofReal q)
          (volume.restrict (parabolicCyl Ω (0 : ℝ) ∩ {z | z.1 < T})) ≤ A * ENNReal.ofReal M ∧
      (∀ i, eLpNorm (fun z => ux i (z + ((T : ℝ), (0 : Fin N → ℝ)))) (ENNReal.ofReal q)
          (volume.restrict (parabolicCyl Ω (0 : ℝ) ∩ {z | z.1 < T})) ≤
        A * ENNReal.ofReal M) ∧
      ∀ i j, eLpNorm (fun z => uxx i j (z + ((T : ℝ), (0 : Fin N → ℝ)))) (ENNReal.ofReal q)
          (volume.restrict (parabolicCyl Ω (0 : ℝ) ∩ {z | z.1 < T})) ≤
        A * ENNReal.ofReal M := by
  have hT := S₂.hT
  have hT0 : 0 < T := by linarith
  have hq1 : 1 < q := by linarith [S₂.hq, (Nat.cast_nonneg N : (0 : ℝ) ≤ N)]
  obtain ⟨Nc, hNc⟩ := interior_bound S₂.ivp S₂.hΩ hq1 hT
  have hab : 2 * T / 4 < 2 * T / 2 := by linarith
  obtain ⟨Cc, hCc⟩ := exists_cutUp_bound hab
  have hCc0 : 0 ≤ Cc := (abs_nonneg _).trans (hCc 0).1
  set Q := parabolicCyl Ω (0 : ℝ) ∩ {z : ℝ × (Fin N → ℝ) | z.1 < 2 * T} with hQ
  have hQm : MeasurableSet Q := measurableSet_cyl S₂.hΩ (2 * T)
  have hQfin : volume Q ≠ ∞ := by
    have h1 : volume (toTimeFirst ⁻¹' Q) = volume Q :=
      measurePreserving_toTimeFirst.measure_preimage hQm.nullMeasurableSet
    rw [← h1, preimage_toTimeFirst_cyl, Measure.volume_eq_prod, Measure.prod_prod]
    exact ENNReal.mul_ne_top S₂.hΩb.measure_lt_top.ne (by
      rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top)
  set V : ℝ≥0∞ := (volume.restrict Q) univ ^ (ENNReal.ofReal q).toReal⁻¹ with hV
  have hVfin : V ≠ ∞ := by
    rw [hV, Measure.restrict_apply_univ]
    exact ENNReal.rpow_ne_top_of_nonneg (by positivity) hQfin
  refine ⟨(Nc : ℝ≥0∞) * (V * ENNReal.ofReal Cc), ENNReal.mul_ne_top ENNReal.coe_ne_top
    (ENNReal.mul_ne_top hVfin ENNReal.ofReal_ne_top),
    fun u ut ux uxx g M hM hu hpde hbc hg hsup => ?_⟩
  have hmain := hNc u ut ux uxx g hu hpde hbc hg
  set m := cutUp (2 * T / 4) (2 * T / 2) with hm
  -- the source term
  have hR : eLpNorm (fun z => ((deriv m z.1 : ℝ) : ℂ) * u z) (ENNReal.ofReal q)
      (volume.restrict Q) ≤ V * ENNReal.ofReal (Cc * M) := by
    refine eLpNorm_le_of_ae_bound ?_ (hsup.mono fun z hz => ?_)
    · have hdm : Continuous (deriv m) :=
        (contDiff_cutUp (2 * T / 4) (2 * T / 2)).continuous_deriv (by simp)
      exact ((Complex.continuous_ofReal.comp (hdm.comp continuous_fst)).aestronglyMeasurable).mul
        hu.1.aestronglyMeasurable
    · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul (hCc z.1).2 hz (norm_nonneg _) hCc0
  have htot : ∀ x, x ≤ eLpNorm (fun z => (m z.1 : ℂ) * u z) (ENNReal.ofReal q)
        (volume.restrict Q) +
      eLpNorm (gradNorm fun i z => (m z.1 : ℂ) * ux i z) (ENNReal.ofReal q)
        (volume.restrict Q) +
      eLpNorm (hessNorm fun i j z => (m z.1 : ℂ) * uxx i j z) (ENNReal.ofReal q)
        (volume.restrict Q) +
      eLpNorm (fun z => (m z.1 : ℂ) * ut z + ((deriv m z.1 : ℝ) : ℂ) * u z)
        (ENNReal.ofReal q) (volume.restrict Q) → x ≤ (Nc : ℝ≥0∞) * (V * ENNReal.ofReal Cc) *
        ENNReal.ofReal M := by
    intro x hx
    refine (hx.trans hmain).trans ?_
    rw [mul_assoc, mul_assoc, ← ENNReal.ofReal_mul hCc0]
    gcongr
  -- on `(T, 2T) × Ω` the cut-off is `1`
  have hQ' : cylST Ω T (2 * T) ⊆ Q := by
    rw [hQ, cyl_eq_cylST]
    exact fun z hz => ⟨by linarith [hz.1], hz.2.1, hz.2.2⟩
  have hm1 : ∀ z ∈ cylST Ω T (2 * T), m z.1 = 1 := fun z hz =>
    cutUp_of_ge hab (by linarith [hz.1])
  have hdm0 : ∀ z ∈ cylST Ω T (2 * T), deriv m z.1 = 0 := by
    intro z hz
    have hev : m =ᶠ[𝓝 z.1] fun _ => 1 := by
      filter_upwards [lt_mem_nhds (show 2 * T / 2 < z.1 by linarith [hz.1])] with t ht
      exact cutUp_of_ge hab ht.le
    rw [hev.deriv_eq, deriv_const]
  have hmS := measurableSet_cylST S₂.hΩ T (2 * T)
  have hmono : ∀ {f : ℝ × (Fin N → ℝ) → ℂ} {G : ℝ × (Fin N → ℝ) → ℝ},
      AEStronglyMeasurable f (volume.restrict Q) →
      (∀ z ∈ cylST Ω T (2 * T), ‖f z‖ ≤ G z) →
      eLpNorm f (ENNReal.ofReal q) (volume.restrict (cylST Ω T (2 * T))) ≤
        eLpNorm G (ENNReal.ofReal q) (volume.restrict Q) := fun hf hfG =>
    (eLpNorm_mono_ae_real (hf.mono_measure (Measure.restrict_mono hQ' le_rfl))
      ((ae_restrict_mem hmS).mono fun z hz => hfG z hz)).trans
      (eLpNorm_mono_measure _ (Measure.restrict_mono hQ' le_rfl))
  have hmonoC : ∀ {f F : ℝ × (Fin N → ℝ) → ℂ},
      (∀ z ∈ cylST Ω T (2 * T), f z = F z) →
      eLpNorm f (ENNReal.ofReal q) (volume.restrict (cylST Ω T (2 * T))) ≤
        eLpNorm F (ENNReal.ofReal q) (volume.restrict Q) := fun hfF =>
    (eLpNorm_congr_ae ((ae_restrict_mem hmS).mono fun z hz => hfF z hz)).le.trans
      (eLpNorm_mono_measure _ (Measure.restrict_mono hQ' le_rfl))
  refine ⟨?_, ?_, fun i => ?_, fun i j => ?_⟩
  · rw [eLpNorm_shift]
    refine htot _ ((hmonoC (F := fun z => (m z.1 : ℂ) * u z) fun z hz => ?_).trans
      (le_self_add.trans (le_self_add.trans le_self_add)))
    rw [hm1 z hz]; simp
  · rw [eLpNorm_shift]
    refine htot _ ((hmonoC (F := fun z => (m z.1 : ℂ) * ut z + ((deriv m z.1 : ℝ) : ℂ) * u z)
      fun z hz => ?_).trans le_add_self)
    rw [hm1 z hz, hdm0 z hz]; simp
  · rw [eLpNorm_shift]
    refine htot _ ((hmono (hu.2.2.1 i).aestronglyMeasurable fun z hz => ?_).trans
      (le_add_self.trans (le_self_add.trans le_self_add)))
    have := norm_le_gradNorm (fun i z => (m z.1 : ℂ) * ux i z) i z
    simpa [hm1 z hz] using this
  · rw [eLpNorm_shift]
    refine htot _ ((hmono (hu.2.2.2.1 i j).aestronglyMeasurable fun z hz => ?_).trans
      (le_add_self.trans le_self_add))
    have := norm_le_hessNorm (fun i j z => (m z.1 : ℂ) * uxx i j z) i j z
    simpa [hm1 z hz] using this

end ReactionDiffusionLib.LamLou.Internal.Ch02Eig

end
