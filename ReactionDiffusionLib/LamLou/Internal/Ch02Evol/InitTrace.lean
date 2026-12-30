/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.LamLou.Internal.Ch02Evol.KrylovToChenGen
public import ReactionDiffusionLib.ParabolicOblique.IsW12pZeroInitial
public import PaperLib.Analysis.EllipticPDE.TubularProjection
import ReactionDiffusionLib.ParabolicEmbedding.SobolevEmbeddingBounded
import ReactionDiffusionLib.LamLou.Internal.Ch01Huska.Translate

/-!
# The initial value of a function with zero initial value (internal)

If `w ∈ W̊^{1,2}_q((0, T) × Ω)` (Krylov's Definition 2.5.1: the extension by zero to `t ≤ 0` is
in `W^{1,2}_q((−∞, T) × Ω)`), `q > N + 2`, and `W` is continuous on `Ω̄ × [0, T]` and equal to `w`
a.e., then `W(·, 0) = 0` on `Ω̄` (`eq_zero_of_isW12pZeroInitial`).

Proof: the zero extension, restricted to `(−1, T) × Ω` and shifted by one unit of time, is in
Chen's `W^{2,1}_q(Ω × (0, T + 1])`; its continuous representative from the parabolic Sobolev
embedding vanishes on `Ω̄ × [0, 1]` and equals `W(·, · − 1)` on `Ω̄ × [1, T + 1]`.

## Main statements

* `ReactionDiffusionLib.LamLou.Internal.Ch02Evol.eq_zero_of_isW12pZeroInitial`
* `ReactionDiffusionLib.LamLou.Internal.Ch02Evol.eqOn_closure_of_ae_eq`
-/

public section

namespace ReactionDiffusionLib.LamLou.Internal.Ch02Evol

open MeasureTheory Set Filter Topology ReactionDiffusionLib.Krylov
  ReactionDiffusionLib.ParabolicOblique ReactionDiffusionLib.ParabolicEmbedding
open scoped ENNReal

variable {n : ℕ}

attribute [local instance] volume_isAddHaarMeasure_eprod'

/-- Two functions continuous on `Ω̄ × [s, t]` (`s < t`) that agree a.e. on `Ω × (s, t)` agree on
`Ω̄ × [s, t]`. -/
theorem eqOn_closure_of_ae_eq {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsOpen Ω) {s t : ℝ}
    (hst : s < t) {f g : EuclideanSpace ℝ (Fin n) × ℝ → ℂ}
    (hf : ContinuousOn f (closure Ω ×ˢ Icc s t)) (hg : ContinuousOn g (closure Ω ×ˢ Icc s t))
    (hfg : f =ᵐ[volume.restrict (Ω ×ˢ Ioo s t)] g) : EqOn f g (closure Ω ×ˢ Icc s t) := by
  have hU : IsOpen (Ω ×ˢ Ioo s t) := hΩ.prod isOpen_Ioo
  have hsub : Ω ×ˢ Ioo s t ⊆ closure Ω ×ˢ Icc s t :=
    prod_mono subset_closure Ioo_subset_Icc_self
  have h1 : EqOn f g (Ω ×ˢ Ioo s t) :=
    Measure.eqOn_open_of_ae_eq hfg hU (hf.mono hsub) (hg.mono hsub)
  refine h1.of_subset_closure hf hg hsub ?_
  rw [closure_prod_eq, closure_Ioo hst.ne]

/-- **The initial value of a `W̊^{1,2}_q` function vanishes** (`q > N + 2`, `C²` domain). -/
theorem eq_zero_of_isW12pZeroInitial {hn : 0 < n} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ2 : EllipticPDE.IsC2Domain hn Ω) (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    {q : ℝ} (hq : (n : ℝ) + 2 < q) {T : ℝ} (hT : 0 < T)
    {w wt : ℝ × (Fin n → ℝ) → ℂ} {wx : Fin n → ℝ × (Fin n → ℝ) → ℂ}
    {wxx : Fin n → Fin n → ℝ × (Fin n → ℝ) → ℂ}
    (hw : IsW12pZeroInitial (ENNReal.ofReal q) Ω T w wt wx wxx)
    {W : EuclideanSpace ℝ (Fin n) × ℝ → ℂ} (hWc : ContinuousOn W (closure Ω ×ˢ Icc 0 T))
    (hWae : W =ᵐ[volume.restrict (Ω ×ˢ Ioo 0 T)] w ∘ toTimeFirst) :
    ∀ x ∈ closure Ω, W (x, 0) = 0 := by
  intro x hx
  have hq0 : 0 < q := by linarith
  have hq1 : 1 ≤ q := by linarith
  have hfrac : ((n : ℝ) + 2) / q < 1 := (div_lt_one hq0).2 hq
  have hfrac0 : 0 < ((n : ℝ) + 2) / q := by positivity
  have hm0 : 0 < 2 - ((n : ℝ) + 2) / q := by linarith
  have hmZ : ∀ k : ℤ, 2 - ((n : ℝ) + 2) / q ≠ k := by
    intro k hk
    have h1 : (1 : ℝ) < k := by rw [← hk]; linarith
    have h2 : (k : ℝ) < 2 := by rw [← hk]; linarith
    have h1' : (1 : ℤ) < k := by exact_mod_cast h1
    have h2' : k < (2 : ℤ) := by exact_mod_cast h2
    omega
  -- the zero extension on `(−1, T) × Ω`, in Chen's class
  set wz : ℝ × (Fin n → ℝ) → ℂ := (halfSpace n (0 : ℝ)).indicator w with hwz
  have hsubQ : cylST Ω (-1) T ⊆ parabolicCyl Ω ⊥ ∩ {z | z.1 < T} := by
    intro z hz
    exact ⟨⟨WithBot.bot_lt_coe _, hz.2.2⟩, hz.2.1⟩
  have hA := isW21pSobolev_of_isW12pSobolev_sub hΩ hΩb hq1 hsubQ hw.2
  set h : EuclideanSpace ℝ (Fin n) × ℝ := (0, -1) with hh
  have hB := Ch01Huska.isW21pSobolev_comp_add_right
    (hΩ.measurableSet.prod measurableSet_Ioc) h hA
  have hset : (· + h) ⁻¹' (Ω ×ˢ Ioc (-1) T) = Ω ×ˢ Ioc 0 (T + 1) := by
    ext X
    simp only [hh, mem_preimage, mem_prod, Prod.fst_add, Prod.snd_add, add_zero, mem_Ioc]
    constructor <;> rintro ⟨h1, h2, h3⟩ <;> refine ⟨h1, ?_, ?_⟩ <;> linarith
  rw [hset] at hB
  obtain ⟨C, hC⟩ := parabolic_sobolev_embedding hn hΩ2 hq1 hm0 hmZ
    (by linarith : (0 : ℝ) < T + 1)
  obtain ⟨V, hVc, hVae, -, -⟩ := hC (T + 1) le_rfl _ _ _ _ hB
  rw [closure_prod_eq, closure_Ioc (by linarith : (0 : ℝ) ≠ T + 1)] at hVc
  have hVae' : V =ᵐ[volume.restrict (Ω ×ˢ Ioc 0 (T + 1))]
      fun X => wz (toTimeFirst (X + h)) := hVae
  -- `V = 0` on `Ω̄ × [0, 1]`
  have h01 : EqOn V (fun _ => 0) (closure Ω ×ˢ Icc 0 1) := by
    refine eqOn_closure_of_ae_eq hΩ one_pos
      (hVc.mono (prod_mono subset_rfl (Icc_subset_Icc_right (by linarith))))
      continuousOn_const ?_
    have hle := ae_restrict_of_ae_restrict_of_subset
      (prod_mono subset_rfl (fun t ht => ⟨ht.1, by linarith [ht.2]⟩) :
        Ω ×ˢ Ioo (0 : ℝ) 1 ⊆ Ω ×ˢ Ioc 0 (T + 1)) hVae'
    filter_upwards [hle, ae_restrict_mem (hΩ.measurableSet.prod measurableSet_Ioo)] with X hX hXm
    rw [hX, hwz, indicator_of_notMem]
    simp only [halfSpace, toTimeFirst, hh, mem_ofPred_eq, Prod.snd_add, not_lt]
    exact WithBot.coe_le_coe.2 (by linarith [hXm.2.2])
  -- `V = W(· − 1)` on `Ω̄ × [1, T + 1]`
  have hWs : ContinuousOn (fun X => W (X + h)) (closure Ω ×ˢ Icc 1 (T + 1)) := by
    refine hWc.comp (continuous_id.add continuous_const).continuousOn fun X hX => ?_
    refine ⟨by simpa [hh] using hX.1, ?_, ?_⟩ <;> simp only [hh, Prod.snd_add] <;>
      linarith [hX.2.1, hX.2.2]
  have h1T : EqOn V (fun X => W (X + h)) (closure Ω ×ˢ Icc 1 (T + 1)) := by
    refine eqOn_closure_of_ae_eq hΩ (by linarith)
      (hVc.mono (prod_mono subset_rfl (Icc_subset_Icc_left zero_le_one))) hWs ?_
    have hle := ae_restrict_of_ae_restrict_of_subset
      (prod_mono subset_rfl (fun t ht => ⟨by linarith [ht.1], ht.2.le⟩) :
        Ω ×ˢ Ioo (1 : ℝ) (T + 1) ⊆ Ω ×ˢ Ioc 0 (T + 1)) hVae'
    have hpre : (· + h) ⁻¹' (Ω ×ˢ Ioo 0 T) = Ω ×ˢ Ioo 1 (T + 1) := by
      ext X
      simp only [hh, mem_preimage, mem_prod, Prod.fst_add, Prod.snd_add, add_zero, mem_Ioo]
      constructor <;> rintro ⟨h1, h2, h3⟩ <;> refine ⟨h1, ?_, ?_⟩ <;> linarith
    have hmp := (measurePreserving_add_right
      (volume : Measure (EuclideanSpace ℝ (Fin n) × ℝ)) h).restrict_preimage
      (hΩ.measurableSet.prod measurableSet_Ioo : MeasurableSet (Ω ×ˢ Ioo (0 : ℝ) T))
    rw [hpre] at hmp
    have hW2 := hmp.quasiMeasurePreserving.ae_eq_comp hWae
    filter_upwards [hle, hW2, ae_restrict_mem (hΩ.measurableSet.prod measurableSet_Ioo)]
      with X hX hX2 hXm
    rw [hX, hwz, indicator_of_mem]
    · exact hX2.symm
    · simp only [halfSpace, toTimeFirst, hh, mem_ofPred_eq, Prod.snd_add]
      exact WithBot.coe_lt_coe.2 (by linarith [hXm.2.1])
  have e1 := h01 (show (x, (1 : ℝ)) ∈ closure Ω ×ˢ Icc 0 1 from ⟨hx, zero_le_one, le_rfl⟩)
  have e2 := h1T (show (x, (1 : ℝ)) ∈ closure Ω ×ˢ Icc 1 (T + 1) from
    ⟨hx, le_rfl, by linarith⟩)
  simp only [hh] at e2
  have e3 : ((x, (1 : ℝ)) + ((0 : EuclideanSpace ℝ (Fin n)), (-1 : ℝ))) = (x, 0) := by
    ext <;> simp
  rw [e3] at e2
  rw [← e2]
  exact e1

end ReactionDiffusionLib.LamLou.Internal.Ch02Evol

end
