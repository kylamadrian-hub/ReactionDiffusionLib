/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.LamLou.Internal.Ch03Per.SrcKrylov
public import ReactionDiffusionLib.LamLou.Internal.Ch03Per.SysPeriod
public import ReactionDiffusionLib.LamLou.Internal.Ch02Evol.Shift
import ReactionDiffusionLib.Krylov.Internal.Ch02.Translation
import ReactionDiffusionLib.Krylov.Internal.Ch04b.Half

/-!
# The period map of the system maps `X` into `X` (internal)

* `src_mem_liftSet`: with `T`-periodic boundary coefficients, the time-`T` value of a
  zero-initial source solution on `[0, 2T]` is liftable on `(0, T)` (the Krylov solution of
  `EvolSetting.src_solution` on `(0, 2T)`, translated by `T`; as `Ch02Evol.liftOp_mem`).
* `sysPer_mem`: if the scalar homogeneous solutions and the zero-initial source solutions on
  `[0, 2T]` have time-`T` values in `L k`, then the period map of the system maps
  `liftSys L` into itself (`u_k = h_k + z_k` on `[0, 2T]`).
* `sysPeriodX : X →L[ℝ] X`, `X = closure (liftSys L)`, compact and positive.

## Main statements

* `ReactionDiffusionLib.LamLou.Internal.Ch03Per.src_mem_liftSet`
* `ReactionDiffusionLib.LamLou.Internal.Ch03Per.sysPer_mem`
* `ReactionDiffusionLib.LamLou.Internal.Ch03Per.sysPeriodX`
-/

@[expose] public section

noncomputable section

namespace ReactionDiffusionLib.LamLou.Internal.Ch03Per

open MeasureTheory Set Filter Topology TauCeti TauCeti.PDE ReactionDiffusionLib.Krylov
  ReactionDiffusionLib.ParabolicOblique ReactionDiffusionLib.ParabolicEmbedding
open ReactionDiffusionLib.LamLou.Internal.Ch02Evol
open scoped ENNReal NNReal

section Scalar

variable {N : ℕ} {hN : 0 < N} {Ω : Set (EuclideanSpace ℝ (Fin N))} {α : ℝ≥0} {κ K δ θ : ℝ}
  {aK : ℝ × (Fin N → ℝ) → Matrix (Fin N) (Fin N) ℝ}
  {bK : Fin N → ℝ × (Fin N → ℝ) → ℝ} {cK : ℝ × (Fin N → ℝ) → ℝ}
  {β : Fin N → ℝ × (Fin N → ℝ) → ℝ} {γ : ℝ × (Fin N → ℝ) → ℝ} {q T lam Λ k : ℝ}
  {a : EuclideanSpace ℝ (Fin N) × ℝ → Matrix (Fin N) (Fin N) ℝ}
  {b p : EuclideanSpace ℝ (Fin N) × ℝ → EuclideanSpace ℝ (Fin N)}
  {c p0 : EuclideanSpace ℝ (Fin N) × ℝ → ℝ}

/-- **The time-`T` value of a zero-initial source solution is liftable.** -/
theorem src_mem_liftSet (S : EvolSetting hN Ω α κ K δ θ aK bK cK β γ q T lam Λ k a b p c p0)
    (S₂ : EvolSetting hN Ω α κ K δ θ aK bK cK β γ q (2 * T) lam Λ k a b p c p0)
    (hβper : ∀ i (s : ℝ) (y : Fin N → ℝ), β i (s + T, y) = β i (s, y))
    (hγper : ∀ (s : ℝ) (y : Fin N → ℝ), γ (s + T, y) = γ (s, y))
    {F z : EuclideanSpace ℝ (Fin N) × ℝ → ℝ} (hF : ContinuousOn F (closure Ω ×ˢ Icc 0 (2 * T)))
    (hz : IsSrcSol Ω a b p c p0 0 (2 * T) F z) (hz0 : ∀ x ∈ closure Ω, z (x, 0) = 0) :
    ∃ w ∈ liftSet Ω β γ q T, ∀ x : closure Ω, w x = z (x, T) := by
  have hT := S.hT
  obtain ⟨u, ut, ux, uxx, U, hu, -, hUc, hUae, hsol, hU0, hIm, Gc, hGcc, hGc0, hGcae⟩ :=
    EvolSetting.src_solution S₂ hF
  have hzU := IsSrcSol.eqOn S₂.evol hz hsol (fun x hx => by simp [hz0 x hx, hU0 x hx])
  set w : ℝ × (Fin N → ℝ) := ((T : ℝ), (0 : Fin N → ℝ)) with hw
  set h : EuclideanSpace ℝ (Fin N) × ℝ := ((0 : EuclideanSpace ℝ (Fin N)), T) with hh
  have hsob := (hu.comp_add w).mono (Ω' := parabolicCyl Ω (0 : ℝ) ∩ {z | z.1 < T})
    (fun z hz => by
      refine ⟨⟨?_, by simpa [hw] using hz.1.2⟩, ?_⟩
      · change ((0 : ℝ) : WithBot ℝ) < ((z.1 + T : ℝ) : WithBot ℝ)
        exact WithBot.coe_lt_coe.2 (by
          have := WithBot.coe_lt_coe.1 hz.1.1; linarith)
      · change z.1 + T < 2 * T
        have := hz.2; simp only [mem_ofPred_eq] at this; linarith)
  have hpre : (· + h) ⁻¹' (Ω ×ˢ Ioo T (2 * T)) = Ω ×ˢ Ioo 0 T := by
    ext X
    simp only [hh, mem_preimage, mem_prod, Prod.fst_add, Prod.snd_add, add_zero, mem_Ioo]
    constructor <;> rintro ⟨h1, h2, h3⟩ <;> refine ⟨h1, ?_, ?_⟩ <;> linarith
  have hmp := (measurePreserving_add_right
    (volume : Measure (EuclideanSpace ℝ (Fin N) × ℝ)) h).restrict_preimage
    (S.hΩ.measurableSet.prod measurableSet_Ioo : MeasurableSet (Ω ×ˢ Ioo T (2 * T)))
  rw [hpre] at hmp
  have hsub : Ω ×ˢ Ioo T (2 * T) ⊆ Ω ×ˢ Ioo 0 (2 * T) :=
    prod_mono subset_rfl fun t ht => ⟨by linarith [ht.1], ht.2⟩
  have hUae' := hmp.quasiMeasurePreserving.ae_eq_comp
    (ae_restrict_of_ae_restrict_of_subset (hsub.trans (prod_mono subset_rfl
      Ioo_subset_Ioc_self)) hUae)
  have hGae' := hmp.quasiMeasurePreserving.ae_eq_comp
    (ae_restrict_of_ae_restrict_of_subset hsub hGcae)
  have hmaps : ∀ X ∈ closure Ω ×ˢ Icc 0 T, X + h ∈ closure Ω ×ˢ Icc 0 (2 * T) :=
    fun X hX => ⟨by simpa [hh] using hX.1, by simp only [hh, Prod.snd_add]; linarith [hX.2.1],
      by simp only [hh, Prod.snd_add]; linarith [hX.2.2]⟩
  have hcont : ContinuousOn (fun X => U (X + h)) (closure Ω ×ˢ Icc 0 T) :=
    hUc.comp (continuous_id.add continuous_const).continuousOn hmaps
  have hTc : ContinuousOn (fun x : EuclideanSpace ℝ (Fin N) => z (x, T)) (closure Ω) :=
    hz.cont.comp (continuous_id.prodMk continuous_const).continuousOn
      fun x hx => ⟨hx, hT.le, by linarith⟩
  refine ⟨⟨fun x => z (x, T), hTc.comp_continuous continuous_subtype_val fun x => x.2⟩,
    mem_liftSet.2 ⟨_, _, _, _, fun X => U (X + h), ⟨hsob, hcont, ?_,
    fun X => Gc (X + h), ?_, ?_, ?_⟩, fun x => ?_⟩, fun x => rfl⟩
  · filter_upwards [hUae'] with X hX
    simp only [Function.comp_apply] at hX ⊢
    rw [hX, toTimeFirst_add_time]
  · exact hGcc.comp (continuous_id.add continuous_const).continuousOn fun X hX =>
      hmaps X ⟨hX.1, hX.2.1.le, hX.2.2.le⟩
  · intro X hX
    exact hGc0 _ ⟨by simpa [hh] using hX.1, by simp only [hh, Prod.snd_add]; linarith [hX.2.1],
      by simp only [hh, Prod.snd_add]; linarith [hX.2.2]⟩
  · filter_upwards [hGae'] with X hX
    simp only [Function.comp_apply] at hX ⊢
    rw [← hX, toTimeFirst_add_time]
    congr 1
    · refine Finset.sum_congr rfl fun i _ => ?_
      rw [show toTimeFirst X + w = ((toTimeFirst X).1 + T, (toTimeFirst X).2) by
        ext <;> simp [hw], hβper]
    · rw [show toTimeFirst X + w = ((toTimeFirst X).1 + T, (toTimeFirst X).2) by
        ext <;> simp [hw], hγper]
  · have hx : ((x : EuclideanSpace ℝ (Fin N)), (0 : ℝ)) + h =
        ((x : EuclideanSpace ℝ (Fin N)), T) := by
      ext <;> simp [hh]
    have hxT : ((x : EuclideanSpace ℝ (Fin N)), T) ∈ closure Ω ×ˢ Icc 0 (2 * T) :=
      ⟨x.2, hT.le, by linarith⟩
    beta_reduce
    rw [hx]
    refine Complex.ext ?_ (by simp [hIm _ hxT])
    simp only [ContinuousMap.coe_mk, Complex.ofReal_re]
    exact (hzU x x.2 T ⟨hT.le, by linarith⟩).symm

end Scalar

section System

variable {N K : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin N))}
  {a : Fin K → EuclideanSpace ℝ (Fin N) × ℝ → Matrix (Fin N) (Fin N) ℝ}
  {b p : Fin K → EuclideanSpace ℝ (Fin N) × ℝ → EuclideanSpace ℝ (Fin N)}
  {p0 : Fin K → EuclideanSpace ℝ (Fin N) × ℝ → ℝ}
  {C : EuclideanSpace ℝ (Fin N) × ℝ → Matrix (Fin K) (Fin K) ℝ} {T lam Λ M : ℝ}

/-- Restriction of a solution of the system to an earlier subinterval. -/
theorem IsSysSol.mono_right {s t t' : ℝ} {u : Fin K → EuclideanSpace ℝ (Fin N) × ℝ → ℝ}
    (ht : t' ≤ t) (hu : IsSysSol Ω a b p p0 C s t u) : IsSysSol Ω a b p p0 C s t' u :=
  fun k => (hu k).mono_right ht

variable [CompactSpace (closure Ω)]

/-- **The period map of the system maps `liftSys L` into itself.** See the module docstring. -/
theorem sysPer_mem (H : SysBase Ω lam Λ M T a b p p0 C)
    {L L₂ : Fin K → Submodule ℝ C(closure Ω, ℝ)} (Sv : SysSolvers Ω T a b p p0 L)
    (H₂ : SysBase Ω lam Λ M (2 * T) a b p p0 C) (Sv₂ : SysSolvers Ω (2 * T) a b p p0 L₂)
    (hLL : ∀ k, L k ≤ L₂ k)
    (hhT : ∀ k, ∀ y ∈ L k, ∀ h : EuclideanSpace ℝ (Fin N) × ℝ → ℝ,
      IsSrcSol Ω (a k) (b k) (p k) (fun _ => 0) (p0 k) 0 (2 * T) (fun _ => 0) h →
      (∀ x : closure Ω, h (x, 0) = y x) → ∃ w ∈ L k, ∀ x : closure Ω, w x = h (x, T))
    (hzT : ∀ k (F z : EuclideanSpace ℝ (Fin N) × ℝ → ℝ),
      ContinuousOn F (closure Ω ×ˢ Icc 0 (2 * T)) →
      IsSrcSol Ω (a k) (b k) (p k) (fun _ => 0) (p0 k) 0 (2 * T) F z →
      (∀ x ∈ closure Ω, z (x, 0) = 0) → ∃ w ∈ L k, ∀ x : closure Ω, w x = z (x, T))
    (y : liftSys L) : sysPer H Sv y ∈ liftSys L := by
  have hT := H.hT
  have hy2 : (y : C(closure Ω × Fin K, ℝ)) ∈ liftSys L₂ :=
    mem_liftSys.2 fun k => hLL k (mem_liftSys.1 y.2 k)
  obtain ⟨u, hu, hu0⟩ := liftSys_le H₂ Sv₂ hy2
  have happ := sysPer_apply H Sv y (hu.mono_right (by linarith)) hu0
  refine mem_liftSys.2 fun k => ?_
  choose Kh hKh using Sv₂.hL
  obtain ⟨h, hh, hh0, -⟩ := hKh k _ (hLL k (mem_liftSys.1 y.2 k))
  have hz : IsSrcSol Ω (a k) (b k) (p k) (fun _ => 0) (p0 k) 0 (2 * T)
      (fun X => ∑ l, C X k l * u l X) (fun X => u k X - h X) :=
    ((hu k).sub hh).congr_src fun X _ => sub_zero _
  have hF : ContinuousOn (fun X => ∑ l, C X k l * u l X) (closure Ω ×ˢ Icc 0 (2 * T)) :=
    continuousOn_finsetSum _ fun l _ =>
      ((continuous_apply l).comp_continuousOn ((continuous_apply k).comp_continuousOn
        H₂.hC)).mul (hu l).cont
  obtain ⟨w₁, hw₁, hw₁e⟩ := hhT k _ (mem_liftSys.1 y.2 k) h hh hh0
  obtain ⟨w₂, hw₂, hw₂e⟩ := hzT k _ _ hF hz (fun x hx => by
    rw [hu0 (⟨x, hx⟩, k), hh0 ⟨x, hx⟩]; simp)
  have e : sliceL k (sysPer H Sv y) = w₁ + w₂ := by
    ext x
    rw [sliceL_apply, happ (x, k), ContinuousMap.add_apply, hw₁e x, hw₂e x]
    ring
  rw [e]
  exact add_mem hw₁ hw₂

/-- **The period map of the system on `X = closure (liftSys L)`.** -/
def sysPeriodX (H : SysBase Ω lam Λ M T a b p p0 C)
    {L : Fin K → Submodule ℝ C(closure Ω, ℝ)} (Sv : SysSolvers Ω T a b p p0 L)
    (hmem : ∀ y : liftSys L, sysPer H Sv y ∈ liftSys L) :
    absSpace (liftSys L) →L[ℝ] absSpace (liftSys L) :=
  (sysPeriod H Sv).codRestrict _ (absExt_mem (Real.exp_pos _).le (norm_sysPer_le H Sv)
    fun y => Submodule.le_topologicalClosure _ (hmem y))

theorem coe_sysPeriodX (H : SysBase Ω lam Λ M T a b p p0 C)
    {L : Fin K → Submodule ℝ C(closure Ω, ℝ)} (Sv : SysSolvers Ω T a b p p0 L)
    (hmem : ∀ y : liftSys L, sysPer H Sv y ∈ liftSys L) (y : absSpace (liftSys L)) :
    ((sysPeriodX H Sv hmem y : absSpace (liftSys L)) : C(closure Ω × Fin K, ℝ)) =
      sysPeriod H Sv y := rfl

theorem isCompactOperator_sysPeriodX (H : SysBase Ω lam Λ M T a b p p0 C)
    {L : Fin K → Submodule ℝ C(closure Ω, ℝ)} (Sv : SysSolvers Ω T a b p p0 L)
    (hmem : ∀ y : liftSys L, sysPer H Sv y ∈ liftSys L) :
    IsCompactOperator (sysPeriodX H Sv hmem) :=
  (isCompactOperator_sysPeriod H Sv).codRestrict _ (Submodule.isClosed_topologicalClosure _)

end System

end ReactionDiffusionLib.LamLou.Internal.Ch03Per

end
