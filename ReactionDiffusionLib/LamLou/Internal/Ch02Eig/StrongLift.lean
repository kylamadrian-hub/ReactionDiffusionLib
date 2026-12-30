/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.LamLou.Ch02.IsPeriodicParabolicStrongSolution
public import ReactionDiffusionLib.LamLou.Internal.Ch02Evol.EvolCompact
import ReactionDiffusionLib.LamLou.Internal.Ch02Eig.Bridge
import ReactionDiffusionLib.LamLou.Internal.Ch02Evol.BoundaryBridge
import ReactionDiffusionLib.ParabolicEmbedding.Internal.Bounded.SpaceExtension
import ReactionDiffusionLib.ParabolicEmbedding.Internal.Bounded.TimeExtension
import ReactionDiffusionLib.ParabolicEmbedding.Internal.Bounded.WeakToStrong
import ReactionDiffusionLib.ParabolicEmbedding.Internal.Bounded.SpaceChange
import ReactionDiffusionLib.Krylov.Internal.Ch04b.Half

/-!
# Initial values of strong periodic solutions are liftable (internal)

`mem_liftSet_of_strong`: if `w` is a strong solution in the sense of
`IsPeriodicParabolicStrongSolution` (`W^{2,1}_q(Ω × (0, T])` for every `q`, classical boundary
condition), then `w(·, 0) ∈ liftSet … q T` for the Krylov boundary coefficients `β, γ` of an
`EvolSetting` on `(0, T)` whose space-first boundary coefficients agree with `p, p⁰` on
`∂Ω × [0, T]`. The lift is Chen's `W^{2,1}_q` function extended in time
(`IsW21pSobolev.exists_timeExtension`) and in space (`exists_spaceExtension`), then converted to
Krylov's class on `ℝ^{N+1}` (`IsW21pSobolev.isW12pSobolev_univ`) and restricted to the cylinder;
its boundary expression agrees a.e. with the classical one (weak = classical derivative), which
is continuous and vanishes on `∂Ω × (0, T)`. (The same pipeline as in
`ReactionDiffusionLib.ParabolicEmbedding.Bounded` for the embedding theorem.)
-/

public section

noncomputable section

namespace ReactionDiffusionLib.LamLou.Internal.Ch02Eig

open MeasureTheory Set Filter Topology TopologicalSpace TauCeti TauCeti.PDE
  ReactionDiffusionLib.Krylov ReactionDiffusionLib.ParabolicEmbedding
  ReactionDiffusionLib.ParabolicEmbedding.Bounded ReactionDiffusionLib.ParabolicOblique
  ReactionDiffusionLib.LamLou.Internal.Ch02Evol
open scoped ENNReal NNReal

variable {N : ℕ}

/-- A continuous linear functional on `EuclideanSpace` in coordinates. -/
theorem clm_apply_eq_sum (L : EuclideanSpace ℝ (Fin N) →L[ℝ] ℝ) (v : EuclideanSpace ℝ (Fin N)) :
    L v = ∑ i, v i * L (EuclideanSpace.single i 1) := by
  conv_lhs => rw [← (EuclideanSpace.basisFun (Fin N) ℝ).sum_repr v]
  simp [map_sum, map_smul, smul_eq_mul]

variable {hN : 0 < N} {Ω : Set (EuclideanSpace ℝ (Fin N))} {α : ℝ≥0} {κ K δ θ : ℝ}
  {aK : ℝ × (Fin N → ℝ) → Matrix (Fin N) (Fin N) ℝ} {bK : Fin N → ℝ × (Fin N → ℝ) → ℝ}
  {cK : ℝ × (Fin N → ℝ) → ℝ} {β : Fin N → ℝ × (Fin N → ℝ) → ℝ} {γ : ℝ × (Fin N → ℝ) → ℝ}
  {q T lam Λ k : ℝ} {a' a : EuclideanSpace ℝ (Fin N) × ℝ → Matrix (Fin N) (Fin N) ℝ}
  {b' b p' p : EuclideanSpace ℝ (Fin N) × ℝ → EuclideanSpace ℝ (Fin N)}
  {c' c p0' p0 : EuclideanSpace ℝ (Fin N) × ℝ → ℝ}

/-- **Initial values of strong periodic solutions are liftable** (see the module docstring). -/
theorem mem_liftSet_of_strong
    (S : EvolSetting hN Ω α κ K δ θ aK bK cK β γ q T lam Λ k a' b' p' c' p0')
    (hpp : ∀ X ∈ frontier Ω ×ˢ Icc 0 T, p' X = p X ∧ p0' X = p0 X)
    {w f : EuclideanSpace ℝ (Fin N) × ℝ → ℝ}
    (hw : LamLou.IsPeriodicParabolicStrongSolution Ω T a b c p p0 w f)
    {u₀ : C(closure Ω, ℝ)} (hu₀ : ∀ x : closure Ω, u₀ x = w (x, 0)) :
    u₀ ∈ liftSet Ω β γ q T := by
  have hT := S.hT
  have hΩo := S.hΩ
  have hq1 : 1 ≤ q := by linarith [S.hq, (Nat.cast_nonneg N : (0 : ℝ) ≤ N)]
  have hΩf : volume Ω < ⊤ := S.hΩb.measure_lt_top
  obtain ⟨hs, hsub, hsup, -⟩ := hw
  obtain ⟨wt, wx, wxx, hW, -⟩ := hs q (by linarith [S.hq, (Nat.cast_nonneg N : (0 : ℝ) ≤ N)])
  obtain ⟨D, hDc, hDd, hDB⟩ := exists_bc_eq_zero hsub hsup Ioc_subset_Icc_self
  have hwc : ContinuousOn w (closure Ω ×ˢ Icc 0 T) := hsub.1
  -- extension in time, then in space
  obtain ⟨Kt, -, htime⟩ := IsW21pSobolev.exists_timeExtension hq1 hΩo hΩf hT
  obtain ⟨Kx, -, hspace⟩ := exists_spaceExtension hN S.hΩ2 hq1
  obtain ⟨v, vt, vx, vxx, hv, hvu, hvz, -, -, -, -⟩ := htime T le_rfl _ _ _ _ hW
  set r : ℝ≥0∞ := ENNReal.ofReal q
  have hr1 : 1 ≤ r := ENNReal.one_le_ofReal.2 hq1
  set fF : W21Fam N := ⟨v, vt, vx, vxx⟩
  have hm : MeasurableSet (Ω ×ˢ (univ : Set ℝ)) := hΩo.measurableSet.prod MeasurableSet.univ
  have hvw := hv.isW21Weak
  obtain ⟨c1, c3, c4, c2, -⟩ := hv
  have hfq : fF.fnorm r (volume.restrict (Ω ×ˢ (univ : Set ℝ))) < ⊤ := by
    simp only [W21Fam.fnorm, fF]
    exact ENNReal.add_lt_top.2 ⟨ENNReal.add_lt_top.2 ⟨ENNReal.add_lt_top.2
      ⟨c1.eLpNorm_lt_top, c2.eLpNorm_lt_top⟩, ENNReal.sum_lt_top.2 fun i _ =>
        (c3 i).eLpNorm_lt_top⟩, ENNReal.sum_lt_top.2 fun i _ => ENNReal.sum_lt_top.2
          fun j _ => (c4 i j).eLpNorm_lt_top⟩
  have hL1 : ∀ {g : EuclideanSpace ℝ (Fin N) × ℝ → ℂ},
      MemLp g r (volume.restrict (Ω ×ˢ (univ : Set ℝ))) →
      (∀ y : EuclideanSpace ℝ (Fin N) × ℝ, y.2 ∉ Ioo (-T) (3 * T) → g y = 0) →
      eLpNorm g 1 (volume.restrict (Ω ×ˢ (univ : Set ℝ))) < ⊤ := fun {g} hg hg0 => by
    rw [← eLpNorm_indicator_eq_eLpNorm_restrict hm.nullMeasurableSet]
    have hi : MemLp ((Ω ×ˢ (univ : Set ℝ)).indicator g) r volume :=
      (memLp_indicator_iff_restrict hm.nullMeasurableSet).2 hg
    exact hi.mono_exponent_of_measure_support_ne_top (s := Ω ×ˢ Ioo (-T) (3 * T))
      (fun y hy => by
        by_cases hyΩ : y ∈ Ω ×ˢ (univ : Set ℝ)
        · rw [indicator_of_mem hyΩ]
          exact hg0 y fun ht => hy ⟨hyΩ.1, ht⟩
        · exact indicator_of_notMem hyΩ g)
      (volume_prod_Ioo_lt_top hΩf _ _).ne hr1
  have hf1 : fF.fnorm 1 (volume.restrict (Ω ×ˢ (univ : Set ℝ))) < ⊤ := by
    simp only [W21Fam.fnorm, fF]
    refine ENNReal.add_lt_top.2 ⟨ENNReal.add_lt_top.2 ⟨ENNReal.add_lt_top.2
      ⟨hL1 c1 fun y hy => (hvz y hy).1, hL1 c2 fun y hy => (hvz y hy).2.1⟩,
      ENNReal.sum_lt_top.2 fun i _ => hL1 (c3 i) fun y hy => (hvz y hy).2.2.1 i⟩,
      ENNReal.sum_lt_top.2 fun i _ => ENNReal.sum_lt_top.2 fun j _ =>
        hL1 (c4 i j) fun y hy => (hvz y hy).2.2.2 i j⟩
  have hfw : fF.IsWeak ⟨Ω ×ˢ (univ : Set ℝ), hΩo.prod isOpen_univ⟩ := by
    rwa [show (⟨interior (Ω ×ˢ (univ : Set ℝ)), isOpen_interior⟩ :
      Opens (EuclideanSpace ℝ (Fin N) × ℝ)) = ⟨Ω ×ˢ (univ : Set ℝ), hΩo.prod isOpen_univ⟩ from
        Opens.ext (hΩo.prod isOpen_univ).interior_eq] at hvw
  obtain ⟨E, hE, hEf, -⟩ := hspace fF hfw hfq hf1
  have hKr := hE.isW12pSobolev_univ hq1
  have hsob := IsW12pSobolev.mono hKr (subset_univ (parabolicCyl Ω (0 : ℝ) ∩ {z | z.1 < T}))
  -- the lift
  have hO : IsOpen (Ω ×ˢ Ioo (0 : ℝ) T) := hΩo.prod isOpen_Ioo
  have hsubO : Ω ×ˢ Ioo (0 : ℝ) T ⊆ Ω ×ˢ Ioc 0 T := prod_mono subset_rfl Ioo_subset_Ioc_self
  have hEw : (fun X => E.u X) =ᵐ[volume.restrict (Ω ×ˢ Ioo 0 T)] fun X => ((w X : ℝ) : ℂ) := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hsubO hvu,
      ae_restrict_mem hO.measurableSet] with X h1 h2
    rw [hEf X h2.1]; exact h1
  have hsf : ∀ X : EuclideanSpace ℝ (Fin N) × ℝ, Bounded.toSpaceFirst (toTimeFirst X) = X :=
    fun X => rfl
  have hder : ∀ i, (fun X => E.ux i X) =ᵐ[volume.restrict (Ω ×ˢ Ioo 0 T)]
      fun X => ((D X (EuclideanSpace.single i 1) : ℝ) : ℂ) := by
    intro i
    have h1 := hE.2.2.2.2.1 i
    have h2 : HasWeakLineDerivOn volume ⟨Ω ×ˢ Ioo 0 T, hO⟩ (fun X => ((w X : ℝ) : ℂ)) (E.ux i)
        (EuclideanSpace.single i 1, 0) := by
      refine (h1.mono ?_).congr_ae hEw
      intro X _
      simp
    exact weak_ae_eq_classical i h2 (hDc.mono (prod_mono subset_closure Ioo_subset_Icc_self))
      fun X hX => hDd X ⟨hX.1, Ioo_subset_Icc_self hX.2⟩
  refine mem_liftSet.2 ⟨_, _, _, _, fun X => ((w X : ℝ) : ℂ), ⟨hsob,
    Complex.continuous_ofReal.comp_continuousOn hwc, ?_, ?_⟩, fun x => by rw [hu₀ x]⟩
  · filter_upwards [hEw] with X hX
    simp only [Function.comp_apply, hsf]
    exact hX.symm
  · refine ⟨fun X => ∑ i, ((β i (toTimeFirst X) : ℝ) : ℂ) *
      ((D X (EuclideanSpace.single i 1) : ℝ) : ℂ) + ((γ (toTimeFirst X) : ℝ) : ℂ) *
        ((w X : ℝ) : ℂ), ?_, fun X hX => ?_, ?_⟩
    · have hIoo : closure Ω ×ˢ Ioo (0 : ℝ) T ⊆ closure Ω ×ˢ Icc 0 T :=
        prod_mono subset_rfl Ioo_subset_Icc_self
      have hβc : ∀ i, ContinuousOn (fun X => β i (toTimeFirst X)) (closure Ω ×ˢ Ioo 0 T) :=
        fun i => ((EuclideanSpace.proj i : EuclideanSpace ℝ (Fin N) →L[ℝ] ℝ).continuous
          |>.comp_continuousOn S.hpc).mono hIoo |>.congr fun X hX => S.hβ X (hIoo hX) i
      have hγc : ContinuousOn (fun X => γ (toTimeFirst X)) (closure Ω ×ˢ Ioo 0 T) :=
        (S.hp0c.mono hIoo).congr fun X hX => S.hγ X (hIoo hX)
      refine (continuousOn_finsetSum _ fun i _ => ?_).add ?_
      · exact (Complex.continuous_ofReal.comp_continuousOn (hβc i)).mul
          (Complex.continuous_ofReal.comp_continuousOn ((hDc.mono hIoo).clm_apply
            continuousOn_const))
      · exact (Complex.continuous_ofReal.comp_continuousOn hγc).mul
          (Complex.continuous_ofReal.comp_continuousOn (hwc.mono hIoo))
    · have hXc : X ∈ closure Ω ×ˢ Icc 0 T :=
        ⟨frontier_subset_closure hX.1, Ioo_subset_Icc_self hX.2⟩
      have hB := hDB X ⟨hX.1, Ioo_subset_Ioc_self hX.2⟩
      obtain ⟨hp1, hp2⟩ := hpp X ⟨hX.1, Ioo_subset_Icc_self hX.2⟩
      rw [← hp1, ← hp2, clm_apply_eq_sum] at hB
      have e : ∑ i, ((β i (toTimeFirst X) : ℝ) : ℂ) * ((D X (EuclideanSpace.single i 1) : ℝ) : ℂ) +
          ((γ (toTimeFirst X) : ℝ) : ℂ) * ((w X : ℝ) : ℂ) =
          ((∑ i, p' X i * D X (EuclideanSpace.single i 1) + p0' X * w X : ℝ) : ℂ) := by
        push_cast
        congr 1
        · exact Finset.sum_congr rfl fun i _ => by rw [S.hβ X hXc i]
        · rw [S.hγ X hXc]
      beta_reduce
      rw [e, hB]; simp
    · filter_upwards [ae_all_iff.2 hder, hEw] with X h1 h2
      simp only [Function.comp_apply, hsf]
      rw [h2]
      congr 1
      exact Finset.sum_congr rfl fun i _ => by rw [h1 i]

end ReactionDiffusionLib.LamLou.Internal.Ch02Eig

end
