/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.ParabolicEmbedding.Defs.IsW21pSobolev
public import ReactionDiffusionLib.ParabolicEmbedding.Internal.Bounded.WeakToStrong
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.Analysis.Normed.Group.Bounded

/-!
# Classical functions are in `W^{2,1}_p` (internal)

A function with classical directional derivatives `F_t`, `D_i F`, `D_l D_i F` at every point of an
open set `Q` of finite measure, all continuous on a compact `K ⊇ Q`, belongs to `W^{2,1}_p(Q)`
(Chen, Ch. 2, Definition 1.1, `IsW21pSobolev`), with these derivatives; and `W^{2,1}_p` restricts
to open subsets. Used for the barriers of the Krylov–Safonov theory (Lam–Lou, Theorem 1.2.5).

## Main statements

* `ReactionDiffusionLib.LamLou.Internal.Ch01KS.isW21pSobolev_of_classical`
* `ReactionDiffusionLib.LamLou.Internal.Ch01KS.isW21pSobolev_mono`
-/

public section

noncomputable section

namespace ReactionDiffusionLib.LamLou.Internal.Ch01KS

open MeasureTheory Set Filter TauCeti ReactionDiffusionLib.ParabolicEmbedding
open scoped ENNReal

variable {n : ℕ}

local notation "𝔼" => EuclideanSpace ℝ (Fin n)

/-- `W^{2,1}_p` restricts to open subsets. -/
theorem isW21pSobolev_mono {p : ℝ} {Q Q' : Set (𝔼 × ℝ)} (hQQ : Q' ⊆ Q) {u ut : 𝔼 × ℝ → ℂ}
    {ux : Fin n → 𝔼 × ℝ → ℂ} {uxx : Fin n → Fin n → 𝔼 × ℝ → ℂ}
    (h : IsW21pSobolev p Q u ut ux uxx) : IsW21pSobolev p Q' u ut ux uxx := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h
  have hr : volume.restrict Q' ≤ volume.restrict Q := Measure.restrict_mono hQQ le_rfl
  have hi : (⟨interior Q', isOpen_interior⟩ : TopologicalSpace.Opens (𝔼 × ℝ)) ≤
      ⟨interior Q, isOpen_interior⟩ := interior_mono hQQ
  exact ⟨h1.mono_measure hr, fun i => (h2 i).mono_measure hr, fun i j => (h3 i j).mono_measure hr,
    h4.mono_measure hr, fun i => (h5 i).mono hi, fun i j => (h6 i j).mono hi, h7.mono hi⟩

/-- `MemLp` of a function continuous on a compact superset of a set of finite measure. -/
theorem memLp_ofReal_of_continuousOn {p : ℝ≥0∞} {Q K : Set (𝔼 × ℝ)} (hQ : MeasurableSet Q)
    (hK : IsCompact K) (hQK : Q ⊆ K) {F : 𝔼 × ℝ → ℝ} (hF : ContinuousOn F K) :
    MemLp (fun X => (F X : ℂ)) p (volume.restrict Q) := by
  have : IsFiniteMeasure (volume.restrict Q) :=
    isFiniteMeasure_restrict.mpr ((measure_mono hQK).trans_lt hK.measure_lt_top).ne
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hF
  refine MemLp.of_bound ((Complex.continuous_ofReal.comp_continuousOn
    (hF.mono hQK)).aestronglyMeasurable hQ) C ((ae_restrict_mem hQ).mono fun X hX => ?_)
  rw [Complex.norm_real]
  exact hC X (hQK hX)

/-- **Classical functions are in `W^{2,1}_p`.** -/
theorem isW21pSobolev_of_classical {p : ℝ} {Q K : Set (𝔼 × ℝ)} (hQ : IsOpen Q)
    (hK : IsCompact K) (hQK : Q ⊆ K) {F Ft : 𝔼 × ℝ → ℝ} {Fx : Fin n → 𝔼 × ℝ → ℝ}
    {Fxx : Fin n → Fin n → 𝔼 × ℝ → ℝ} (hF : ContinuousOn F K) (hFt : ContinuousOn Ft K)
    (hFx : ∀ i, ContinuousOn (Fx i) K) (hFxx : ∀ i l, ContinuousOn (Fxx i l) K)
    (hdt : ∀ X ∈ Q, HasLineDerivAt ℝ F (Ft X) X ((0 : 𝔼), (1 : ℝ)))
    (hdx : ∀ X ∈ Q, ∀ i, HasLineDerivAt ℝ F (Fx i X) X (EuclideanSpace.single i (1 : ℝ), 0))
    (hdxx : ∀ X ∈ Q, ∀ i l,
      HasLineDerivAt ℝ (Fx i) (Fxx i l X) X (EuclideanSpace.single l (1 : ℝ), 0)) :
    IsW21pSobolev p Q (fun X => (F X : ℂ)) (fun X => (Ft X : ℂ)) (fun i X => (Fx i X : ℂ))
      (fun i j X => (Fxx i j X : ℂ)) := by
  have hQm := hQ.measurableSet
  have hint : interior Q = Q := hQ.interior_eq
  have hli {G : 𝔼 × ℝ → ℝ} (hG : ContinuousOn G K) :
      LocallyIntegrableOn (fun X => (G X : ℂ)) (⟨interior Q, isOpen_interior⟩ :
        TopologicalSpace.Opens (𝔼 × ℝ)) volume := by
    have : ContinuousOn (fun X => (G X : ℂ)) (interior Q) :=
      Complex.continuous_ofReal.comp_continuousOn (hG.mono (by rw [hint]; exact hQK))
    exact this.locallyIntegrableOn isOpen_interior.measurableSet
  have hc {G G' : 𝔼 × ℝ → ℝ} {v : 𝔼 × ℝ} {X : 𝔼 × ℝ} (h : HasLineDerivAt ℝ G (G' X) X v) :
      HasLineDerivAt ℝ (fun X => (G X : ℂ)) ((G' X : ℝ) : ℂ) X v :=
    HasDerivAt.ofReal_comp h
  refine ⟨memLp_ofReal_of_continuousOn hQm hK hQK hF,
    fun i => memLp_ofReal_of_continuousOn hQm hK hQK (hFx i),
    fun i j => memLp_ofReal_of_continuousOn hQm hK hQK (hFxx i j),
    memLp_ofReal_of_continuousOn hQm hK hQK hFt, fun i => ?_, fun i j => ?_, ?_⟩
  · exact hasWeakLineDerivOn_of_hasLineDerivAt (hli hF) (hli (hFx i))
      fun X hX => hc (hdx X (by simpa [hint] using hX) i)
  · exact hasWeakLineDerivOn_of_hasLineDerivAt (hli (hFx i)) (hli (hFxx i j))
      fun X hX => hc (hdxx X (by simpa [hint] using hX) i j)
  · exact hasWeakLineDerivOn_of_hasLineDerivAt (hli hF) (hli hFt)
      fun X hX => hc (hdt X (by simpa [hint] using hX))

/-- `c F − u ∈ W^{2,1}_p(Q)` for `F, u ∈ W^{2,1}_p(Q)` (real fields, complex coercions). -/
theorem isW21pSobolev_comb {p : ℝ} {Q : Set (𝔼 × ℝ)} (c : ℝ) {F Ft u ut : 𝔼 × ℝ → ℝ}
    {Fx ux : Fin n → 𝔼 × ℝ → ℝ} {Fxx uxx : Fin n → Fin n → 𝔼 × ℝ → ℝ}
    (hF : IsW21pSobolev p Q (fun X => (F X : ℂ)) (fun X => (Ft X : ℂ)) (fun i X => (Fx i X : ℂ))
      (fun i j X => (Fxx i j X : ℂ)))
    (hu : IsW21pSobolev p Q (fun X => (u X : ℂ)) (fun X => (ut X : ℂ)) (fun i X => (ux i X : ℂ))
      (fun i j X => (uxx i j X : ℂ))) :
    IsW21pSobolev p Q (fun X => ((c * F X - u X : ℝ) : ℂ)) (fun X => ((c * Ft X - ut X : ℝ) : ℂ))
      (fun i X => ((c * Fx i X - ux i X : ℝ) : ℂ))
      (fun i j X => ((c * Fxx i j X - uxx i j X : ℝ) : ℂ)) := by
  obtain ⟨f1, f2, f3, f4, f5, f6, f7⟩ := hF
  obtain ⟨u1, u2, u3, u4, u5, u6, u7⟩ := hu
  have hfun (G H : 𝔼 × ℝ → ℝ) : (fun X => ((c * G X - H X : ℝ) : ℂ)) =
      (c : ℂ) • (fun X => (G X : ℂ)) - fun X => (H X : ℂ) := by
    funext X; simp [Complex.real_smul]
  refine ⟨?_, fun i => ?_, fun i j => ?_, ?_, fun i => ?_, fun i j => ?_, ?_⟩
  · rw [hfun]; exact (f1.const_smul _).sub u1
  · beta_reduce; rw [hfun]; exact ((f2 i).const_smul _).sub (u2 i)
  · beta_reduce; rw [hfun]; exact ((f3 i j).const_smul _).sub (u3 i j)
  · rw [hfun]; exact (f4.const_smul _).sub u4
  · beta_reduce; rw [hfun, hfun]; exact ((f5 i).const_smul _).sub (u5 i)
  · beta_reduce; rw [hfun, hfun]; exact ((f6 i j).const_smul _).sub (u6 i j)
  · rw [hfun, hfun]; exact (f7.const_smul _).sub u7

end ReactionDiffusionLib.LamLou.Internal.Ch01KS

end
