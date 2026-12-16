/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.Krylov.Internal.Ch02.SliceFourier
public import Mathlib.Topology.Homeomorph.Defs
public import Mathlib.Topology.Algebra.Group.Basic

/-!
# Translations in `W^{1,2}_p(Ω)`

Infrastructure for Krylov, GSM 96, Definition 2.2.1 (p. 51). If `u ∈ W^{1,2}_p(Ω)` with Sobolev
derivatives `u_t, D_i u, D_j D_i u`, then for `w ∈ ℝ^{d+1}` the translate `u(· + w)` belongs to
`W^{1,2}_p(Ω − w)` with the translated Sobolev derivatives (`IsW12pSobolev.comp_add`). For time
translations of `ℝ^{d+1}_T`: `ℝ^{d+1}_T − (s, 0) = ℝ^{d+1}_{T − s}` (`preimage_halfSpace`).
-/

@[expose] public section

namespace ReactionDiffusionLib.Krylov

open MeasureTheory Filter Topology Set
open scoped ENNReal

variable {d : ℕ}

attribute [local instance] volume_isAddRightInvariant_prod

theorem update_add (x y : Fin d → ℝ) (i : Fin d) (s : ℝ) :
    Function.update x i s + y = Function.update (x + y) i (s + y i) := by
  ext j
  by_cases h : j = i
  · subst h; simp
  · simp [h]

theorem IsBddContExtendsToClosure.comp_add {Ω : Set (ℝ × (Fin d → ℝ))}
    {g : ℝ × (Fin d → ℝ) → ℂ} (hg : IsBddContExtendsToClosure Ω g) (w : ℝ × (Fin d → ℝ)) :
    IsBddContExtendsToClosure ((· + w) ⁻¹' Ω) (fun z => g (z + w)) := by
  obtain ⟨⟨C, hC⟩, hgc, G, hGc, hGe⟩ := hg
  have hc : Continuous fun z : ℝ × (Fin d → ℝ) => z + w := continuous_id.add continuous_const
  refine ⟨⟨C, fun z hz => hC _ hz⟩, hgc.comp hc.continuousOn fun z hz => hz,
    fun z => G (z + w), ?_, fun z hz => hGe hz⟩
  have hcl : closure ((· + w) ⁻¹' Ω) = (· + w) ⁻¹' closure Ω :=
    ((Homeomorph.addRight w).preimage_closure Ω).symm
  rw [hcl]
  exact hGc.comp hc.continuousOn fun z hz => hz

theorem IsC12BarWitness.comp_add {Ω : Set (ℝ × (Fin d → ℝ))} {v vt : ℝ × (Fin d → ℝ) → ℂ}
    {vx : Fin d → ℝ × (Fin d → ℝ) → ℂ} {vxx : Fin d → Fin d → ℝ × (Fin d → ℝ) → ℂ}
    (hv : IsC12BarWitness Ω v vt vx vxx) (w : ℝ × (Fin d → ℝ)) :
    IsC12BarWitness ((· + w) ⁻¹' Ω) (fun z => v (z + w)) (fun z => vt (z + w))
      (fun i z => vx i (z + w)) (fun i j z => vxx i j (z + w)) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hv
  refine ⟨fun z hz => ?_, fun i z hz => ?_, fun i j z hz => ?_, h4.comp_add w, h5.comp_add w,
    fun i => (h6 i).comp_add w, fun i j => (h7 i j).comp_add w⟩
  · exact (h1 (z + w) hz).comp_add_const z.1 w.1
  · have h := (h2 i (z + w) hz).comp_add_const (z.2 i) (w.2 i)
    convert h using 2 with s
    beta_reduce
    rw [Prod.snd_add, ← update_add]
    rfl
  · have h := (h3 i j (z + w) hz).comp_add_const (z.2 j) (w.2 j)
    convert h using 2 with s
    beta_reduce
    rw [Prod.snd_add, ← update_add]
    rfl

/-- Translations preserve `L_p` norms: `‖g(· + w)‖_{L_p(Ω − w)} = ‖g‖_{L_p(Ω)}`. -/
theorem eLpNorm_comp_add (Ω : Set (ℝ × (Fin d → ℝ))) (g : ℝ × (Fin d → ℝ) → ℂ)
    (w : ℝ × (Fin d → ℝ)) (p : ℝ≥0∞) :
    eLpNorm (fun z => g (z + w)) p (volume.restrict ((· + w) ⁻¹' Ω)) =
      eLpNorm g p (volume.restrict Ω) := by
  have he : MeasurableEmbedding fun z : ℝ × (Fin d → ℝ) => z + w :=
    (MeasurableEquiv.addRight w).measurableEmbedding
  have hp := MeasurePreserving.restrict_preimage_emb
    (measurePreserving_add_right (volume : Measure (ℝ × (Fin d → ℝ))) w) he Ω
  rw [← hp.map_eq, he.eLpNorm_map_measure]
  rfl

/-- **Translation in `W^{1,2}_p`**: `u(· + w) ∈ W^{1,2}_p(Ω − w)` with the translated Sobolev
derivatives. -/
theorem IsW12pSobolev.comp_add {p : ℝ≥0∞} {Ω : Set (ℝ × (Fin d → ℝ))}
    {u ut : ℝ × (Fin d → ℝ) → ℂ} {ux : Fin d → ℝ × (Fin d → ℝ) → ℂ}
    {uxx : Fin d → Fin d → ℝ × (Fin d → ℝ) → ℂ} (hu : IsW12pSobolev p Ω u ut ux uxx)
    (w : ℝ × (Fin d → ℝ)) :
    IsW12pSobolev p ((· + w) ⁻¹' Ω) (fun z => u (z + w)) (fun z => ut (z + w))
      (fun i z => ux i (z + w)) (fun i j z => uxx i j (z + w)) := by
  obtain ⟨hu1, hu2, hu3, hu4, v, vt, vx, vxx, hv, hvL, hc1, hc2, hc3, hc4⟩ := hu
  have hm : ∀ g : ℝ × (Fin d → ℝ) → ℂ, MemLp g p (volume.restrict Ω) →
      MemLp (fun z => g (z + w)) p (volume.restrict ((· + w) ⁻¹' Ω)) := fun g hg => by
    rw [MemLp, eLpNorm_comp_add]
    exact hg
  have ht : ∀ (g : ℕ → ℝ × (Fin d → ℝ) → ℂ) (G : ℝ × (Fin d → ℝ) → ℂ),
      Tendsto (fun n => eLpNorm (g n - G) p (volume.restrict Ω)) atTop (𝓝 0) →
      Tendsto (fun n => eLpNorm ((fun z => g n (z + w)) - fun z => G (z + w)) p
        (volume.restrict ((· + w) ⁻¹' Ω))) atTop (𝓝 0) := fun g G h => by
    refine h.congr fun n => ?_
    exact (eLpNorm_comp_add Ω (g n - G) w p).symm
  exact ⟨hm _ hu1, hm _ hu2, fun i => hm _ (hu3 i), fun i j => hm _ (hu4 i j),
    fun n z => v n (z + w), fun n z => vt n (z + w), fun n i z => vx n i (z + w),
    fun n i j z => vxx n i j (z + w), fun n => (hv n).comp_add w,
    fun n => ⟨hm _ (hvL n).1, hm _ (hvL n).2.1, fun i => hm _ ((hvL n).2.2.1 i),
      fun i j => hm _ ((hvL n).2.2.2 i j)⟩, ht _ _ hc1, ht _ _ hc2,
    fun i => ht _ _ (hc3 i), fun i j => ht _ _ (hc4 i j)⟩

/-- `ℝ^{d+1}_T − (s, 0) = ℝ^{d+1}_{T − s}`. -/
theorem preimage_halfSpace (T : WithBot ℝ) (s : ℝ) :
    (· + ((s, 0) : ℝ × (Fin d → ℝ))) ⁻¹' halfSpace d T = halfSpace d (T.map (· - s)) := by
  ext z
  induction T with
  | bot => simp [halfSpace]
  | coe T0 =>
    simp only [mem_preimage, halfSpace, Set.mem_ofPred_eq, Prod.fst_add, WithBot.map_coe,
      WithBot.coe_lt_coe]
    constructor <;> intro h <;> linarith

end ReactionDiffusionLib.Krylov

end
