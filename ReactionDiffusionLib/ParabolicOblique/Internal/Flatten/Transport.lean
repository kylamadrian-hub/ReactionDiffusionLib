/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.ParabolicOblique.Internal.Flatten.Partials
public import ReactionDiffusionLib.ParabolicOblique.Internal.Flatten.C11Density

/-!
# First-order transport of witnesses through a flattening chart

Flattening layer of the bounded-domain assembly. Setting:
- `Q ⊆ ℝ × ℝ^d` open (the curved cylinder);
- `Ψ : ℝ^d → ℝ^d` differentiable everywhere (a globalised chart inverse);
- on the ball `B = B_r(y₀)` the chart flattens `Q`: `(t, Ψ y) ∈ Q ↔ y_k > 0` for `y ∈ B`
  (`hflat`).

For a function `g` on `Q` with continuous partial derivatives `D_l g`, continuous extensions
`G`, `GX l` to `Q̄`, and vanishing on the image of the annulus `ρ ≤ |y − y₀| < r`, the
transported function `cut k y₀ r (G ∘ Ψ)` (`G ∘ Ψ` on `ℝ × B`, `0` elsewhere) is continuous on
the closed half-space `{y_k ≥ 0}` (`continuousOn_cut_comp`), and in the open half-space its
coordinate partial derivatives are `cut k y₀ r (Σ_l (D_l g ∘ Ψ) D_iΨ^l)`
(`hasDerivAt_cut_comp`), by the Fréchet differentiability of `g` (`hasFDerivAt_of_partials`).
Its time derivative is `cut k y₀ r (∂_t g ∘ Ψ)` (`hasDerivAt_cut_comp_time`).

## References

- D. Gilbarg, N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*,
  Springer, 2001, Section 6.2 (flattening of the boundary) and Lemma 7.5 (chain rule).
-/

@[expose] public section

namespace ReactionDiffusionLib.ParabolicOblique.Flatten

open MeasureTheory Filter Topology Set Function Metric ReactionDiffusionLib.Krylov
  ReactionDiffusionLib.ParabolicOblique.BoundaryStraightening
  ReactionDiffusionLib.ParabolicOblique.ChangeOfVariables
open scoped ENNReal NNReal

variable {d : ℕ}

/-- `F` on `ℝ × B_r(y₀)`, `0` elsewhere. -/
noncomputable def cut (k : Fin d) (y₀ : Fin d → ℝ) (r : ℝ) (F : ℝ × (Fin d → ℝ) → ℂ) :
    ℝ × (Fin d → ℝ) → ℂ :=
  {z : ℝ × (Fin d → ℝ) | z.2 ∈ ball y₀ r ∧ 0 ≤ z.2 k}.indicator F

theorem isOpen_ballCyl (y₀ : Fin d → ℝ) (r : ℝ) :
    IsOpen {z : ℝ × (Fin d → ℝ) | z.2 ∈ ball y₀ r} :=
  isOpen_ball.preimage continuous_snd

theorem cut_of_mem {k : Fin d} {y₀ : Fin d → ℝ} {r : ℝ} {F : ℝ × (Fin d → ℝ) → ℂ}
    {z : ℝ × (Fin d → ℝ)} (hz : z.2 ∈ ball y₀ r) (hk : 0 ≤ z.2 k) : cut k y₀ r F z = F z :=
  indicator_of_mem (s := {z : ℝ × (Fin d → ℝ) | z.2 ∈ ball y₀ r ∧ 0 ≤ z.2 k}) ⟨hz, hk⟩ F

theorem cut_of_not_mem {k : Fin d} {y₀ : Fin d → ℝ} {r : ℝ} {F : ℝ × (Fin d → ℝ) → ℂ}
    {z : ℝ × (Fin d → ℝ)} (hz : z.2 ∉ ball y₀ r) : cut k y₀ r F z = 0 :=
  indicator_of_notMem (s := {z : ℝ × (Fin d → ℝ) | z.2 ∈ ball y₀ r ∧ 0 ≤ z.2 k})
    (fun h => hz h.1) F

theorem cut_of_neg {k : Fin d} {y₀ : Fin d → ℝ} {r : ℝ} {F : ℝ × (Fin d → ℝ) → ℂ}
    {z : ℝ × (Fin d → ℝ)} (hk : z.2 k < 0) : cut k y₀ r F z = 0 :=
  indicator_of_notMem (s := {z : ℝ × (Fin d → ℝ) | z.2 ∈ ball y₀ r ∧ 0 ≤ z.2 k})
    (fun h => (not_le.2 hk) h.2) F

theorem measurableSet_cutSet (k : Fin d) (y₀ : Fin d → ℝ) (r : ℝ) :
    MeasurableSet {z : ℝ × (Fin d → ℝ) | z.2 ∈ ball y₀ r ∧ 0 ≤ z.2 k} :=
  (isOpen_ballCyl y₀ r).measurableSet.inter
    (measurableSet_le measurable_const ((measurable_pi_apply k).comp measurable_snd))

theorem closure_halfCyl_eq (k : Fin d) :
    closure (halfCyl k) = {z : ℝ × (Fin d → ℝ) | 0 ≤ z.2 k} := by
  refine Subset.antisymm (closure_lt_subset_le continuous_const
    ((continuous_apply k).comp continuous_snd)) fun z hz => mem_closure_halfCyl hz

section Flat

variable {k : Fin d} {Q : Set (ℝ × (Fin d → ℝ))} {Ψ : (Fin d → ℝ) → Fin d → ℝ}
  {y₀ : Fin d → ℝ} {r ρ : ℝ}

/-- Points of the closed flat half-ball are mapped into `Q̄`. -/
theorem spaceMap_mem_closure (hΨc : Continuous Ψ)
    (hflat : ∀ t, ∀ y ∈ ball y₀ r, (t, Ψ y) ∈ Q ↔ 0 < y k) {z : ℝ × (Fin d → ℝ)}
    (hzB : z.2 ∈ ball y₀ r) (hzk : 0 ≤ z.2 k) : spaceMap Ψ z ∈ closure Q := by
  have hsm : Continuous (spaceMap Ψ) := continuous_fst.prodMk (hΨc.comp continuous_snd)
  have hc : Continuous fun s : ℝ => spaceMap Ψ (z + s • dirX k) :=
    hsm.comp (continuous_const.add (continuous_id.smul continuous_const))
  have h0 : spaceMap Ψ (z + (0 : ℝ) • dirX k) = spaceMap Ψ z := by simp
  have hB : ∀ᶠ s in 𝓝[>] (0 : ℝ), (z + s • dirX k).2 ∈ ball y₀ r := by
    have hc2 : Continuous fun s : ℝ => (z + s • dirX k).2 := by fun_prop
    refine nhdsWithin_le_nhds ((hc2.tendsto 0).eventually (isOpen_ball.mem_nhds ?_))
    simpa using hzB
  have hmem : ∀ᶠ s in 𝓝[>] (0 : ℝ), spaceMap Ψ (z + s • dirX k) ∈ Q := by
    filter_upwards [hB, self_mem_nhdsWithin] with s hs hs0
    have h := (hflat (z + s • dirX k).1 _ hs).2 (by
      rw [add_smul_dirX_snd]; simp only [ite_true]; exact add_pos_of_nonneg_of_pos hzk hs0)
    simpa [spaceMap] using h
  have ht : Tendsto (fun s : ℝ => spaceMap Ψ (z + s • dirX k)) (𝓝[>] 0) (𝓝 (spaceMap Ψ z)) := by
    rw [← h0]; exact (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  exact mem_closure_of_tendsto ht hmem

/-- Continuity of the transported function on the closed half-space. -/
theorem continuousOn_cut_comp (hΨc : Continuous Ψ) (hρ : ρ < r)
    (hflat : ∀ t, ∀ y ∈ ball y₀ r, (t, Ψ y) ∈ Q ↔ 0 < y k)
    {G : ℝ × (Fin d → ℝ) → ℂ} (hG : ContinuousOn G (closure Q))
    (hG0 : ∀ t, ∀ y ∈ ball y₀ r, ρ ≤ dist y y₀ → 0 ≤ y k → G (t, Ψ y) = 0) :
    ContinuousOn (cut k y₀ r fun z => G (spaceMap Ψ z)) (closure (halfCyl k)) := by
  rw [closure_halfCyl_eq]
  intro z hz
  by_cases hzB : z.2 ∈ ball y₀ r
  · -- inside the ball: the composition
    have hcomp : ContinuousWithinAt (fun z => G (spaceMap Ψ z))
        ({z : ℝ × (Fin d → ℝ) | 0 ≤ z.2 k} ∩ {z | z.2 ∈ ball y₀ r}) z := by
      refine ContinuousWithinAt.comp (t := closure Q) (hG _ (spaceMap_mem_closure hΨc hflat
        hzB hz)) ?_ fun w hw => spaceMap_mem_closure hΨc hflat hw.2 hw.1
      exact (continuous_fst.prodMk (hΨc.comp continuous_snd)).continuousWithinAt
    have h1 : ContinuousWithinAt (cut k y₀ r fun z => G (spaceMap Ψ z))
        ({z : ℝ × (Fin d → ℝ) | 0 ≤ z.2 k} ∩ {z | z.2 ∈ ball y₀ r}) z :=
      hcomp.congr_of_eventuallyEq
        (eventually_nhdsWithin_of_forall fun w (hw : w ∈ {z : ℝ × (Fin d → ℝ) | 0 ≤ z.2 k} ∩
          {z | z.2 ∈ ball y₀ r}) => cut_of_mem hw.2 hw.1) (cut_of_mem hzB hz)
    exact (h1.mono_of_mem_nhdsWithin (inter_mem_nhdsWithin _
      ((isOpen_ballCyl y₀ r).mem_nhds hzB)))
  · -- outside: eventually zero
    have hfar : ρ < dist z.2 y₀ := by
      rw [mem_ball, not_lt] at hzB; linarith
    have hev : ∀ᶠ w in 𝓝[{z : ℝ × (Fin d → ℝ) | 0 ≤ z.2 k}] z,
        (cut k y₀ r fun z => G (spaceMap Ψ z)) w = 0 := by
      have ho : IsOpen {w : ℝ × (Fin d → ℝ) | ρ < dist w.2 y₀} :=
        isOpen_lt continuous_const (continuous_snd.dist continuous_const)
      filter_upwards [nhdsWithin_le_nhds (ho.mem_nhds hfar), self_mem_nhdsWithin] with w hw hwk
      by_cases hwB : w.2 ∈ ball y₀ r
      · rw [cut_of_mem hwB hwk]; exact hG0 w.1 w.2 hwB hw.le hwk
      · exact cut_of_not_mem hwB
    have hz0 : (cut k y₀ r fun z => G (spaceMap Ψ z)) z = 0 := cut_of_not_mem hzB
    rw [ContinuousWithinAt, hz0]
    exact tendsto_const_nhds.congr' (hev.mono fun w hw => hw.symm)

/-- **Coordinate partial derivatives of the transported function** in the open half-space. -/
theorem hasDerivAt_cut_comp (hQ : IsOpen Q) {DΨ : (Fin d → ℝ) → (Fin d → ℝ) →L[ℝ] (Fin d → ℝ)}
    (hΨ : ∀ y, HasFDerivAt Ψ (DΨ y) y) (hρ : ρ < r)
    (hflat : ∀ t, ∀ y ∈ ball y₀ r, (t, Ψ y) ∈ Q ↔ 0 < y k)
    {g : ℝ × (Fin d → ℝ) → ℂ} {gx : Fin d → ℝ × (Fin d → ℝ) → ℂ}
    (hg : ∀ i, ∀ z ∈ Q,
      HasDerivAt (fun s : ℝ => g (z.1, Function.update z.2 i s)) (gx i z) (z.2 i))
    (hgc : ∀ i, ContinuousOn (gx i) Q)
    {G : ℝ × (Fin d → ℝ) → ℂ} {GX : Fin d → ℝ × (Fin d → ℝ) → ℂ} (hGg : EqOn G g Q)
    (hGX : ∀ i, EqOn (GX i) (gx i) Q)
    (hg0 : ∀ t, ∀ y ∈ ball y₀ r, ρ ≤ dist y y₀ → 0 < y k → g (t, Ψ y) = 0)
    {z : ℝ × (Fin d → ℝ)} (hz : z ∈ halfCyl k) (i : Fin d) :
    HasDerivAt (fun s : ℝ => cut k y₀ r (fun z => G (spaceMap Ψ z)) (z.1, Function.update z.2 i s))
      (cut k y₀ r (chainDX GX Ψ DΨ i) z) (z.2 i) := by
  have hzk : 0 < z.2 k := hz
  have hup : Continuous fun s : ℝ => Function.update z.2 i s := continuous_const.update i
    continuous_id
  by_cases hzB : z.2 ∈ ball y₀ r
  · have hzQ : spaceMap Ψ z ∈ Q := (hflat z.1 z.2 hzB).2 hzk
    have hF := hasFDerivAt_of_partials hQ hg hgc hzQ
    have hc := (hΨ (Function.update z.2 i (z.2 i))).comp_hasDerivAt (z.2 i)
      (hasDerivAt_update z.2 i (z.2 i))
    rw [Function.update_eq_self] at hc
    have e' : (Ψ ∘ Function.update z.2 i) (z.2 i) = (spaceMap Ψ z).2 := by
      simp [spaceMap]
    have hd := HasFDerivAt.comp_hasDerivAt (l := fun x => g ((spaceMap Ψ z).1, x)) (z.2 i)
      (by rw [e']; exact hF) hc
    -- eventually the cut function is `g ∘ Ψ`
    have hev : (fun s : ℝ => cut k y₀ r (fun z => G (spaceMap Ψ z)) (z.1, Function.update z.2 i s))
        =ᶠ[𝓝 (z.2 i)] fun s => g ((spaceMap Ψ z).1, Ψ (Function.update z.2 i s)) := by
      have h1 : ∀ᶠ s in 𝓝 (z.2 i), Function.update z.2 i s ∈ ball y₀ r :=
        (hup.tendsto (z.2 i)).eventually (isOpen_ball.mem_nhds (by simpa using hzB))
      have h2 : ∀ᶠ s in 𝓝 (z.2 i), 0 < Function.update z.2 i s k := by
        have hc2 : Continuous fun s : ℝ => Function.update z.2 i s k :=
          (continuous_apply k).comp hup
        exact (hc2.tendsto (z.2 i)).eventually (isOpen_lt continuous_const continuous_id
          |>.mem_nhds (by simpa using hzk))
      filter_upwards [h1, h2] with s hs1 hs2
      rw [cut_of_mem hs1 hs2.le]
      exact hGg ((hflat z.1 _ hs1).2 hs2)
    refine (hd.congr_of_eventuallyEq hev).congr_deriv ?_
    rw [cut_of_mem hzB hzk.le]
    simp only [FunLike.coe_sum, Finset.sum_apply,
      ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.proj_apply, chainDX, dPhi]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [hGX l hzQ, Complex.real_smul, mul_comm]
  · have hfar : ρ < dist z.2 y₀ := by
      rw [mem_ball, not_lt] at hzB; linarith
    have hev : (fun s : ℝ => cut k y₀ r (fun z => G (spaceMap Ψ z)) (z.1, Function.update z.2 i s))
        =ᶠ[𝓝 (z.2 i)] fun _ => 0 := by
      have h1 : ∀ᶠ s in 𝓝 (z.2 i), ρ < dist (Function.update z.2 i s) y₀ :=
        ((hup.dist continuous_const).tendsto (z.2 i)).eventually
          (isOpen_lt continuous_const continuous_id |>.mem_nhds (by simpa using hfar))
      have h2 : ∀ᶠ s in 𝓝 (z.2 i), 0 < Function.update z.2 i s k := by
        have hc2 : Continuous fun s : ℝ => Function.update z.2 i s k :=
          (continuous_apply k).comp hup
        exact (hc2.tendsto (z.2 i)).eventually (isOpen_lt continuous_const continuous_id
          |>.mem_nhds (by simpa using hzk))
      filter_upwards [h1, h2] with s hs1 hs2
      by_cases hsB : Function.update z.2 i s ∈ ball y₀ r
      · rw [cut_of_mem hsB hs2.le]
        have hQ' := (hflat z.1 _ hsB).2 hs2
        simp only [spaceMap]
        rw [hGg hQ']
        exact hg0 z.1 _ hsB hs1.le hs2
      · exact cut_of_not_mem hsB
    rw [cut_of_not_mem hzB]
    exact (hasDerivAt_const (z.2 i) (0 : ℂ)).congr_of_eventuallyEq hev

/-- **Time derivative of the transported function** in the open half-space, for a cylinder `Q`
(invariant under time translations). -/
theorem hasDerivAt_cut_comp_time
    (hflat : ∀ t, ∀ y ∈ ball y₀ r, (t, Ψ y) ∈ Q ↔ 0 < y k)
    {g gt : ℝ × (Fin d → ℝ) → ℂ}
    (hg : ∀ z ∈ Q, HasDerivAt (fun s : ℝ => g (s, z.2)) (gt z) z.1)
    {G : ℝ × (Fin d → ℝ) → ℂ} (hGg : EqOn G g Q)
    {z : ℝ × (Fin d → ℝ)} (hz : z ∈ halfCyl k) :
    HasDerivAt (fun h : ℝ => cut k y₀ r (fun z => G (spaceMap Ψ z)) (z + h • dirT))
      (cut k y₀ r (chainDT gt Ψ) z) 0 := by
  have hzk : 0 < z.2 k := hz
  have hT : ∀ h : ℝ, z + h • dirT = (z.1 + h, z.2) := fun h => by
    simp [dirT, Prod.ext_iff]
  by_cases hzB : z.2 ∈ ball y₀ r
  · have hzQ : ∀ s, ((s, Ψ z.2) : ℝ × (Fin d → ℝ)) ∈ Q := fun s => (hflat s z.2 hzB).2 hzk
    have e : (fun h : ℝ => cut k y₀ r (fun z => G (spaceMap Ψ z)) (z + h • dirT)) =
        fun h => g (z.1 + h, Ψ z.2) := by
      funext h
      rw [hT, cut_of_mem (z := (z.1 + h, z.2)) hzB hzk.le]
      exact hGg (hzQ _)
    rw [e, cut_of_mem hzB hzk.le]
    have h1 : HasDerivAt (fun s : ℝ => g (s, Ψ z.2)) (gt (z.1, Ψ z.2)) (z.1 + 0) := by
      simpa using hg _ (hzQ z.1)
    have h2 : HasDerivAt (fun h : ℝ => z.1 + h) 1 0 := (hasDerivAt_id 0).const_add z.1
    have h3 := h1.scomp 0 h2
    simpa [chainDT, spaceMap, Function.comp_def] using h3
  · have e : (fun h : ℝ => cut k y₀ r (fun z => G (spaceMap Ψ z)) (z + h • dirT)) =
        fun _ => 0 := by
      funext h
      rw [hT]
      exact cut_of_not_mem (z := (z.1 + h, z.2)) hzB
    rw [e, cut_of_not_mem hzB]
    exact hasDerivAt_const 0 0

end Flat

end ReactionDiffusionLib.ParabolicOblique.Flatten

end
