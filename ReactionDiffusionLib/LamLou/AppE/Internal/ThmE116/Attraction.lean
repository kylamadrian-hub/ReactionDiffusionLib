/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.LamLou.AppE.IsCompetitionSystem
public import ReactionDiffusionLib.LamLou.AppE.IsLocallyAsymptoticallyStableRelativeTo
public import ReactionDiffusionLib.LamLou.Internal.DancerHess.MonotoneIteration
import ReactionDiffusionLib.LamLou.AppE.Internal.ThmE17.Convergence
import ReactionDiffusionLib.LamLou.AppE.Internal.ThmE115.SwapH5
import ReactionDiffusionLib.LamLou.Internal.DancerHess.ConnectingOrbit
import ReactionDiffusionLib.LamLou.Internal.DancerHess.MaximalElement

/-!
# Connecting orbits to a stable positive fixed point (Lam–Lou, proof of Theorem E.1.16)

K.-Y. Lam and Y. Lou, *Introduction to Reaction-Diffusion Equations*, Springer 2022,
proof of Theorem E.1.16 (p. 302), first part, in outline. Let `E* = (u*, v*)` be a positive
fixed point; by (H3), `E₂ ≪_K E* ≪_K E₁`. Since `E*` is isolated, the fixed points in
`[E₂, E*] \ {E*}` form a compact set, which by Lemma D.1.7 has a maximal element `E′`; then
`E′ <_K E*` and there is no fixed point in `[E′, E*] \ {E′, E*}`. The local asymptotic
stability of `E*` and Lemma D.1.3 give a strictly increasing sequence `{xₙ}_{n=−∞}^{∞}` [...]
with `S(xₙ) = xₙ₊₁`, `xₙ → E′` as `n → −∞` and `xₙ → E*` as `n → ∞`. So `E′` is a fixed point
in `[E₂, E*]` that is not locally asymptotically stable; since every positive fixed point is,
`E′ = E₂`. This gives an orbit connecting `E₂` to `E*`, and in the same way one connecting `E₁`
to `E*`. Comparison then yields `Sⁿ(x₁, x₂) → E*` for all `(x₁, x₂) ∈ I` with `x_i ≠ 0`,
`i = 1, 2`.

## Results

* `fixed_sub_E₂_mem_interior`, `E₁_sub_fixed_mem_interior`: `E₂ ≪_K E* ≪_K E₁` for a positive
  fixed point `E*` ((H4) and `E* ∈ I`).
* `tendsto_of_mem_lower`: if every positive fixed point is locally asymptotically stable
  relative to `C`, a positive fixed point `E*` attracts every `x ∈ [E₂, E*]_K` with `x₁ ≠ 0`
  (the connecting orbit from `E₂` to `E*` and comparison).
* `tendsto_of_mem_upper`: symmetrically, `E*` attracts every `x ∈ [E*, E₁]_K` with `x₂ ≠ 0`
  (by exchanging the species).

These are the attraction hypotheses of Lemma E.1.14 at `E₂` and at `E₁`.

## Route notes

* Only the attraction half of local asymptotic stability is used.
* The comparison step uses the connecting orbit from `E₂` to `E*` for the points of
  `[E₂, E*]_K` with `x₁ ≠ 0` (these have `x₂ ≠ 0` too, since `v* ≠ 0`); `S²(x) ≫_K E₂` by (H4).
* "Similarly" (the orbit from `E₁` to `E*`) is made explicit by exchanging the species.

## References

* K.-Y. Lam and Y. Lou, *Introduction to Reaction-Diffusion Equations*, Springer 2022,
  Theorem E.1.16 and its proof, Lemmas D.1.3 and D.1.7.
-/

public section

namespace ReactionDiffusionLib.LamLou.AppE.ThmE116

open Set Filter Topology
open scoped Pointwise

variable {X₁ X₂ : Type*} [NormedAddCommGroup X₁] [NormedSpace ℝ X₁]
  [NormedAddCommGroup X₂] [NormedSpace ℝ X₂]
  {P₁ C₁ : Set X₁} {P₂ C₂ : Set X₂} {S : X₁ × X₂ → X₁ × X₂} {xhat₁ : X₁} {xhat₂ : X₂}

/-- A positive fixed point `E*` satisfies `E₂ ≪_K E*`. -/
theorem fixed_sub_E₂_mem_interior (hS : IsCompetitionSystem P₁ P₂ C₁ C₂ S xhat₁ xhat₂)
    {Es : X₁ × X₂} (hEs : Es ∈ interior (C₁ ×ˢ C₂)) (hfix : S Es = Es) :
    Es - ((0 : X₁), xhat₂) ∈ interior (P₁ ×ˢ (-P₂)) := by
  have hEsC : Es ∈ C₁ ×ˢ C₂ := interior_subset hEs
  have hI := mem_orderIntervalK_of_fixed hS hEsC hfix
  have hne : Es - ((0 : X₁), xhat₂) ≠ 0 := fun h => ThmE17.E₂_notMem_interior hS
    (sub_eq_zero.1 h ▸ hEs)
  have := hS.h4_strong _ (ThmE17.E₂_mem hS) Es hEsC ⟨hI.2.1, hne⟩ (Or.inr hEs)
  rwa [hS.h3_fixed₂, hfix] at this

/-- A positive fixed point `E*` satisfies `E* ≪_K E₁`. -/
theorem E₁_sub_fixed_mem_interior (hS : IsCompetitionSystem P₁ P₂ C₁ C₂ S xhat₁ xhat₂)
    {Es : X₁ × X₂} (hEs : Es ∈ interior (C₁ ×ˢ C₂)) (hfix : S Es = Es) :
    (xhat₁, (0 : X₂)) - Es ∈ interior (P₁ ×ˢ (-P₂)) := by
  have hEsC : Es ∈ C₁ ×ˢ C₂ := interior_subset hEs
  have hI := mem_orderIntervalK_of_fixed hS hEsC hfix
  have hne : (xhat₁, (0 : X₂)) - Es ≠ 0 := fun h => ThmE17.E₁_notMem_interior hS
    ((sub_eq_zero.1 h).symm ▸ hEs)
  have := hS.h4_strong Es hEsC _ (ThmE17.E₁_mem hS) ⟨hI.2.2, hne⟩ (Or.inl hEs)
  rwa [hS.h3_fixed₁, hfix] at this

/-- A locally asymptotically stable fixed point is isolated among the fixed points in `D`. -/
theorem exists_isolating_of_las {E : Type*} [NormedAddCommGroup E] {T : E → E} {D : Set E}
    {p : E} (h : IsLocallyAsymptoticallyStableRelativeTo T D p) :
    ∃ δ > 0, ∀ F ∈ D, T F = F → ‖F - p‖ < δ → F = p := by
  obtain ⟨-, δ, hδ, hatt⟩ := h
  refine ⟨δ, hδ, fun F hF hTF hFd => ?_⟩
  have hlim := hatt F hF hFd
  simp only [Function.iterate_fixed hTF] at hlim
  exact tendsto_nhds_unique tendsto_const_nhds hlim

omit [NormedSpace ℝ X₁] [NormedSpace ℝ X₂] in
/-- An entire orbit in `C` emanating from a locally asymptotically stable point `p` (relative
to `C`) stays at `p`: its forward limit is `p`. -/
theorem eq_of_las_of_orbit {p : X₁ × X₂}
    (hlas : IsLocallyAsymptoticallyStableRelativeTo S (C₁ ×ˢ C₂) p)
    {z : ℤ → X₁ × X₂} (hzC : ∀ n, z n ∈ C₁ ×ˢ C₂) (hz : ∀ n, S (z n) = z (n + 1)) {q : X₁ × X₂}
    (hbot : Tendsto z atBot (𝓝 p)) (htop : Tendsto z atTop (𝓝 q)) : q = p := by
  obtain ⟨-, δ, hδ, hatt⟩ := hlas
  have hev : ∀ᶠ n in atBot, ‖z n - p‖ < δ :=
    (hbot.sub_const p).norm.eventually (gt_mem_nhds (by simpa using hδ))
  obtain ⟨n₀, hn₀⟩ := hev.exists
  have h1 := hatt _ (hzC n₀) hn₀
  have h2 : Tendsto (fun k : ℕ => S^[k] (z n₀)) atTop (𝓝 q) :=
    (htop.comp (ThmE17.tendsto_add_natCast n₀)).congr fun k =>
      (ThmE17.iterate_orbit hz n₀ k).symm
  exact tendsto_nhds_unique h2 h1

/-- Order intervals of the competitive order are closed. -/
theorem isClosed_orderInterval (hS : IsCompetitionSystem P₁ P₂ C₁ C₂ S xhat₁ xhat₂)
    (a b : X₁ × X₂) :
    IsClosed (DancerHess.orderInterval (P₁ ×ˢ (-P₂)) (C₁ ×ˢ C₂) a b) := by
  have hK := AppC.isClosed (isCone_K hS)
  have h : DancerHess.orderInterval (P₁ ×ˢ (-P₂)) (C₁ ×ˢ C₂) a b =
      C₁ ×ˢ C₂ ∩ (fun z => z - a) ⁻¹' (P₁ ×ˢ (-P₂)) ∩ (fun z => b - z) ⁻¹' (P₁ ×ˢ (-P₂)) := by
    ext z
    exact and_assoc.symm
  rw [h]
  exact ((isClosed_prod_of_isCompetitionSystem hS).inter
    (hK.preimage (continuous_id.sub continuous_const))).inter
    (hK.preimage (continuous_const.sub continuous_id))

/-- If `w ≤_K E*` for a positive point `E*`, then `w₂ ≠ 0`: the second component of `E* − w`
lies in `−X₂⁺`, and `v* ≠ 0`. -/
theorem snd_ne_zero_of_sub_mem (hS : IsCompetitionSystem P₁ P₂ C₁ C₂ S xhat₁ xhat₂)
    {Es w : X₁ × X₂} (hEs : Es ∈ interior (C₁ ×ˢ C₂)) (hw : Es - w ∈ P₁ ×ˢ (-P₂)) :
    w.2 ≠ 0 := by
  intro h
  have h1 : -Es.2 ∈ P₂ := by simpa [h] using hw.2
  have h2 : Es.2 ∈ P₂ := hS.C₂_subset (interior_subset hEs).2
  exact (ThmE17.ne_zero_of_mem_interior hS hEs).2 (AppC.eq_zero_of_neg_mem hS.solid_P₂.1 h2 h1)

/-- A fixed point in `C` below a positive point `E*` that is not positive is `E₂`. -/
theorem eq_E₂_of_fixed (hS : IsCompetitionSystem P₁ P₂ C₁ C₂ S xhat₁ xhat₂)
    {Es F : X₁ × X₂} (hEs : Es ∈ interior (C₁ ×ˢ C₂)) (hF : F ∈ C₁ ×ˢ C₂) (hfix : S F = F)
    (hFEs : Es - F ∈ P₁ ×ˢ (-P₂)) (hFint : F ∉ interior (C₁ ×ˢ C₂)) :
    F = ((0 : X₁), xhat₂) := by
  have h2 := snd_ne_zero_of_sub_mem hS hEs hFEs
  rcases fixed_mem_orderIntervalK_cases hS hF hfix with h | h | h | h
  · exact absurd (by rw [h]; rfl) h2
  · exact absurd (by rw [h]) h2
  · exact h
  · exact absurd h hFint

/-- **Proof of Theorem E.1.16, the connecting orbit from `E₂` to `E*` and comparison.** If
every positive fixed point is locally asymptotically stable relative to `C`, a positive fixed
point `E*` attracts every `x ∈ [E₂, E*]_K` with `x₁ ≠ 0`. -/
theorem tendsto_of_mem_lower (hS : IsCompetitionSystem P₁ P₂ C₁ C₂ S xhat₁ xhat₂)
    {Es : X₁ × X₂} (hEs : Es ∈ interior (C₁ ×ˢ C₂)) (hfix : S Es = Es)
    (hlas : ∀ E ∈ interior (C₁ ×ˢ C₂), S E = E →
      IsLocallyAsymptoticallyStableRelativeTo S (C₁ ×ˢ C₂) E) :
    ∀ x ∈ C₁ ×ˢ C₂, x - ((0 : X₁), xhat₂) ∈ P₁ ×ˢ (-P₂) → Es - x ∈ P₁ ×ˢ (-P₂) →
      x.1 ≠ 0 → Tendsto (fun n : ℕ => S^[n] x) atTop (𝓝 Es) := by
  set K : Set (X₁ × X₂) := P₁ ×ˢ (-P₂) with hKdef
  set C : Set (X₁ × X₂) := C₁ ×ˢ C₂ with hCdef
  set E₂ : X₁ × X₂ := ((0 : X₁), xhat₂) with hE₂
  have hK : IsCone K := isCone_K hS
  have hEsC : Es ∈ C := interior_subset hEs
  have hEsI := mem_orderIntervalK_of_fixed hS hEsC hfix
  have hE₂C : E₂ ∈ C := ThmE17.E₂_mem hS
  obtain ⟨δ, hδ, hiso⟩ := exists_isolating_of_las (hlas Es hEs hfix)
  set I₀ := DancerHess.orderInterval K C E₂ Es with hI₀
  -- compactness: `S(I)` has compact closure
  have hcI : IsCompact (closure (S '' orderIntervalK P₁ P₂ C₁ C₂ (0, xhat₂) (xhat₁, 0))) :=
    hS.h1_orderCompact (xhat₁, xhat₂) ⟨interior_subset hS.h3_mem₁, interior_subset hS.h3_mem₂⟩
  have hsubI : ∀ a, a - E₂ ∈ K → ∀ z ∈ DancerHess.orderInterval K C a Es,
      z ∈ orderIntervalK P₁ P₂ C₁ C₂ (0, xhat₂) (xhat₁, 0) := fun a ha z hz =>
    ⟨hz.1, AppC.sub_mem_trans hK ha hz.2.1, AppC.sub_mem_trans hK hz.2.2 hEsI.2.2⟩
  -- the compact set of fixed points of `[E₂, E*]` away from `E*`
  set Pset : Set (X₁ × X₂) :=
    I₀ ∩ (fun F => S F - F) ⁻¹' {0} ∩ {F | δ ≤ ‖F - Es‖} with hPset
  have hI₀cl : IsClosed I₀ := isClosed_orderInterval hS E₂ Es
  have hPcl : IsClosed Pset := by
    refine ContinuousOn.preimage_isClosed_of_isClosed ?_ hI₀cl isClosed_singleton |>.inter
      (isClosed_le continuous_const (continuous_id.sub continuous_const).norm)
    exact (hS.continuousOn.mono (DancerHess.orderInterval_subset _ _)).sub continuousOn_id
  have hE₂sub : E₂ - E₂ ∈ K := by rw [sub_self]; exact AppC.zero_mem hK
  have hPsub : Pset ⊆ closure (S '' orderIntervalK P₁ P₂ C₁ C₂ (0, xhat₂) (xhat₁, 0)) := by
    rintro F ⟨⟨hFI, hFfix⟩, -⟩
    have hSF : S F = F := sub_eq_zero.1 hFfix
    exact subset_closure ⟨F, hsubI E₂ hE₂sub F hFI, hSF⟩
  have hPc : IsCompact Pset := hcI.of_isClosed_subset hPcl hPsub
  have hE₂P : E₂ ∈ Pset := by
    refine ⟨⟨⟨hE₂C, hE₂sub, hEsI.2.1⟩, by simp [hE₂, hS.h3_fixed₂]⟩, ?_⟩
    by_contra hlt
    have := hiso E₂ hE₂C hS.h3_fixed₂ (not_le.1 hlt)
    have h' : E₂ ∈ interior C := this ▸ hEs
    exact ThmE17.E₂_notMem_interior hS h'
  -- Lemma D.1.7: a maximal fixed point `E′`
  obtain ⟨E', ⟨⟨hE'I₀, hE'fix'⟩, hE'δ⟩, hE'max⟩ := DancerHess.lem_D_1_7_max hK hPc ⟨E₂, hE₂P⟩
  have hE'fix : S E' = E' := sub_eq_zero.1 hE'fix'
  have hE'C : E' ∈ C := hE'I₀.1
  have hE'δ' : δ ≤ ‖E' - Es‖ := hE'δ
  have hE'ne : E' ≠ Es := fun h => by
    rw [h, sub_self, norm_zero] at hE'δ'
    exact absurd hE'δ' (not_le.2 hδ)
  set J := DancerHess.orderInterval K C E' Es with hJ
  have hJI₀ : ∀ F ∈ J, F ∈ I₀ := fun F hF =>
    ⟨hF.1, AppC.sub_mem_trans hK hE'I₀.2.1 hF.2.1, hF.2.2⟩
  have hfixes : ∀ F ∈ J, S F = F → F = E' ∨ F = Es := by
    intro F hF hSF
    by_cases hd : ‖F - Es‖ < δ
    · exact Or.inr (hiso F hF.1 hSF hd)
    · exact Or.inl (hE'max F ⟨⟨hJI₀ F hF, by simp [hSF]⟩, not_lt.1 hd⟩ hF.2.1)
  have hdpos : 0 < ‖E' - Es‖ := norm_pos_iff.2 (sub_ne_zero.2 hE'ne)
  have hiso₁ : DancerHess.IsIsolatedFixedPointIn S J E' := by
    refine ⟨hE'fix, ‖E' - Es‖, hdpos, fun F hF hSF hFd => ?_⟩
    rcases hfixes F hF hSF with h | h
    · exact h
    · rw [h, norm_sub_rev] at hFd
      exact absurd hFd (lt_irrefl _)
  have hiso₂ : DancerHess.IsIsolatedFixedPointIn S J Es := by
    refine ⟨hfix, ‖E' - Es‖, hdpos, fun F hF hSF hFd => ?_⟩
    rcases hfixes F hF hSF with h | h
    · rw [h] at hFd
      exact absurd hFd (lt_irrefl _)
    · exact h
  have hmapsJ : MapsTo S J J := by
    intro z hz
    refine ⟨hS.mapsTo hz.1, ?_, ?_⟩
    · have := sub_mem_of_sub_mem hS hE'C hz.1 hz.2.1
      rwa [hE'fix] at this
    · have := sub_mem_of_sub_mem hS hz.1 hEsC hz.2.2
      rwa [hfix] at this
  have hJcl : IsClosed J := isClosed_orderInterval hS E' Es
  have hJI : ∀ z ∈ J, z ∈ orderIntervalK P₁ P₂ C₁ C₂ (0, xhat₂) (xhat₁, 0) :=
    hsubI E' hE'I₀.2.1
  have hcJ : IsCompact (closure (S '' J)) :=
    hcI.of_isClosed_subset isClosed_closure (closure_mono (image_mono hJI))
  have hclJ : closure (S '' J) ⊆ J := closure_minimal (image_subset_iff.2 hmapsJ) hJcl
  have hconv : Convex ℝ C := hS.solid_C₁.1.1.2.prod hS.solid_C₂.1.1.2
  -- Lemma D.1.3 on `[E′, E*]` with `Θ = ∅`
  have hD13 := DancerHess.lem_D_1_3 hK hconv
    (DancerHess.isStrictlyMonotoneOn_of_isCompetitionSystem hS) hS.continuousOn hE'C hEsC
    hiso₁ hiso₂ ⟨hE'I₀.2.2, sub_ne_zero.2 hE'ne.symm⟩ hcJ hclJ ∅ (by simp) (by simp)
    (by simp)
  obtain ⟨z, hzJ, hzS, -, hztop, hzbot⟩ : ∃ z : ℤ → X₁ × X₂,
      DancerHess.IsIncreasingConnectingOrbit K C S E' Es z := by
    rcases hD13 with ⟨F, hF, hSF, h1, h2, -⟩ | h | ⟨y, hyJ, hyS, -, hytop, hybot⟩
    · exact absurd (hfixes F hF hSF) (by tauto)
    · exact h
    · exact absurd (eq_of_las_of_orbit (hlas Es hEs hfix) (fun n => (hyJ n).1) hyS hybot
        hytop) hE'ne
  -- `E′` is not positive, hence `E′ = E₂`
  have hE'int : E' ∉ interior C := fun h => hE'ne (eq_of_las_of_orbit (hlas E' h hE'fix)
    (fun n => (hzJ n).1) hzS hzbot hztop).symm
  have hE'E₂ : E' = E₂ := eq_E₂_of_fixed hS hEs hE'C hE'fix hE'I₀.2.2 hE'int
  rw [hE'E₂] at hzbot
  -- comparison with the connecting orbit
  intro x hx hxE₂ hxEs hx1
  have hx2 : x.2 ≠ 0 := snd_ne_zero_of_sub_mem hS hEs hxEs
  have hxI : x ∈ orderIntervalK P₁ P₂ C₁ C₂ (0, xhat₂) (xhat₁, 0) :=
    hsubI E₂ hE₂sub x ⟨hx, hxE₂, hxEs⟩
  have hw := ThmE17.iterate_two_sub_E₂_mem_interior hS hxI hx1 hx2
  have hwC : S (S x) ∈ C := hS.mapsTo (hS.mapsTo hx)
  have hlim : Tendsto (fun n => S (S x) - z n) atBot (𝓝 (S (S x) - E₂)) :=
    tendsto_const_nhds.sub hzbot
  obtain ⟨n₀, hn₀⟩ := (hlim.eventually (isOpen_interior.mem_nhds hw)).exists
  have hsq := ThmE17.tendsto_of_sub_mem_of_sub_mem hK (u := fun k : ℕ => S^[k] (S (S x)))
    (a := fun k : ℕ => S^[k] (z n₀)) (b := fun _ => Es)
    (isCompact_closure_range_iterate hS hwC)
    ((hztop.comp (ThmE17.tendsto_add_natCast n₀)).congr fun k =>
      (ThmE17.iterate_orbit hzS n₀ k).symm)
    tendsto_const_nhds
    (fun k => iterate_sub_mem_of_sub_mem hS (hzJ n₀).1 hwC (interior_subset hn₀) k)
    (fun k => by
      have := iterate_sub_mem_of_sub_mem hS hx hEsC hxEs (k + 2)
      rwa [Function.iterate_fixed hfix, Function.iterate_add_apply] at this)
  refine (tendsto_add_atTop_iff_nat 2).1 ?_
  refine hsq.congr fun k => ?_
  rw [Function.iterate_add_apply]
  rfl

omit [NormedSpace ℝ X₁] [NormedSpace ℝ X₂] in
/-- The swap is an isometry of `X₁ × X₂` (sup norm). -/
theorem norm_swap_eq (p : X₁ × X₂) : ‖p.swap‖ = ‖p‖ := by
  simp [Prod.norm_def, max_comm]

omit [NormedSpace ℝ X₁] [NormedSpace ℝ X₂] in
/-- Local asymptotic stability passes to the exchanged system. -/
theorem isLocallyAsymptoticallyStableRelativeTo_swap {D : Set (X₁ × X₂)} {p : X₁ × X₂}
    (h : IsLocallyAsymptoticallyStableRelativeTo S D p) :
    IsLocallyAsymptoticallyStableRelativeTo (Prod.swap ∘ S ∘ Prod.swap) (Prod.swap ⁻¹' D)
      p.swap := by
  obtain ⟨hst, δ, hδ, hatt⟩ := h
  refine ⟨fun ε hε => ?_, δ, hδ, fun x hx hxd => ?_⟩
  · obtain ⟨η, hη, hst'⟩ := hst ε hε
    refine ⟨η, hη, fun x hx hxd n => ?_⟩
    have hxd' : ‖x.swap - p‖ < η := by
      rw [← norm_swap_eq, Prod.swap_sub, Prod.swap_swap]; exact hxd
    have := hst' x.swap hx hxd' n
    rwa [iterate_swap_conj'', ← norm_swap_eq, Prod.swap_sub, Prod.swap_swap]
  · have hxd' : ‖x.swap - p‖ < δ := by
      rw [← norm_swap_eq, Prod.swap_sub, Prod.swap_swap]; exact hxd
    have := (continuous_swap.tendsto _).comp (hatt x.swap hx hxd')
    simp only [iterate_swap_conj'']
    exact this

/-- **Proof of Theorem E.1.16, the connecting orbit from `E₁` to `E*` and comparison** (the
book's "similarly", by exchanging the species). If every positive fixed point is locally
asymptotically stable relative to `C`, a positive fixed point `E*` attracts every
`x ∈ [E*, E₁]_K` with `x₂ ≠ 0`. -/
theorem tendsto_of_mem_upper (hS : IsCompetitionSystem P₁ P₂ C₁ C₂ S xhat₁ xhat₂)
    {Es : X₁ × X₂} (hEs : Es ∈ interior (C₁ ×ˢ C₂)) (hfix : S Es = Es)
    (hlas : ∀ E ∈ interior (C₁ ×ˢ C₂), S E = E →
      IsLocallyAsymptoticallyStableRelativeTo S (C₁ ×ˢ C₂) E) :
    ∀ x ∈ C₁ ×ˢ C₂, (xhat₁, (0 : X₂)) - x ∈ P₁ ×ˢ (-P₂) → x - Es ∈ P₁ ×ˢ (-P₂) →
      x.2 ≠ 0 → Tendsto (fun n : ℕ => S^[n] x) atTop (𝓝 Es) := by
  have hT := isCompetitionSystem_swap hS
  have hint : ∀ a : X₂ × X₁, a ∈ interior (C₂ ×ˢ C₁) ↔ a.swap ∈ interior (C₁ ×ˢ C₂) := by
    intro a
    rw [interior_prod_eq, interior_prod_eq]
    exact ⟨fun h => ⟨h.2, h.1⟩, fun h => ⟨h.2, h.1⟩⟩
  have hlasT : ∀ E ∈ interior (C₂ ×ˢ C₁), (Prod.swap ∘ S ∘ Prod.swap) E = E →
      IsLocallyAsymptoticallyStableRelativeTo (Prod.swap ∘ S ∘ Prod.swap) (C₂ ×ˢ C₁) E := by
    intro E hE hTE
    have hSE : S E.swap = E.swap := by
      have := congrArg Prod.swap hTE
      simpa using this
    have := isLocallyAsymptoticallyStableRelativeTo_swap (hlas E.swap ((hint E).1 hE) hSE)
    rwa [Prod.swap_swap, preimage_swap_prod] at this
  have hTEs : (Prod.swap ∘ S ∘ Prod.swap) Es.swap = Es.swap := by simp [hfix]
  have key := tendsto_of_mem_lower hT ((hint Es.swap).2 (by simpa using hEs)) hTEs hlasT
  intro x hx hxE₁ hxEs hx2
  have hlim := key x.swap ⟨hx.2, hx.1⟩
    ((sub_mem_K_swap_iff' (a := ((0 : X₂), xhat₁)) (b := x.swap)).2 (by simpa using hxE₁))
    ((sub_mem_K_swap_iff' (a := x.swap) (b := Es.swap)).2 (by simpa using hxEs)) hx2
  simp only [iterate_swap_conj''] at hlim
  have := (continuous_swap.tendsto _).comp hlim
  simpa only [Function.comp_def, Prod.swap_swap] using this

end ReactionDiffusionLib.LamLou.AppE.ThmE116

end
