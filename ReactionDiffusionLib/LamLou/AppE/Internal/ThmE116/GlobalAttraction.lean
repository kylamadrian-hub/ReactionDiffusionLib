/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.LamLou.AppE.IsCompetitionSystem
public import ReactionDiffusionLib.LamLou.AppE.CompetitionH5
public import ReactionDiffusionLib.LamLou.AppE.IsLocallyAsymptoticallyStableRelativeTo
import ReactionDiffusionLib.LamLou.AppE.Internal.ThmE116.Attraction
import ReactionDiffusionLib.LamLou.AppE.Internal.ThmE17.Convergence
import ReactionDiffusionLib.LamLou.AppE.Internal.ThmE115.SwapH5
import ReactionDiffusionLib.LamLou.AppE.Internal.LemE114

/-!
# Global attraction of a stable positive fixed point (Lam–Lou, proof of Theorem E.1.16)

K.-Y. Lam and Y. Lou, *Introduction to Reaction-Diffusion Equations*, Springer 2022,
proof of Theorem E.1.16 (p. 302), second part, in outline. By Lemma E.1.14, `E₂` (and likewise
`E₁`) is repelling. Let `x = (x₁, x₂) ∈ C` with `x_i ≠ 0`, `i = 1, 2`. By Theorem E.1.7 the
omega limit set of `x` lies in `I = [E₂, E₁]`; since `Sⁿ(x) ↛ E_i` for `i = 1, 2`, the argument
of Step 3 of the proof of Theorem E.1.7 gives a point `x′ = (x′₁, x′₂) ∈ I` of the omega limit
set with `x′_i ≠ 0` for both `i`. Then `E₂ ≪_K S²(x′) ≪_K E₁`, hence `E₂ ≪_K Sⁿ(x) ≪_K E₁` for
some `n ≫ 1`, and comparison with the orbits connecting `E_i` to `E*` gives `Sⁿ(x) → E*`.

## Results

* `exists_iterate_sub_E₂_mem_interior`: if `x ∈ C`, `x_i ≠ 0` and `Sⁿ(x) ↛ E₂`, then
  `E₂ ≪_K Sⁿ(x)` for some `n`.
* `exists_E₁_sub_iterate_mem_interior`: the symmetric statement at `E₁`.
* `tendsto_of_forall_las`: under (H1)–(H5), if every positive fixed point is locally
  asymptotically stable relative to `C`, every positive fixed point `E*` attracts every `x ∈ C`
  with `x_i ≠ 0`.
* `thm_E_1_16`: Theorem E.1.16 (existence, uniqueness and global attraction).

## Route notes

* The book finds one time `n` with `E₂ ≪_K Sⁿ(x) ≪_K E₁`. Here the two one-sided statements
  `E₂ ≪_K S^{n₁}(x)` and `S^{n₂}(x) ≪_K E₁` are obtained separately (from `Sⁿ(x) ↛ E₂` and
  `Sⁿ(x) ↛ E₁` respectively); this suffices for the comparison. Each is shown by analysing
  `ω(x) ⊆ I`: a point of `ω(x)` with both components nonzero gives `E₂ ≪_K S²(x′)` (H4); a
  point on the first axis gives `E₁ ∈ ω(x)` and `E₂ ≪_K E₁`; `E₀ ∈ ω(x)` puts an iterate in
  `I`; otherwise `ω(x)` lies on `{0} × (C₂ \ {0})` and collapses to `{E₂}` (Step 3 of the proof
  of Theorem E.1.7), so that `Sⁿ(x) → E₂`.
* The comparison uses the points `E₂ + t(E* − E₂)` and `E₁ + t(E* − E₁)` (small `t > 0`) of
  the order intervals `[E₂, E*]_K` and `[E*, E₁]_K`, attracted to `E*` by
  `tendsto_of_mem_lower` and `tendsto_of_mem_upper` (the connecting orbits of the book).

## References

* K.-Y. Lam and Y. Lou, *Introduction to Reaction-Diffusion Equations*, Springer 2022,
  Theorem E.1.16 and its proof, Lemma E.1.14, proof of Theorem E.1.7 (Step 3).
-/

public section

namespace ReactionDiffusionLib.LamLou.AppE.ThmE116

open Set Filter Topology
open scoped Pointwise

variable {X₁ X₂ : Type*} [NormedAddCommGroup X₁] [NormedSpace ℝ X₁]
  [NormedAddCommGroup X₂] [NormedSpace ℝ X₂]
  {P₁ C₁ : Set X₁} {P₂ C₂ : Set X₂} {S : X₁ × X₂ → X₁ × X₂} {xhat₁ : X₁} {xhat₂ : X₂}

/-- `E₂ ≪_K E₁`. -/
theorem E₁_sub_E₂_mem_interior (hS : IsCompetitionSystem P₁ P₂ C₁ C₂ S xhat₁ xhat₂) :
    (xhat₁, (0 : X₂)) - ((0 : X₁), xhat₂) ∈ interior (P₁ ×ˢ (-P₂)) := by
  rw [interior_prod_eq]
  refine ⟨by simpa using interior_mono hS.C₁_subset hS.h3_mem₁, ?_⟩
  simpa using neg_mem_interior_neg_of_mem (interior_mono hS.C₂_subset hS.h3_mem₂)

/-- **Proof of Theorem E.1.16, last part (lower half).** If `x ∈ C`, `x_i ≠ 0` and
`Sⁿ(x) ↛ E₂`, then `E₂ ≪_K Sⁿ(x)` for some `n`. -/
theorem exists_iterate_sub_E₂_mem_interior (hS : IsCompetitionSystem P₁ P₂ C₁ C₂ S xhat₁ xhat₂)
    {x : X₁ × X₂} (hx : x ∈ C₁ ×ˢ C₂) (hx1 : x.1 ≠ 0) (hx2 : x.2 ≠ 0)
    (hnot : ¬ Tendsto (fun n : ℕ => S^[n] x) atTop (𝓝 ((0 : X₁), xhat₂))) :
    ∃ n : ℕ, S^[n] x - ((0 : X₁), xhat₂) ∈ interior (P₁ ×ˢ (-P₂)) := by
  by_contra hcon
  push Not at hcon
  set Ω := omegaLimit atTop (fun n : ℕ => S^[n]) {x} with hΩ
  have hG : ∀ d ∈ Ω, d - ((0 : X₁), xhat₂) ∉ interior (P₁ ×ˢ (-P₂)) := by
    intro d hd hdint
    rw [hΩ, mem_omegaLimit_singleton_iff_mapClusterPt] at hd
    have hev : ∀ᶠ y in 𝓝 d, y - ((0 : X₁), xhat₂) ∈ interior (P₁ ×ˢ (-P₂)) :=
      ((continuous_id.sub continuous_const).continuousAt).eventually_mem
        (isOpen_interior.mem_nhds hdint)
    obtain ⟨n, hn⟩ := (hd.frequently hev).exists
    exact hcon n hn
  have hax : ∀ c ∈ Ω, c.1 = 0 ∧ c.2 ≠ 0 := by
    intro c hc
    have hcI := omegaLimit_subset_orderIntervalK hS x hx hc
    have h1 : c.1 = 0 := by
      by_contra h1
      by_cases h2 : c.2 = 0
      · have hceq : (c.1, (0 : X₂)) = c := Prod.ext rfl h2.symm
        have hlim := hS.h3_tendsto₁ c.1 ⟨hcI.1.1, h1⟩
        rw [hceq] at hlim
        exact hG _ (ThmE17.mem_omegaLimit_of_tendsto hS hx hc hlim) (E₁_sub_E₂_mem_interior hS)
      · exact hG _ (ThmE17.iterate_mem_omegaLimit hS hx hc 2)
          (ThmE17.iterate_two_sub_E₂_mem_interior hS hcI h1 h2)
    refine ⟨h1, fun h2 => ?_⟩
    have hc0 : c = 0 := Prod.ext h1 h2
    rw [hΩ, hc0, mem_omegaLimit_singleton_iff_mapClusterPt] at hc
    obtain ⟨m, hm⟩ := (hc.frequently (ThmE17.eventually_mem_I hS)).exists
    have hmI := hm (hS.mapsTo.iterate m hx)
    obtain ⟨h1', h2'⟩ := ThmE17.iterate_ne_zero hS hx hx1 hx2 m
    have h := ThmE17.iterate_two_sub_E₂_mem_interior hS hmI h1' h2'
    have e : S^[m + 2] x = S (S (S^[m] x)) := by
      rw [add_comm, Function.iterate_add_apply]
      rfl
    exact hcon (m + 2) (e ▸ h)
  exact hnot (ThmE17.tendsto_of_omegaLimit_subset hS hx (ThmE17.omegaLimit_eq_E₂ hS hx hax))

/-- **Proof of Theorem E.1.16, last part (upper half).** If `x ∈ C`, `x_i ≠ 0` and
`Sⁿ(x) ↛ E₁`, then `Sⁿ(x) ≪_K E₁` for some `n` (by exchanging the species). -/
theorem exists_E₁_sub_iterate_mem_interior (hS : IsCompetitionSystem P₁ P₂ C₁ C₂ S xhat₁ xhat₂)
    {x : X₁ × X₂} (hx : x ∈ C₁ ×ˢ C₂) (hx1 : x.1 ≠ 0) (hx2 : x.2 ≠ 0)
    (hnot : ¬ Tendsto (fun n : ℕ => S^[n] x) atTop (𝓝 (xhat₁, (0 : X₂)))) :
    ∃ n : ℕ, (xhat₁, (0 : X₂)) - S^[n] x ∈ interior (P₁ ×ˢ (-P₂)) := by
  have hT := isCompetitionSystem_swap hS
  have hnotT : ¬ Tendsto (fun n : ℕ => (Prod.swap ∘ S ∘ Prod.swap)^[n] x.swap) atTop
      (𝓝 ((0 : X₂), xhat₁)) := by
    intro h
    simp only [iterate_swap_conj'', Prod.swap_swap] at h
    apply hnot
    have := (continuous_swap.tendsto _).comp h
    simpa [Function.comp_def] using this
  obtain ⟨n, hn⟩ := exists_iterate_sub_E₂_mem_interior hT ⟨hx.2, hx.1⟩ hx2 hx1 hnotT
  refine ⟨n, ?_⟩
  rw [iterate_swap_conj'', Prod.swap_swap, interior_prod_eq] at hn
  rw [interior_prod_eq]
  obtain ⟨h1, h2⟩ := hn
  refine ⟨?_, ?_⟩
  · simpa using neg_mem_interior_of_mem_interior_neg' h2
  · simpa using neg_mem_interior_neg_of_mem h1

/-- **Proof of Theorem E.1.16 (global attraction).** Under (H1)–(H5), if every positive fixed
point is locally asymptotically stable relative to `C`, then every positive fixed point `E*`
attracts every `x ∈ C` with `x_i ≠ 0`, `i = 1, 2`. -/
theorem tendsto_of_forall_las (hS : IsCompetitionSystem P₁ P₂ C₁ C₂ S xhat₁ xhat₂)
    (hH5 : CompetitionH5 P₁ P₂ C₁ C₂ S xhat₁ xhat₂)
    {Es : X₁ × X₂} (hEs : Es ∈ interior (C₁ ×ˢ C₂)) (hfix : S Es = Es)
    (hlas : ∀ E ∈ interior (C₁ ×ˢ C₂), S E = E →
      IsLocallyAsymptoticallyStableRelativeTo S (C₁ ×ˢ C₂) E) :
    ∀ x ∈ C₁ ×ˢ C₂, x.1 ≠ 0 → x.2 ≠ 0 → Tendsto (fun n : ℕ => S^[n] x) atTop (𝓝 Es) := by
  intro x hx hx1 hx2
  set K : Set (X₁ × X₂) := P₁ ×ˢ (-P₂) with hKdef
  set E₁ : X₁ × X₂ := (xhat₁, (0 : X₂)) with hE₁
  set E₂ : X₁ × X₂ := ((0 : X₁), xhat₂) with hE₂
  have hK : IsCone K := isCone_K hS
  have hEsC : Es ∈ C₁ ×ˢ C₂ := interior_subset hEs
  have hconv : Convex ℝ (C₁ ×ˢ C₂) := hS.solid_C₁.1.1.2.prod hS.solid_C₂.1.1.2
  have hEs0 := ThmE17.ne_zero_of_mem_interior hS hEs
  have hlow := tendsto_of_mem_lower hS hEs hfix hlas
  have hup := tendsto_of_mem_upper hS hEs hfix hlas
  have hEs₂ := fixed_sub_E₂_mem_interior hS hEs hfix
  have hEs₁ := E₁_sub_fixed_mem_interior hS hEs hfix
  -- `E₂` and `E₁` are repelling (Lemma E.1.14)
  have hnot₂ := lem_E_1_14 hS hH5 hEsC hEs₂ hlow x hx hx1 hx2
  have hnot₁ := lem_E_1_14_E₁ hS hH5 hEsC hEs₁ hup x hx hx1 hx2
  obtain ⟨n₁, hn₁⟩ := exists_iterate_sub_E₂_mem_interior hS hx hx1 hx2 hnot₂
  obtain ⟨n₂, hn₂⟩ := exists_E₁_sub_iterate_mem_interior hS hx hx1 hx2 hnot₁
  -- a point of `[E₂, E*]_K` below `S^{n₁}(x)`
  obtain ⟨s, hs, hsK⟩ := AppC.exists_sub_smul_mem_of_mem_interior hn₁ (Es - E₂)
  set t : ℝ := min s 1 with ht
  have ht0 : 0 < t := lt_min hs one_pos
  have ht1 : t ≤ 1 := min_le_right s 1
  set z : X₁ × X₂ := E₂ + t • (Es - E₂) with hz
  have hzC : z ∈ C₁ ×ˢ C₂ := hconv.add_smul_sub_mem (ThmE17.E₂_mem hS) hEsC ⟨ht0.le, ht1⟩
  have hzK : S^[n₁] x - z ∈ K := by
    have := hsK t ht0.le (min_le_left s 1)
    rwa [hz, ← sub_sub]
  have hzE₂ : z - E₂ ∈ K := by
    rw [hz, add_sub_cancel_left]
    exact AppC.smul_mem hK ht0.le (interior_subset hEs₂)
  have hEsz : Es - z ∈ K := by
    have e : Es - z = (1 - t) • (Es - E₂) := by rw [hz]; module
    rw [e]
    exact AppC.smul_mem hK (by linarith) (interior_subset hEs₂)
  have hz1 : z.1 ≠ 0 := by
    have e : z.1 = t • Es.1 := by simp [hz, hE₂]
    rw [e]
    exact smul_ne_zero ht0.ne' hEs0.1
  have hzlim := hlow z hzC hzE₂ hEsz hz1
  -- a point of `[E*, E₁]_K` above `S^{n₂}(x)`
  obtain ⟨s', hs', hsK'⟩ := AppC.exists_sub_smul_mem_of_mem_interior hn₂ (E₁ - Es)
  set t' : ℝ := min s' 1 with ht'
  have ht0' : 0 < t' := lt_min hs' one_pos
  have ht1' : t' ≤ 1 := min_le_right s' 1
  set w : X₁ × X₂ := E₁ + t' • (Es - E₁) with hw
  have hwC : w ∈ C₁ ×ˢ C₂ := hconv.add_smul_sub_mem (ThmE17.E₁_mem hS) hEsC ⟨ht0'.le, ht1'⟩
  have hwK : w - S^[n₂] x ∈ K := by
    have := hsK' t' ht0'.le (min_le_left s' 1)
    have e : w - S^[n₂] x = E₁ - S^[n₂] x - t' • (E₁ - Es) := by rw [hw]; module
    rwa [e]
  have hE₁w : E₁ - w ∈ K := by
    have e : E₁ - w = t' • (E₁ - Es) := by rw [hw]; module
    rw [e]
    exact AppC.smul_mem hK ht0'.le (interior_subset hEs₁)
  have hwEs : w - Es ∈ K := by
    have e : w - Es = (1 - t') • (E₁ - Es) := by rw [hw]; module
    rw [e]
    exact AppC.smul_mem hK (by linarith) (interior_subset hEs₁)
  have hw2 : w.2 ≠ 0 := by
    have e : w.2 = t' • Es.2 := by simp [hw, hE₁]
    rw [e]
    exact smul_ne_zero ht0'.ne' hEs0.2
  have hwlim := hup w hwC hE₁w hwEs hw2
  -- comparison
  have hshift : ∀ k m n : ℕ, m + n = n₁ + n₂ →
      S^[k] (S^[n₁ + n₂] x) = S^[k + m] (S^[n] x) := by
    intro k m n hmn
    rw [← Function.iterate_add_apply, ← Function.iterate_add_apply]
    congr 1
    omega
  have hsq := ThmE17.tendsto_of_sub_mem_of_sub_mem hK
    (u := fun k : ℕ => S^[k] (S^[n₁ + n₂] x)) (a := fun k : ℕ => S^[k + n₂] z)
    (b := fun k : ℕ => S^[k + n₁] w)
    (isCompact_closure_range_iterate hS (hS.mapsTo.iterate _ hx))
    ((tendsto_add_atTop_iff_nat n₂).2 hzlim) ((tendsto_add_atTop_iff_nat n₁).2 hwlim)
    (fun k => by
      rw [hshift k n₂ n₁ (by omega)]
      exact iterate_sub_mem_of_sub_mem hS hzC (hS.mapsTo.iterate _ hx) hzK _)
    (fun k => by
      rw [hshift k n₁ n₂ (by omega)]
      exact iterate_sub_mem_of_sub_mem hS (hS.mapsTo.iterate _ hx) hwC hwK _)
  exact ThmE17.tendsto_of_tendsto_iterate _ hsq

/-- **Lam–Lou, Theorem E.1.16** (internal form). Under (H1)–(H5), if `S` has a positive fixed
point and every positive fixed point is locally asymptotically stable relative to `C`, there is
exactly one positive fixed point `E*`, and `Sⁿ(x) → E*` for every `x ∈ C` with `x_i ≠ 0`. -/
theorem thm_E_1_16 (hS : IsCompetitionSystem P₁ P₂ C₁ C₂ S xhat₁ xhat₂)
    (hH5 : CompetitionH5 P₁ P₂ C₁ C₂ S xhat₁ xhat₂)
    (hpos : ∃ E ∈ interior (C₁ ×ˢ C₂), S E = E)
    (hlas : ∀ E ∈ interior (C₁ ×ˢ C₂), S E = E →
      IsLocallyAsymptoticallyStableRelativeTo S (C₁ ×ˢ C₂) E) :
    ∃ Es ∈ interior (C₁ ×ˢ C₂), S Es = Es ∧
      (∀ E ∈ interior (C₁ ×ˢ C₂), S E = E → E = Es) ∧
      ∀ x ∈ C₁ ×ˢ C₂, x.1 ≠ 0 → x.2 ≠ 0 → Tendsto (fun n : ℕ => S^[n] x) atTop (𝓝 Es) := by
  obtain ⟨Es, hEs, hfix⟩ := hpos
  have hatt := tendsto_of_forall_las hS hH5 hEs hfix hlas
  refine ⟨Es, hEs, hfix, fun E hE hSE => ?_, hatt⟩
  have h0 := ThmE17.ne_zero_of_mem_interior hS hE
  have hlim := hatt E (interior_subset hE) h0.1 h0.2
  simp only [Function.iterate_fixed hSE] at hlim
  exact tendsto_nhds_unique tendsto_const_nhds hlim

end ReactionDiffusionLib.LamLou.AppE.ThmE116

end
