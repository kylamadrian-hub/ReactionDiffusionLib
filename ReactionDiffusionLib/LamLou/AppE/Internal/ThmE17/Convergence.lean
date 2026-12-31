/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.LamLou.AppE.Internal.MonotoneSwap
public import ReactionDiffusionLib.LamLou.Internal.DancerHess.IndexStep
public import ReactionDiffusionLib.LamLou.Internal.IndexE15.InhomogeneousEquation
import ReactionDiffusionLib.LamLou.AppE.Internal.RepellingBoundary
import ReactionDiffusionLib.LamLou.Internal.AppC.Eigen

/-!
# Convergence of orbits for competition systems (Lam–Lou, proof of Theorem E.1.7, Steps 2–3)

Let `S` satisfy (H1)–(H4) of Lam–Lou, Section E.1, and `I = [E₂, E₁]_K`.

* Step 2 of the book's proof: an increasing entire orbit from `E₂` to `E₁` (alternative (b)
  of Lemma D.1.3) gives `Sⁿ(x) → E₁` for every `x ∈ I` with `x_i ≠ 0` (alternative 1 of
  Theorem E.1.7); a decreasing one (alternative (c)) gives alternative 2. As in the book:
  `E₂ ≪_K S²(x)` by Remark E.1.3, so `z_{n₀} ≤_K S²(x) ≤_K E₁` for some `n₀`, and the orbit is
  squeezed (it is precompact).
* Step 3 of the book's proof: under alternative 1, every `x ∈ C` with `x_i ≠ 0` satisfies
  `Sⁿ(x) → E₁` or `Sⁿ(x) → E₂`; alternative 2 is the same statement for the conjugate map
  `σ ∘ S ∘ σ` (`isCompetitionSystem_swap`).

## Route of Step 3

The book distinguishes (i) `S^{n₀}(x) ∈ I` for some `n₀` and (ii) `Sⁿ(x) ∉ I` for all `n`; in
case (ii) `ω(x)` lies on the two semi-trivial axes away from `E₀`. Here, under alternative 1:

* `E₁` attracts a neighbourhood of itself in `C`: for `y ∈ C` near `E₁`,
  `(x̂₁/2, x̂₂/2) ≤_K y ≤_K (y₁, 0)`, and both comparison orbits converge to `E₁`.
  Hence `E₁ ∈ ω(x)` implies `Sⁿ(x) → E₁`; case (i) also gives `Sⁿ(x) → E₁`.
* Otherwise every point of `ω(x)` lies on `{0} × (C₂ \ {0})` (it lies in `I`, avoids a
  neighbourhood of `E₀` contained in `I`, and a point with nonzero first component would put `E₁`
  in `ω(x)` by (H3) or alternative 1).
* The book concludes from connectedness of `ω(x)` and invariance. Here: each `c ∈ ω(x)` has a
  backward orbit `bₙ` in `ω(x)` (precompactness), whose cluster set is closed, forward invariant
  and on the axis, hence contains `E₂` by (H3). For `bₙ` near `E₂`, `bₙ ≤_K (0, x̂₂/2)`, so
  `c = Sⁿ(bₙ) ≤_K Sⁿ(0, x̂₂/2) → E₂`; with `E₂ ≤_K c` this gives `c = E₂`. So `ω(x) = {E₂}`.

## Main results

* `ReactionDiffusionLib.LamLou.AppE.ThmE17.tendsto_E₁_of_increasing`
* `ReactionDiffusionLib.LamLou.AppE.ThmE17.tendsto_E₂_of_decreasing`
* `ReactionDiffusionLib.LamLou.AppE.ThmE17.tendsto_of_alternative₁`
* `ReactionDiffusionLib.LamLou.AppE.ThmE17.tendsto_of_alternative₂`

## References

* K.-Y. Lam and Y. Lou, *Introduction to Reaction-Diffusion Equations*, Springer 2022,
  Appendix E, Remark E.1.3 and Theorem E.1.7 (Steps 2 and 3 of the proof).
-/

public section

namespace ReactionDiffusionLib.LamLou.AppE.ThmE17

open Set Filter Topology
open scoped Pointwise

/-- **Squeezing.** A precompact sequence between two sequences with the same limit converges
to that limit (closed cone `K` with `K ∩ −K = {0}`). -/
theorem tendsto_of_sub_mem_of_sub_mem {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {K : Set X} (hK : IsCone K) {u a b : ℕ → X} {L : X}
    (hu : IsCompact (closure (range u))) (ha : Tendsto a atTop (𝓝 L))
    (hb : Tendsto b atTop (𝓝 L)) (hau : ∀ n, u n - a n ∈ K) (hub : ∀ n, b n - u n ∈ K) :
    Tendsto u atTop (𝓝 L) := by
  refine AppC.tendsto_of_isCompact_of_unique hu (fun n => subset_closure (mem_range_self n)) L ?_
  intro ψ hψ w hw
  have h1 : w - L ∈ K := AppC.sub_mem_of_tendsto hK (ha.comp hψ) hw (fun n => hau (ψ n))
  have h2 : L - w ∈ K := AppC.sub_mem_of_tendsto hK hw (hb.comp hψ) (fun n => hub (ψ n))
  exact sub_eq_zero.1 (AppC.eq_zero_of_neg_mem hK h1 (by rwa [neg_sub]))

variable {X₁ X₂ : Type*} [NormedAddCommGroup X₁] [NormedSpace ℝ X₁]
  [NormedAddCommGroup X₂] [NormedSpace ℝ X₂]
  {P₁ C₁ : Set X₁} {P₂ C₂ : Set X₂} {S : X₁ × X₂ → X₁ × X₂} {xhat₁ : X₁} {xhat₂ : X₂}

/-! ### Basic facts -/

/-- Under (H2), `x̂₁ ≠ 0` (`r̃_{C₁}(f₁) > 1` forces `X₁ ≠ 0`, and `0 ∉ Int C₁`). -/
theorem xhat₁_ne_zero (hS : IsCompetitionSystem P₁ P₂ C₁ C₂ S xhat₁ xhat₂) : xhat₁ ≠ 0 := by
  obtain ⟨f₁, f₂, hf₁, -, -⟩ := hS.h2
  obtain ⟨e, -, he0⟩ := IndexE15.exists_mem_ne_zero_of_one_lt hf₁.1 hf₁.2.2.2.2
  intro h
  exact AppC.zero_notMem_interior hS.solid_C₁.1 he0 (h ▸ hS.h3_mem₁)

/-- Under (H2), `x̂₂ ≠ 0`. -/
theorem xhat₂_ne_zero (hS : IsCompetitionSystem P₁ P₂ C₁ C₂ S xhat₁ xhat₂) : xhat₂ ≠ 0 := by
  obtain ⟨f₁, f₂, -, hf₂, -⟩ := hS.h2
  obtain ⟨e, -, he0⟩ := IndexE15.exists_mem_ne_zero_of_one_lt hf₂.1 hf₂.2.2.2.2
  intro h
  exact AppC.zero_notMem_interior hS.solid_C₂.1 he0 (h ▸ hS.h3_mem₂)

theorem E₁_mem (hS : IsCompetitionSystem P₁ P₂ C₁ C₂ S xhat₁ xhat₂) :
    (xhat₁, (0 : X₂)) ∈ C₁ ×ˢ C₂ :=
  ⟨interior_subset hS.h3_mem₁, AppC.zero_mem hS.solid_C₂.1⟩

theorem E₂_mem (hS : IsCompetitionSystem P₁ P₂ C₁ C₂ S xhat₁ xhat₂) :
    ((0 : X₁), xhat₂) ∈ C₁ ×ˢ C₂ :=
  ⟨AppC.zero_mem hS.solid_C₁.1, interior_subset hS.h3_mem₂⟩

/-- Membership in `I = [E₂, E₁]_K` in components. -/
theorem mem_I_iff {z : X₁ × X₂} :
    z ∈ orderIntervalK P₁ P₂ C₁ C₂ (0, xhat₂) (xhat₁, 0) ↔
      z ∈ C₁ ×ˢ C₂ ∧ (z.1 ∈ P₁ ∧ xhat₂ - z.2 ∈ P₂) ∧ (xhat₁ - z.1 ∈ P₁ ∧ z.2 ∈ P₂) := by
  change z ∈ C₁ ×ˢ C₂ ∧ _ ∧ _ ↔ _
  rw [sub_mem_K_iff, sub_mem_K_iff]
  simp

/-- `S` maps `I` into itself (monotonicity and fixed `E₁`, `E₂`). -/
theorem mapsTo_I (hS : IsCompetitionSystem P₁ P₂ C₁ C₂ S xhat₁ xhat₂) :
    MapsTo S (orderIntervalK P₁ P₂ C₁ C₂ (0, xhat₂) (xhat₁, 0))
      (orderIntervalK P₁ P₂ C₁ C₂ (0, xhat₂) (xhat₁, 0)) := by
  intro y hy
  refine ⟨hS.mapsTo hy.1, ?_, ?_⟩
  · have := sub_mem_of_sub_mem hS (E₂_mem hS) hy.1 hy.2.1
    rwa [hS.h3_fixed₂] at this
  · have := sub_mem_of_sub_mem hS hy.1 (E₁_mem hS) hy.2.2
    rwa [hS.h3_fixed₁] at this

/-- `E₂ ∉ Int C`. -/
theorem E₂_notMem_interior (hS : IsCompetitionSystem P₁ P₂ C₁ C₂ S xhat₁ xhat₂) :
    ((0 : X₁), xhat₂) ∉ interior (C₁ ×ˢ C₂) := by
  rw [interior_prod_eq]
  exact fun h => AppC.zero_notMem_interior hS.solid_C₁.1 (xhat₁_ne_zero hS) h.1

/-- `E₁ ∉ Int C`. -/
theorem E₁_notMem_interior (hS : IsCompetitionSystem P₁ P₂ C₁ C₂ S xhat₁ xhat₂) :
    (xhat₁, (0 : X₂)) ∉ interior (C₁ ×ˢ C₂) := by
  rw [interior_prod_eq]
  exact fun h => AppC.zero_notMem_interior hS.solid_C₂.1 (xhat₂_ne_zero hS) h.2

/-- Points of `Int C` have nonzero components. -/
theorem ne_zero_of_mem_interior (hS : IsCompetitionSystem P₁ P₂ C₁ C₂ S xhat₁ xhat₂)
    {y : X₁ × X₂} (hy : y ∈ interior (C₁ ×ˢ C₂)) : y.1 ≠ 0 ∧ y.2 ≠ 0 := by
  rw [interior_prod_eq] at hy
  exact ⟨fun h => AppC.zero_notMem_interior hS.solid_C₁.1 (xhat₁_ne_zero hS) (h ▸ hy.1),
    fun h => AppC.zero_notMem_interior hS.solid_C₂.1 (xhat₂_ne_zero hS) (h ▸ hy.2)⟩

/-- Along an orbit starting at `x` with `x_i ≠ 0`, the components stay nonzero. -/
theorem iterate_ne_zero (hS : IsCompetitionSystem P₁ P₂ C₁ C₂ S xhat₁ xhat₂)
    {x : X₁ × X₂} (hx : x ∈ C₁ ×ˢ C₂) (hx1 : x.1 ≠ 0) (hx2 : x.2 ≠ 0) (m : ℕ) :
    (S^[m] x).1 ≠ 0 ∧ (S^[m] x).2 ≠ 0 := by
  rcases m with _ | k
  · exact ⟨hx1, hx2⟩
  · exact ne_zero_of_mem_interior hS (iterate_succ_mem_interior hS hx hx1 hx2 k)

/-- Remark E.1.3 (lower half): `E₂ ≪_K S²(p)` for `p ∈ I` with `p_i ≠ 0`. -/
theorem iterate_two_sub_E₂_mem_interior (hS : IsCompetitionSystem P₁ P₂ C₁ C₂ S xhat₁ xhat₂)
    {p : X₁ × X₂} (hp : p ∈ orderIntervalK P₁ P₂ C₁ C₂ (0, xhat₂) (xhat₁, 0)) (h1 : p.1 ≠ 0)
    (h2 : p.2 ≠ 0) : S (S p) - ((0 : X₁), xhat₂) ∈ interior (P₁ ×ˢ (-P₂)) := by
  have hint := hS.h4_interior p hp.1 h1 h2
  have hSp := mapsTo_I hS hp
  have hne : S p - ((0 : X₁), xhat₂) ≠ 0 := fun h => by
    rw [sub_eq_zero] at h
    exact E₂_notMem_interior hS (h ▸ hint)
  have := hS.h4_strong _ (E₂_mem hS) (S p) hSp.1 ⟨hSp.2.1, hne⟩ (Or.inr hint)
  rwa [hS.h3_fixed₂] at this

/-- Remark E.1.3 (upper half): `S²(p) ≪_K E₁` for `p ∈ I` with `p_i ≠ 0`. -/
theorem E₁_sub_iterate_two_mem_interior (hS : IsCompetitionSystem P₁ P₂ C₁ C₂ S xhat₁ xhat₂)
    {p : X₁ × X₂} (hp : p ∈ orderIntervalK P₁ P₂ C₁ C₂ (0, xhat₂) (xhat₁, 0)) (h1 : p.1 ≠ 0)
    (h2 : p.2 ≠ 0) : (xhat₁, (0 : X₂)) - S (S p) ∈ interior (P₁ ×ˢ (-P₂)) := by
  have hint := hS.h4_interior p hp.1 h1 h2
  have hSp := mapsTo_I hS hp
  have hne : (xhat₁, (0 : X₂)) - S p ≠ 0 := fun h => by
    rw [sub_eq_zero] at h
    exact E₁_notMem_interior hS (h ▸ hint)
  have := hS.h4_strong (S p) hSp.1 _ (E₁_mem hS) ⟨hSp.2.2, hne⟩ (Or.inl hint)
  rwa [hS.h3_fixed₁] at this

/-! ### Step 2 of the proof of Theorem E.1.7 -/

omit [NormedAddCommGroup X₁] [NormedAddCommGroup X₂] [NormedSpace ℝ X₁] [NormedSpace ℝ X₂] in
/-- Iterates along an entire orbit. -/
theorem iterate_orbit {z : ℤ → X₁ × X₂} (hz : ∀ n, S (z n) = z (n + 1)) (n₀ : ℤ) (k : ℕ) :
    S^[k] (z n₀) = z (n₀ + k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, hz]
    push_cast
    ring_nf

/-- `n₀ + k → ∞` as `k → ∞`. -/
theorem tendsto_add_natCast (n₀ : ℤ) : Tendsto (fun k : ℕ => n₀ + (k : ℤ)) atTop atTop :=
  tendsto_atTop_add_const_left atTop n₀ tendsto_natCast_atTop_atTop

/-- **Step 2, alternative (b)**: an increasing entire orbit from `E₂` to `E₁` gives
`Sⁿ(p) → E₁` for every `p ∈ I` with `p_i ≠ 0`. -/
theorem tendsto_E₁_of_increasing (hS : IsCompetitionSystem P₁ P₂ C₁ C₂ S xhat₁ xhat₂)
    {z : ℤ → X₁ × X₂}
    (hz : DancerHess.IsIncreasingConnectingOrbit (P₁ ×ˢ (-P₂)) (C₁ ×ˢ C₂) S (0, xhat₂)
      (xhat₁, 0) z) :
    ∀ p ∈ orderIntervalK P₁ P₂ C₁ C₂ (0, xhat₂) (xhat₁, 0), p.1 ≠ 0 → p.2 ≠ 0 →
      Tendsto (fun n : ℕ => S^[n] p) atTop (𝓝 (xhat₁, 0)) := by
  intro p hp h1 h2
  have hK := isCone_K hS
  obtain ⟨hzI, hzS, -, hztop, hzbot⟩ := hz
  have hw := iterate_two_sub_E₂_mem_interior hS hp h1 h2
  have hwI : S (S p) ∈ orderIntervalK P₁ P₂ C₁ C₂ (0, xhat₂) (xhat₁, 0) :=
    mapsTo_I hS (mapsTo_I hS hp)
  have hlim : Tendsto (fun n => S (S p) - z n) atBot (𝓝 (S (S p) - ((0 : X₁), xhat₂))) :=
    tendsto_const_nhds.sub hzbot
  obtain ⟨n₀, hn₀⟩ := (hlim.eventually (isOpen_interior.mem_nhds hw)).exists
  have hz₀ : z n₀ ∈ C₁ ×ˢ C₂ := (hzI n₀).1
  have hsq := tendsto_of_sub_mem_of_sub_mem hK (u := fun k : ℕ => S^[k] (S (S p)))
    (a := fun k : ℕ => S^[k] (z n₀)) (b := fun _ => (xhat₁, (0 : X₂)))
    (isCompact_closure_range_iterate hS hwI.1)
    ((hztop.comp (tendsto_add_natCast n₀)).congr fun k => (iterate_orbit hzS n₀ k).symm)
    tendsto_const_nhds
    (fun k => iterate_sub_mem_of_sub_mem hS hz₀ hwI.1 (interior_subset hn₀) k)
    (fun k => ((mapsTo_I hS).iterate k hwI).2.2)
  refine (tendsto_add_atTop_iff_nat 2).1 ?_
  refine hsq.congr fun k => ?_
  rw [Function.iterate_add_apply]
  rfl

/-- **Step 2, alternative (c)**: a decreasing entire orbit from `E₁` to `E₂` gives
`Sⁿ(p) → E₂` for every `p ∈ I` with `p_i ≠ 0`. -/
theorem tendsto_E₂_of_decreasing (hS : IsCompetitionSystem P₁ P₂ C₁ C₂ S xhat₁ xhat₂)
    {y : ℤ → X₁ × X₂}
    (hy : DancerHess.IsDecreasingConnectingOrbit (P₁ ×ˢ (-P₂)) (C₁ ×ˢ C₂) S (0, xhat₂)
      (xhat₁, 0) y) :
    ∀ p ∈ orderIntervalK P₁ P₂ C₁ C₂ (0, xhat₂) (xhat₁, 0), p.1 ≠ 0 → p.2 ≠ 0 →
      Tendsto (fun n : ℕ => S^[n] p) atTop (𝓝 (0, xhat₂)) := by
  intro p hp h1 h2
  have hK := isCone_K hS
  obtain ⟨hyI, hyS, -, hytop, hybot⟩ := hy
  have hw := E₁_sub_iterate_two_mem_interior hS hp h1 h2
  have hwI : S (S p) ∈ orderIntervalK P₁ P₂ C₁ C₂ (0, xhat₂) (xhat₁, 0) :=
    mapsTo_I hS (mapsTo_I hS hp)
  have hlim : Tendsto (fun n => y n - S (S p)) atBot (𝓝 ((xhat₁, (0 : X₂)) - S (S p))) :=
    hybot.sub tendsto_const_nhds
  obtain ⟨n₀, hn₀⟩ := (hlim.eventually (isOpen_interior.mem_nhds hw)).exists
  have hy₀ : y n₀ ∈ C₁ ×ˢ C₂ := (hyI n₀).1
  have hsq := tendsto_of_sub_mem_of_sub_mem hK (u := fun k : ℕ => S^[k] (S (S p)))
    (a := fun _ => ((0 : X₁), xhat₂)) (b := fun k : ℕ => S^[k] (y n₀))
    (isCompact_closure_range_iterate hS hwI.1) tendsto_const_nhds
    ((hytop.comp (tendsto_add_natCast n₀)).congr fun k => (iterate_orbit hyS n₀ k).symm)
    (fun k => ((mapsTo_I hS).iterate k hwI).2.1)
    (fun k => iterate_sub_mem_of_sub_mem hS hwI.1 hy₀ (interior_subset hn₀) k)
  refine (tendsto_add_atTop_iff_nat 2).1 ?_
  refine hsq.congr fun k => ?_
  rw [Function.iterate_add_apply]
  rfl

/-! ### Omega limit sets -/

omit [NormedSpace ℝ X₁] [NormedSpace ℝ X₂] in
theorem mem_omegaLimit_of_subseq {x c : X₁ × X₂} {ψ : ℕ → ℕ}
    (hψ : Tendsto ψ atTop atTop) (hc : Tendsto (fun k => S^[ψ k] x) atTop (𝓝 c)) :
    c ∈ omegaLimit atTop (fun n : ℕ => S^[n]) {x} := by
  rw [mem_omegaLimit_singleton_iff_mapClusterPt]
  exact MapClusterPt.of_comp hψ hc.mapClusterPt

omit [NormedSpace ℝ X₁] [NormedSpace ℝ X₂] in
theorem exists_subseq_of_mem_omegaLimit {x c : X₁ × X₂}
    (hc : c ∈ omegaLimit atTop (fun n : ℕ => S^[n]) {x}) :
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ Tendsto (fun k => S^[ψ k] x) atTop (𝓝 c) := by
  rw [mem_omegaLimit_singleton_iff_mapClusterPt] at hc
  exact hc.tendsto_subseq

theorem omegaLimit_subset_C (hS : IsCompetitionSystem P₁ P₂ C₁ C₂ S xhat₁ xhat₂)
    {x : X₁ × X₂} (hx : x ∈ C₁ ×ˢ C₂) :
    omegaLimit atTop (fun n : ℕ => S^[n]) {x} ⊆ C₁ ×ˢ C₂ :=
  fun _ hc => (omegaLimit_subset_orderIntervalK hS x hx hc).1

omit [NormedSpace ℝ X₁] [NormedSpace ℝ X₂] in
theorem omegaLimit_subset_closure_range {x : X₁ × X₂} : omegaLimit atTop (fun n : ℕ => S^[n]) {x} ⊆
      closure (range fun n : ℕ => S^[n] x) := by
  intro c hc
  obtain ⟨ψ, -, hlim⟩ := exists_subseq_of_mem_omegaLimit (S := S) hc
  exact mem_closure_of_tendsto hlim (Eventually.of_forall fun k => mem_range_self _)

/-- `ω(x)` is forward invariant. -/
theorem map_mem_omegaLimit (hS : IsCompetitionSystem P₁ P₂ C₁ C₂ S xhat₁ xhat₂)
    {x c : X₁ × X₂} (hx : x ∈ C₁ ×ˢ C₂) (hc : c ∈ omegaLimit atTop (fun n : ℕ => S^[n]) {x}) :
    S c ∈ omegaLimit atTop (fun n : ℕ => S^[n]) {x} := by
  obtain ⟨ψ, hψ, hlim⟩ := exists_subseq_of_mem_omegaLimit hc
  have hcC := omegaLimit_subset_C hS hx hc
  have h1 : Tendsto (fun k => S (S^[ψ k] x)) atTop (𝓝 (S c)) :=
    ((hS.continuousOn c hcC).tendsto).comp (tendsto_nhdsWithin_iff.2
      ⟨hlim, Eventually.of_forall fun k => hS.mapsTo.iterate _ hx⟩)
  refine mem_omegaLimit_of_subseq (ψ := fun k => ψ k + 1)
    ((tendsto_add_atTop_nat 1).comp hψ.tendsto_atTop) ?_
  refine h1.congr fun k => ?_
  rw [Function.iterate_succ_apply']

theorem iterate_mem_omegaLimit (hS : IsCompetitionSystem P₁ P₂ C₁ C₂ S xhat₁ xhat₂)
    {x c : X₁ × X₂} (hx : x ∈ C₁ ×ˢ C₂) (hc : c ∈ omegaLimit atTop (fun n : ℕ => S^[n]) {x})
    (n : ℕ) : S^[n] c ∈ omegaLimit atTop (fun n : ℕ => S^[n]) {x} := by
  induction n with
  | zero => simpa using hc
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact map_mem_omegaLimit hS hx ih

/-- The limit of the orbit of a point of `ω(x)` lies in `ω(x)`. -/
theorem mem_omegaLimit_of_tendsto (hS : IsCompetitionSystem P₁ P₂ C₁ C₂ S xhat₁ xhat₂)
    {x c L : X₁ × X₂} (hx : x ∈ C₁ ×ˢ C₂) (hc : c ∈ omegaLimit atTop (fun n : ℕ => S^[n]) {x})
    (hL : Tendsto (fun n : ℕ => S^[n] c) atTop (𝓝 L)) :
    L ∈ omegaLimit atTop (fun n : ℕ => S^[n]) {x} :=
  (isClosed_omegaLimit atTop (fun n : ℕ => S^[n]) {x}).mem_of_tendsto hL
    (Eventually.of_forall fun n => iterate_mem_omegaLimit hS hx hc n)

/-- Every point of `ω(x)` has a preimage in `ω(x)` (orbits are precompact). -/
theorem exists_preimage_mem_omegaLimit (hS : IsCompetitionSystem P₁ P₂ C₁ C₂ S xhat₁ xhat₂)
    {x c : X₁ × X₂} (hx : x ∈ C₁ ×ˢ C₂) (hc : c ∈ omegaLimit atTop (fun n : ℕ => S^[n]) {x}) :
    ∃ b ∈ omegaLimit atTop (fun n : ℕ => S^[n]) {x}, S b = c := by
  obtain ⟨ψ, hψ, hlim⟩ := exists_subseq_of_mem_omegaLimit hc
  have hψ1 : ∀ k, k + 1 ≤ ψ (k + 1) := fun k => hψ.id_le (k + 1)
  obtain ⟨b, -, φ, hφ, hb⟩ := (isCompact_closure_range_iterate hS hx).tendsto_subseq
    (x := fun k => S^[ψ (k + 1) - 1] x) fun k => subset_closure (mem_range_self _)
  have hidx : Tendsto (fun k => ψ (φ k + 1) - 1) atTop atTop := by
    refine tendsto_atTop_mono (fun k => ?_) hφ.tendsto_atTop
    have := hψ1 (φ k)
    omega
  have hbω : b ∈ omegaLimit atTop (fun n : ℕ => S^[n]) {x} :=
    mem_omegaLimit_of_subseq hidx hb
  refine ⟨b, hbω, ?_⟩
  have hbC := omegaLimit_subset_C hS hx hbω
  have h1 : Tendsto (fun k => S (S^[ψ (φ k + 1) - 1] x)) atTop (𝓝 (S b)) :=
    ((hS.continuousOn b hbC).tendsto).comp (tendsto_nhdsWithin_iff.2
      ⟨hb, Eventually.of_forall fun k => hS.mapsTo.iterate _ hx⟩)
  have h2 : Tendsto (fun k => S (S^[ψ (φ k + 1) - 1] x)) atTop (𝓝 c) := by
    have hsub : Tendsto (fun k => φ k + 1) atTop atTop :=
      (tendsto_add_atTop_nat 1).comp hφ.tendsto_atTop
    refine (hlim.comp hsub).congr fun k => ?_
    have := hψ1 (φ k)
    simp only [Function.comp_apply]
    rw [← Function.iterate_succ_apply' S]
    congr 1
    omega
  exact tendsto_nhds_unique h1 h2

/-- If `ω(x) ⊆ {L}`, then `Sⁿ(x) → L` (orbits are precompact). -/
theorem tendsto_of_omegaLimit_subset (hS : IsCompetitionSystem P₁ P₂ C₁ C₂ S xhat₁ xhat₂)
    {x L : X₁ × X₂} (hx : x ∈ C₁ ×ˢ C₂)
    (h : ∀ c ∈ omegaLimit atTop (fun n : ℕ => S^[n]) {x}, c = L) :
    Tendsto (fun n : ℕ => S^[n] x) atTop (𝓝 L) :=
  AppC.tendsto_of_isCompact_of_unique (isCompact_closure_range_iterate hS hx)
    (fun n => subset_closure (mem_range_self n)) L
    fun _ hψ w hw => h w (mem_omegaLimit_of_subseq hψ hw)

/-! ### Step 3 of the proof of Theorem E.1.7 -/

omit [NormedSpace ℝ X₁] [NormedSpace ℝ X₂] in
/-- Shifting an orbit. -/
theorem tendsto_of_tendsto_iterate {x L : X₁ × X₂} (m : ℕ)
    (h : Tendsto (fun n : ℕ => S^[n] (S^[m] x)) atTop (𝓝 L)) :
    Tendsto (fun n : ℕ => S^[n] x) atTop (𝓝 L) := by
  refine (tendsto_add_atTop_iff_nat m).1 (h.congr fun n => ?_)
  rw [Function.iterate_add_apply]

/-- Under alternative 1, `E₁` attracts the points of `C` near it. -/
theorem eventually_tendsto_E₁ (hS : IsCompetitionSystem P₁ P₂ C₁ C₂ S xhat₁ xhat₂)
    (hA : ∀ p ∈ orderIntervalK P₁ P₂ C₁ C₂ (0, xhat₂) (xhat₁, 0), p.1 ≠ 0 → p.2 ≠ 0 →
      Tendsto (fun n : ℕ => S^[n] p) atTop (𝓝 (xhat₁, 0))) :
    ∀ᶠ y in 𝓝 ((xhat₁, (0 : X₂)) : X₁ × X₂), y ∈ C₁ ×ˢ C₂ →
      Tendsto (fun n : ℕ => S^[n] y) atTop (𝓝 (xhat₁, 0)) := by
  have hK := isCone_K hS
  set p : X₁ × X₂ := ((1 / 2 : ℝ) • xhat₁, (1 / 2 : ℝ) • xhat₂) with hpdef
  have hhalf : (0 : ℝ) < 1 / 2 := by norm_num
  have hint₁ : xhat₁ ∈ interior P₁ := interior_mono hS.C₁_subset hS.h3_mem₁
  have hint₂ : xhat₂ ∈ interior P₂ := interior_mono hS.C₂_subset hS.h3_mem₂
  have hp₁ : (1 / 2 : ℝ) • xhat₁ ∈ interior P₁ := AppC.smul_mem_interior hS.solid_P₁.1 hhalf hint₁
  have hp₂ : (1 / 2 : ℝ) • xhat₂ ∈ interior P₂ := AppC.smul_mem_interior hS.solid_P₂.1 hhalf hint₂
  have hpC : p ∈ C₁ ×ˢ C₂ :=
    ⟨AppC.smul_mem hS.solid_C₁.1 hhalf.le (interior_subset hS.h3_mem₁),
      AppC.smul_mem hS.solid_C₂.1 hhalf.le (interior_subset hS.h3_mem₂)⟩
  have hpI : p ∈ orderIntervalK P₁ P₂ C₁ C₂ (0, xhat₂) (xhat₁, 0) := by
    rw [mem_I_iff]
    have hx₁ : xhat₁ - (1 / 2 : ℝ) • xhat₁ = (1 / 2 : ℝ) • xhat₁ := by module
    have hx₂ : xhat₂ - (1 / 2 : ℝ) • xhat₂ = (1 / 2 : ℝ) • xhat₂ := by module
    refine ⟨hpC, ⟨interior_subset hp₁, ?_⟩, ⟨?_, interior_subset hp₂⟩⟩
    · rw [hpdef, hx₂]; exact interior_subset hp₂
    · rw [hpdef, hx₁]; exact interior_subset hp₁
  have hp0 : p.1 ≠ 0 ∧ p.2 ≠ 0 :=
    ⟨smul_ne_zero (by norm_num) (xhat₁_ne_zero hS), smul_ne_zero (by norm_num) (xhat₂_ne_zero hS)⟩
  have hlimp := hA p hpI hp0.1 hp0.2
  have hev₁ : ∀ᶠ y in 𝓝 ((xhat₁, (0 : X₂)) : X₁ × X₂),
      y.1 - (1 / 2 : ℝ) • xhat₁ ∈ interior P₁ := by
    refine ((continuous_fst.sub continuous_const).continuousAt).eventually_mem
      (isOpen_interior.mem_nhds ?_)
    have hx₁ : xhat₁ - (1 / 2 : ℝ) • xhat₁ = (1 / 2 : ℝ) • xhat₁ := by module
    change xhat₁ - (1 / 2 : ℝ) • xhat₁ ∈ interior P₁
    rw [hx₁]
    exact hp₁
  have hev₂ : ∀ᶠ y in 𝓝 ((xhat₁, (0 : X₂)) : X₁ × X₂),
      (1 / 2 : ℝ) • xhat₂ - y.2 ∈ interior P₂ := by
    refine ((continuous_const.sub continuous_snd).continuousAt).eventually_mem
      (isOpen_interior.mem_nhds ?_)
    simpa using hp₂
  have hev₃ : ∀ᶠ y in 𝓝 ((xhat₁, (0 : X₂)) : X₁ × X₂), y.1 ≠ 0 :=
    continuous_fst.continuousAt.eventually_ne (xhat₁_ne_zero hS)
  filter_upwards [hev₁, hev₂, hev₃] with y h₁ h₂ h₃ hy
  have hyp : y - p ∈ P₁ ×ˢ (-P₂) := by
    rw [sub_mem_K_iff]
    exact ⟨interior_subset h₁, interior_subset h₂⟩
  have hy0 : (y.1, (0 : X₂)) ∈ C₁ ×ˢ C₂ := ⟨hy.1, AppC.zero_mem hS.solid_C₂.1⟩
  have hyb : (y.1, (0 : X₂)) - y ∈ P₁ ×ˢ (-P₂) := by
    rw [sub_mem_K_iff]
    exact ⟨by simpa using AppC.zero_mem hS.solid_P₁.1, by simpa using hS.C₂_subset hy.2⟩
  exact tendsto_of_sub_mem_of_sub_mem hK (isCompact_closure_range_iterate hS hy) hlimp
    (hS.h3_tendsto₁ y.1 ⟨hy.1, h₃⟩) (fun n => iterate_sub_mem_of_sub_mem hS hpC hy hyp n)
    (fun n => iterate_sub_mem_of_sub_mem hS hy hy0 hyb n)

/-- Points of `C` near `E₀` lie in `I`. -/
theorem eventually_mem_I (hS : IsCompetitionSystem P₁ P₂ C₁ C₂ S xhat₁ xhat₂) :
    ∀ᶠ y in 𝓝 (0 : X₁ × X₂), y ∈ C₁ ×ˢ C₂ →
      y ∈ orderIntervalK P₁ P₂ C₁ C₂ (0, xhat₂) (xhat₁, 0) := by
  have hint₁ : xhat₁ ∈ interior P₁ := interior_mono hS.C₁_subset hS.h3_mem₁
  have hint₂ : xhat₂ ∈ interior P₂ := interior_mono hS.C₂_subset hS.h3_mem₂
  have hev₁ : ∀ᶠ y in 𝓝 (0 : X₁ × X₂), xhat₁ - y.1 ∈ interior P₁ :=
    ((continuous_const.sub continuous_fst).continuousAt).eventually_mem
      (isOpen_interior.mem_nhds (by simpa using hint₁))
  have hev₂ : ∀ᶠ y in 𝓝 (0 : X₁ × X₂), xhat₂ - y.2 ∈ interior P₂ :=
    ((continuous_const.sub continuous_snd).continuousAt).eventually_mem
      (isOpen_interior.mem_nhds (by simpa using hint₂))
  filter_upwards [hev₁, hev₂] with y h₁ h₂ hy
  rw [mem_I_iff]
  exact ⟨hy, ⟨hS.C₁_subset hy.1, interior_subset h₂⟩, ⟨interior_subset h₁, hS.C₂_subset hy.2⟩⟩

/-- **Collapse of an omega limit set on the second axis.** If every point of `ω(x)` lies on
`{0} × (C₂ \ {0})`, then `ω(x) ⊆ {E₂}`. -/
theorem omegaLimit_eq_E₂ (hS : IsCompetitionSystem P₁ P₂ C₁ C₂ S xhat₁ xhat₂)
    {x : X₁ × X₂} (hx : x ∈ C₁ ×ˢ C₂)
    (hax : ∀ c ∈ omegaLimit atTop (fun n : ℕ => S^[n]) {x}, c.1 = 0 ∧ c.2 ≠ 0) :
    ∀ c ∈ omegaLimit atTop (fun n : ℕ => S^[n]) {x}, c = ((0 : X₁), xhat₂) := by
  have hK := isCone_K hS
  set Ω := omegaLimit atTop (fun n : ℕ => S^[n]) {x} with hΩ
  intro c hc
  -- a backward orbit of `c` in `Ω`
  have hpre : ∀ d : Ω, ∃ e : Ω, S e = d := fun d => by
    obtain ⟨e, he, hSe⟩ := exists_preimage_mem_omegaLimit hS hx d.2
    exact ⟨⟨e, he⟩, hSe⟩
  choose g hg using hpre
  set b : ℕ → X₁ × X₂ := fun n => ((g^[n] ⟨c, hc⟩ : Ω) : X₁ × X₂) with hbdef
  have hbΩ : ∀ n, b n ∈ Ω := fun n => (g^[n] ⟨c, hc⟩).2
  have hbS : ∀ n, S (b (n + 1)) = b n := fun n => by
    simp only [hbdef, Function.iterate_succ_apply']
    exact hg _
  have hbc : ∀ n, S^[n] (b n) = c := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply, hbS, ih]
  have hbC : ∀ n, b n ∈ C₁ ×ˢ C₂ := fun n => omegaLimit_subset_C hS hx (hbΩ n)
  -- its cluster set
  set L := {l | MapClusterPt l atTop b} with hLdef
  have hLclosed : IsClosed L := isClosed_setOfPred_clusterPt
  have hLΩ : L ⊆ Ω := fun l hl => by
    obtain ⟨φ, -, hφl⟩ := (show MapClusterPt l atTop b from hl).tendsto_subseq
    exact (isClosed_omegaLimit atTop (fun n : ℕ => S^[n]) {x}).mem_of_tendsto hφl
      (Eventually.of_forall fun k => hbΩ _)
  have hLS : ∀ l ∈ L, S l ∈ L := fun l hl => by
    obtain ⟨φ, hφ, hφl⟩ := (show MapClusterPt l atTop b from hl).tendsto_subseq
    have hlC := omegaLimit_subset_C hS hx (hLΩ hl)
    have hφ1 : ∀ k, 1 ≤ φ (k + 1) := fun k => (Nat.le_add_left 1 k).trans (hφ.id_le (k + 1))
    have h1 : Tendsto (fun k => b (φ (k + 1))) atTop (𝓝 l) :=
      hφl.comp (tendsto_add_atTop_nat 1)
    have h2 : Tendsto (fun k => S (b (φ (k + 1)))) atTop (𝓝 (S l)) :=
      ((hS.continuousOn l hlC).tendsto).comp (tendsto_nhdsWithin_iff.2
        ⟨h1, Eventually.of_forall fun k => hbC _⟩)
    have hidx : Tendsto (fun k => φ (k + 1) - 1) atTop atTop := by
      refine tendsto_atTop_mono (fun k => ?_) tendsto_id
      have := hφ.id_le (k + 1)
      simp only [id] at this ⊢
      omega
    refine MapClusterPt.of_comp hidx (Tendsto.mapClusterPt (h2.congr fun k => ?_))
    have := hφ1 k
    simp only [Function.comp_apply]
    obtain ⟨m, hm⟩ : ∃ m, φ (k + 1) = m + 1 := ⟨φ (k + 1) - 1, by omega⟩
    rw [hm, hbS, Nat.add_sub_cancel]
  -- `E₂ ∈ L`
  obtain ⟨l₀, -, φ₀, hφ₀, hl₀⟩ := (isCompact_closure_range_iterate hS hx).tendsto_subseq
    (x := b) fun n => omegaLimit_subset_closure_range (hbΩ n)
  have hl₀L : l₀ ∈ L := MapClusterPt.of_comp hφ₀.tendsto_atTop hl₀.mapClusterPt
  have hE₂L : ((0 : X₁), xhat₂) ∈ L := by
    obtain ⟨h1, h2⟩ := hax l₀ (hLΩ hl₀L)
    have hl₀eq : ((0 : X₁), l₀.2) = l₀ := Prod.ext h1.symm rfl
    have hC₂ : l₀.2 ∈ C₂ := (omegaLimit_subset_C hS hx (hLΩ hl₀L)).2
    have hlim := hS.h3_tendsto₂ l₀.2 ⟨hC₂, h2⟩
    rw [hl₀eq] at hlim
    have hit : ∀ n, S^[n] l₀ ∈ L := fun n => by
      induction n with
      | zero => exact hl₀L
      | succ n ih => rw [Function.iterate_succ_apply']; exact hLS _ ih
    exact hLclosed.mem_of_tendsto hlim (Eventually.of_forall hit)
  -- comparison with `q = (0, x̂₂/2)`
  have hhalf : (0 : ℝ) < 1 / 2 := by norm_num
  have hint₂ : xhat₂ ∈ interior P₂ := interior_mono hS.C₂_subset hS.h3_mem₂
  have hq₂ : (1 / 2 : ℝ) • xhat₂ ∈ interior P₂ := AppC.smul_mem_interior hS.solid_P₂.1 hhalf hint₂
  set q : X₁ × X₂ := ((0 : X₁), (1 / 2 : ℝ) • xhat₂) with hqdef
  have hqC : q ∈ C₁ ×ˢ C₂ :=
    ⟨AppC.zero_mem hS.solid_C₁.1, AppC.smul_mem hS.solid_C₂.1 hhalf.le
      (interior_subset hS.h3_mem₂)⟩
  have hqlim : Tendsto (fun n : ℕ => S^[n] q) atTop (𝓝 ((0 : X₁), xhat₂)) :=
    hS.h3_tendsto₂ _ ⟨hqC.2, smul_ne_zero (by norm_num) (xhat₂_ne_zero hS)⟩
  have hev : ∀ᶠ y in 𝓝 ((0 : X₁), xhat₂), y.2 - (1 / 2 : ℝ) • xhat₂ ∈ interior P₂ := by
    refine ((continuous_snd.sub continuous_const).continuousAt).eventually_mem
      (isOpen_interior.mem_nhds ?_)
    have h : xhat₂ - (1 / 2 : ℝ) • xhat₂ = (1 / 2 : ℝ) • xhat₂ := by module
    change xhat₂ - (1 / 2 : ℝ) • xhat₂ ∈ interior P₂
    rw [h]
    exact hq₂
  have hfreq : ∃ᶠ n in atTop, S^[n] q - c ∈ P₁ ×ˢ (-P₂) := by
    refine ((show MapClusterPt _ atTop b from hE₂L).frequently hev).mono fun n hn => ?_
    have hbq : q - b n ∈ P₁ ×ˢ (-P₂) := by
      rw [sub_mem_K_iff]
      refine ⟨?_, interior_subset hn⟩
      rw [(hax _ (hbΩ n)).1, hqdef, sub_zero]
      exact AppC.zero_mem hS.solid_P₁.1
    have := iterate_sub_mem_of_sub_mem hS (hbC n) hqC hbq n
    rwa [hbc] at this
  have hE₂c : ((0 : X₁), xhat₂) - c ∈ P₁ ×ˢ (-P₂) :=
    (AppC.isClosed hK).mem_of_frequently_of_tendsto hfreq (hqlim.sub tendsto_const_nhds)
  have hcE₂ : c - ((0 : X₁), xhat₂) ∈ P₁ ×ˢ (-P₂) :=
    (omegaLimit_subset_orderIntervalK hS x hx hc).2.1
  exact (sub_eq_zero.1 (AppC.eq_zero_of_neg_mem hK hcE₂ (by rwa [neg_sub]))).trans rfl

/-- **Step 3 under alternative 1**: if `Sⁿ(p) → E₁` for every `p ∈ I` with `p_i ≠ 0`, then
every `x ∈ C` with `x_i ≠ 0` satisfies `Sⁿ(x) → E₁` or `Sⁿ(x) → E₂`. -/
theorem tendsto_of_alternative₁ (hS : IsCompetitionSystem P₁ P₂ C₁ C₂ S xhat₁ xhat₂)
    (hA : ∀ p ∈ orderIntervalK P₁ P₂ C₁ C₂ (0, xhat₂) (xhat₁, 0), p.1 ≠ 0 → p.2 ≠ 0 →
      Tendsto (fun n : ℕ => S^[n] p) atTop (𝓝 (xhat₁, 0)))
    {x : X₁ × X₂} (hx : x ∈ C₁ ×ˢ C₂) (hx1 : x.1 ≠ 0) (hx2 : x.2 ≠ 0) :
    Tendsto (fun n : ℕ => S^[n] x) atTop (𝓝 (xhat₁, 0)) ∨
      Tendsto (fun n : ℕ => S^[n] x) atTop (𝓝 (0, xhat₂)) := by
  set Ω := omegaLimit atTop (fun n : ℕ => S^[n]) {x} with hΩ
  -- `E₁ ∈ ω(x)`
  by_cases hE₁ : (xhat₁, (0 : X₂)) ∈ Ω
  · rw [hΩ, mem_omegaLimit_singleton_iff_mapClusterPt] at hE₁
    obtain ⟨m, hm⟩ := (hE₁.frequently (eventually_tendsto_E₁ hS hA)).exists
    exact Or.inl (tendsto_of_tendsto_iterate m (hm (hS.mapsTo.iterate m hx)))
  -- case (i): the orbit meets `I`
  by_cases hI : ∃ m, S^[m] x ∈ orderIntervalK P₁ P₂ C₁ C₂ (0, xhat₂) (xhat₁, 0)
  · obtain ⟨m, hm⟩ := hI
    obtain ⟨h1, h2⟩ := iterate_ne_zero hS hx hx1 hx2 m
    exact Or.inl (tendsto_of_tendsto_iterate m (hA _ hm h1 h2))
  push Not at hI
  -- the omega limit set lies on `{0} × (C₂ \ {0})`
  have hax : ∀ c ∈ Ω, c.1 = 0 ∧ c.2 ≠ 0 := by
    intro c hc
    have hcI := omegaLimit_subset_orderIntervalK hS x hx hc
    have hc0 : c ≠ 0 := by
      rintro rfl
      rw [hΩ, mem_omegaLimit_singleton_iff_mapClusterPt] at hc
      obtain ⟨m, hm⟩ := (hc.frequently (eventually_mem_I hS)).exists
      exact hI m (hm (hS.mapsTo.iterate m hx))
    have h1 : c.1 = 0 := by
      by_contra h1
      refine hE₁ (mem_omegaLimit_of_tendsto hS hx hc ?_)
      by_cases h2 : c.2 = 0
      · have hceq : (c.1, (0 : X₂)) = c := Prod.ext rfl h2.symm
        have := hS.h3_tendsto₁ c.1 ⟨hcI.1.1, h1⟩
        rwa [hceq] at this
      · exact hA c hcI h1 h2
    exact ⟨h1, fun h2 => hc0 (Prod.ext h1 h2)⟩
  exact Or.inr (tendsto_of_omegaLimit_subset hS hx (omegaLimit_eq_E₂ hS hx hax))

/-! ### Alternative 2 by exchanging the species -/

omit [NormedAddCommGroup X₁] [NormedAddCommGroup X₂] [NormedSpace ℝ X₁] [NormedSpace ℝ X₂] in
theorem iterate_swap_conj' (n : ℕ) (z : X₂ × X₁) :
    (Prod.swap ∘ S ∘ Prod.swap)^[n] z = (S^[n] z.swap).swap := by
  induction n generalizing z with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, ih]
    simp

/-- The interval `I` of the conjugate system is the image of `I` under the swap. -/
theorem swap_mem_I {z : X₂ × X₁}
    (hz : z ∈ orderIntervalK P₂ P₁ C₂ C₁ (0, xhat₁) (xhat₂, 0)) :
    z.swap ∈ orderIntervalK P₁ P₂ C₁ C₂ (0, xhat₂) (xhat₁, 0) := by
  rw [mem_I_iff] at hz ⊢
  obtain ⟨⟨h1, h2⟩, ⟨h3, h4⟩, ⟨h5, h6⟩⟩ := hz
  exact ⟨⟨h2, h1⟩, ⟨h6, h5⟩, ⟨h4, h3⟩⟩

/-- **Step 3 under alternative 2**: if `Sⁿ(p) → E₂` for every `p ∈ I` with `p_i ≠ 0`, then
every `x ∈ C` with `x_i ≠ 0` satisfies `Sⁿ(x) → E₁` or `Sⁿ(x) → E₂`. -/
theorem tendsto_of_alternative₂ (hS : IsCompetitionSystem P₁ P₂ C₁ C₂ S xhat₁ xhat₂)
    (hA : ∀ p ∈ orderIntervalK P₁ P₂ C₁ C₂ (0, xhat₂) (xhat₁, 0), p.1 ≠ 0 → p.2 ≠ 0 →
      Tendsto (fun n : ℕ => S^[n] p) atTop (𝓝 (0, xhat₂)))
    {x : X₁ × X₂} (hx : x ∈ C₁ ×ˢ C₂) (hx1 : x.1 ≠ 0) (hx2 : x.2 ≠ 0) :
    Tendsto (fun n : ℕ => S^[n] x) atTop (𝓝 (xhat₁, 0)) ∨
      Tendsto (fun n : ℕ => S^[n] x) atTop (𝓝 (0, xhat₂)) := by
  have hT := isCompetitionSystem_swap hS
  have hswap : ∀ {a : X₁ × X₂} {u : ℕ → X₁ × X₂}, Tendsto (fun n => (u n).swap) atTop
      (𝓝 a.swap) → Tendsto u atTop (𝓝 a) := fun {a} {u} h => by
    have := (continuous_swap.tendsto a.swap).comp h
    simpa only [Function.comp_def, Prod.swap_swap] using this
  have hAT : ∀ p ∈ orderIntervalK P₂ P₁ C₂ C₁ (0, xhat₁) (xhat₂, 0), p.1 ≠ 0 → p.2 ≠ 0 →
      Tendsto (fun n : ℕ => (Prod.swap ∘ S ∘ Prod.swap)^[n] p) atTop (𝓝 (xhat₂, 0)) := by
    intro p hp h1 h2
    simp only [iterate_swap_conj']
    have := (continuous_swap.tendsto _).comp (hA p.swap (swap_mem_I hp) h2 h1)
    simpa only [Function.comp_def, Prod.swap_prod_mk] using this
  rcases tendsto_of_alternative₁ hT hAT (x := x.swap) ⟨hx.2, hx.1⟩ hx2 hx1 with h | h
  · simp only [iterate_swap_conj', Prod.swap_swap] at h
    exact Or.inr (hswap (a := ((0 : X₁), xhat₂)) (by simpa using h))
  · simp only [iterate_swap_conj', Prod.swap_swap] at h
    exact Or.inl (hswap (a := (xhat₁, (0 : X₂))) (by simpa using h))

end ReactionDiffusionLib.LamLou.AppE.ThmE17

end
