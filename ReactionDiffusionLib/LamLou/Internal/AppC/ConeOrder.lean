/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Order.Filter.AtTopBot.CountablyGenerated
public import Mathlib.Topology.Sequences
public import ReactionDiffusionLib.LamLou.AppB.IsCone

/-!
# Order facts for cones (support for Lam–Lou, Appendix C)

Elementary facts about the order `x ≤_K y ⟺ y − x ∈ K` given by a cone `K` in the sense of
Lam–Lou, Definition B.2.1(1): closure under sums and nonnegative multiples, interaction with
`Int K`, and convergence of monotone sequences whose range is precompact (cf. Problem C.3.1).
No normality of `K` is used: convergence always comes from precompactness.

## Main results

* `ReactionDiffusionLib.LamLou.AppC.tendsto_of_isCompact_of_unique`
* `ReactionDiffusionLib.LamLou.AppC.exists_tendsto_of_antitone`
* `ReactionDiffusionLib.LamLou.AppC.exists_tendsto_of_monotone`

## References

* K.-Y. Lam and Y. Lou, *Introduction to Reaction-Diffusion Equations*, Springer 2022,
  Definition B.2.1 and Problem C.3.1.
-/

public section

namespace ReactionDiffusionLib.LamLou.AppC

open Set Filter Topology Pointwise

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {K : Set X}

theorem isClosed (hK : IsCone K) : IsClosed K := hK.1.1

theorem smul_mem (hK : IsCone K) {μ : ℝ} (hμ : 0 ≤ μ) {x : X} (hx : x ∈ K) : μ • x ∈ K :=
  hK.2.1 μ hμ (smul_mem_smul_set hx)

theorem zero_mem (hK : IsCone K) : (0 : X) ∈ K := by
  have h : (0 : X) ∈ K ∩ -K := by rw [hK.2.2]; rfl
  exact h.1

theorem add_mem (hK : IsCone K) {x y : X} (hx : x ∈ K) (hy : y ∈ K) : x + y ∈ K := by
  have h := hK.1.2 hx hy (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num)
  have h2 := smul_mem hK (by norm_num : (0 : ℝ) ≤ 2) h
  convert h2 using 1
  rw [smul_add, smul_smul, smul_smul]
  norm_num

theorem eq_zero_of_neg_mem (hK : IsCone K) {x : X} (hx : x ∈ K) (hnx : -x ∈ K) : x = 0 := by
  have h : x ∈ K ∩ -K := ⟨hx, by simpa using hnx⟩
  rw [hK.2.2] at h
  exact h

/-- Transitivity of `≤_K`. -/
theorem sub_mem_trans (hK : IsCone K) {x y z : X} (hxy : y - x ∈ K) (hyz : z - y ∈ K) :
    z - x ∈ K := by
  have := add_mem hK hyz hxy
  simpa using this

/-- Antisymmetry of `≤_K`. -/
theorem eq_of_sub_mem_of_sub_mem (hK : IsCone K) {x y : X} (hxy : y - x ∈ K)
    (hyx : x - y ∈ K) : x = y := by
  have h := eq_zero_of_neg_mem hK hxy (by simpa using hyx)
  exact (sub_eq_zero.mp h).symm

theorem sub_smul_mem (hK : IsCone K) {μ : ℝ} (hμ : 0 ≤ μ) {x y : X} (h : y - x ∈ K) :
    μ • y - μ • x ∈ K := by
  rw [← smul_sub]; exact smul_mem hK hμ h

theorem add_mem_diff_zero (hK : IsCone K) {x y : X} (hx : x ∈ K) (hy : y ∈ K \ {0}) :
    x + y ∈ K \ {0} := by
  refine ⟨add_mem hK hx hy.1, fun h0 => hy.2 ?_⟩
  have h0' : x + y = 0 := h0
  have hyx : y = -x := eq_neg_of_add_eq_zero_right h0'
  apply eq_zero_of_neg_mem hK hy.1
  rw [hyx, neg_neg]; exact hx

theorem add_mem_interior (hK : IsCone K) {x y : X} (hx : x ∈ K) (hy : y ∈ interior K) :
    x + y ∈ interior K := by
  have hopen : IsOpen ((fun z => x + z) '' interior K) :=
    (Homeomorph.addLeft x).isOpenMap _ isOpen_interior
  have hsub : (fun z => x + z) '' interior K ⊆ K := by
    rintro _ ⟨z, hz, rfl⟩
    exact add_mem hK hx (interior_subset hz)
  exact interior_maximal hsub hopen ⟨y, hy, rfl⟩

theorem smul_mem_interior (hK : IsCone K) {c : ℝ} (hc : 0 < c) {x : X} (hx : x ∈ interior K) :
    c • x ∈ interior K := by
  have hopen : IsOpen ((fun z => c • z) '' interior K) :=
    (Homeomorph.smulOfNeZero c hc.ne').isOpenMap _ isOpen_interior
  have hsub : (fun z => c • z) '' interior K ⊆ K := by
    rintro _ ⟨z, hz, rfl⟩
    exact smul_mem hK hc.le (interior_subset hz)
  exact interior_maximal hsub hopen ⟨x, hx, rfl⟩

theorem mem_of_mem_closure (hK : IsCone K) {x : X} (hx : x ∈ closure K) : x ∈ K :=
  (isClosed hK).closure_subset hx

/-- An interior point absorbs any direction: `x − t y ∈ K` for all small `t ≥ 0`. -/
theorem exists_sub_smul_mem_of_mem_interior {x : X} (hx : x ∈ interior K) (y : X) :
    ∃ s > 0, ∀ t : ℝ, 0 ≤ t → t ≤ s → x - t • y ∈ K := by
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hx)
  refine ⟨ε / (‖y‖ + 1), by positivity, fun t ht hts => hball ?_⟩
  rw [Metric.mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul,
    Real.norm_of_nonneg ht]
  have h1 : t * ‖y‖ ≤ ε / (‖y‖ + 1) * ‖y‖ := mul_le_mul_of_nonneg_right hts (norm_nonneg y)
  have h2 : ε / (‖y‖ + 1) * ‖y‖ < ε := by
    rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
    nlinarith [norm_nonneg y]
  linarith

/-- An interior point dominates any vector up to a multiple: `T x − y ∈ K` for all large `T`. -/
theorem exists_smul_sub_mem_of_mem_interior (hK : IsCone K) {x : X} (hx : x ∈ interior K)
    (y : X) : ∃ T > 0, ∀ T' : ℝ, T ≤ T' → T' • x - y ∈ K := by
  obtain ⟨s, hs, h⟩ := exists_sub_smul_mem_of_mem_interior hx y
  refine ⟨s⁻¹, inv_pos.mpr hs, fun T' hT' => ?_⟩
  have h1 : s⁻¹ • x - y ∈ K := by
    have := smul_mem hK (inv_nonneg.mpr hs.le) (h s hs.le le_rfl)
    rwa [smul_sub, smul_smul, inv_mul_cancel₀ hs.ne', one_smul] at this
  have h2 : (T' - s⁻¹) • x ∈ K :=
    smul_mem hK (sub_nonneg.mpr hT') (interior_subset hx)
  have := add_mem hK h2 h1
  convert this using 1
  rw [sub_smul]; abel

omit [NormedSpace ℝ X] in
/-- If every subsequential limit of `u` equals `y` and `u` stays in a compact set, then
`u → y`. -/
theorem tendsto_of_isCompact_of_unique {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
    {u : ι → X} {s : Set X} (hs : IsCompact s) (hu : ∀ i, u i ∈ s) (y : X)
    (h : ∀ ψ : ℕ → ι, Tendsto ψ atTop l → ∀ w, Tendsto (u ∘ ψ) atTop (𝓝 w) → w = y) :
    Tendsto u l (𝓝 y) := by
  refine tendsto_of_subseq_tendsto fun ns hns => ?_
  obtain ⟨a, -, φ, hφ, hlim⟩ := hs.tendsto_subseq fun n => hu (ns n)
  have hay := h (ns ∘ φ) (hns.comp hφ.tendsto_atTop) a hlim
  subst hay
  exact ⟨φ, hlim⟩

/-- Closedness of `K` passes order bounds to limits: if `u n → z`, `v n → w` and
`v n − u n ∈ K` frequently along a sequence, then `w − z ∈ K`. -/
theorem sub_mem_of_tendsto (hK : IsCone K) {u v : ℕ → X} {z w : X}
    (hu : Tendsto u atTop (𝓝 z)) (hv : Tendsto v atTop (𝓝 w)) (h : ∀ n, v n - u n ∈ K) :
    w - z ∈ K :=
  (isClosed hK).mem_of_tendsto (hv.sub hu) (Eventually.of_forall h)

/-- A decreasing sequence (for `≤_K`) whose range is precompact converges, and its limit is a
lower bound (cf. Lam–Lou, Problem C.3.1). -/
theorem exists_tendsto_of_antitone (hK : IsCone K) {u : ℕ → X}
    (hdec : ∀ n, u n - u (n + 1) ∈ K) (hc : IsCompact (closure (range u))) :
    ∃ z, Tendsto u atTop (𝓝 z) ∧ ∀ n, u n - z ∈ K := by
  have hle : ∀ n m, n ≤ m → u n - u m ∈ K := by
    intro n m hnm
    induction m, hnm using Nat.le_induction with
    | base => simpa using zero_mem hK
    | succ m _ ih => exact sub_mem_trans hK (hdec m) ih
  have hmem : ∀ n, u n ∈ closure (range u) := fun n => subset_closure (mem_range_self n)
  -- every subsequential limit is a lower bound
  have hlow : ∀ ψ : ℕ → ℕ, Tendsto ψ atTop atTop → ∀ w, Tendsto (u ∘ ψ) atTop (𝓝 w) →
      ∀ n, u n - w ∈ K := by
    intro ψ hψ w hw n
    have hev : ∀ᶠ k in atTop, u n - (u ∘ ψ) k ∈ K :=
      (hψ.eventually_ge_atTop n).mono fun k hk => hle n (ψ k) hk
    exact (isClosed hK).mem_of_tendsto (tendsto_const_nhds.sub hw) hev
  obtain ⟨z, -, φ, hφ, hlim⟩ := hc.tendsto_subseq hmem
  have hzlow := hlow φ hφ.tendsto_atTop z hlim
  refine ⟨z, tendsto_of_isCompact_of_unique hc hmem z fun ψ hψ w hw => ?_, hzlow⟩
  have hwlow := hlow ψ hψ w hw
  have h1 : z - w ∈ K := (isClosed hK).mem_of_tendsto (hlim.sub tendsto_const_nhds)
    (Eventually.of_forall fun k => hwlow (φ k))
  have h2 : w - z ∈ K := (isClosed hK).mem_of_tendsto (hw.sub tendsto_const_nhds)
    (Eventually.of_forall fun k => hzlow (ψ k))
  exact eq_of_sub_mem_of_sub_mem hK h1 h2

/-- An increasing sequence (for `≤_K`) whose range is precompact converges, and its limit is an
upper bound (cf. Lam–Lou, Problem C.3.1). -/
theorem exists_tendsto_of_monotone (hK : IsCone K) {u : ℕ → X}
    (hinc : ∀ n, u (n + 1) - u n ∈ K) (hc : IsCompact (closure (range u))) :
    ∃ z, Tendsto u atTop (𝓝 z) ∧ ∀ n, z - u n ∈ K := by
  have hc' : IsCompact (closure (range fun n => -u n)) := by
    have : range (fun n => -u n) = (fun x : X => -x) '' range u := by
      rw [← range_comp]; rfl
    rw [this]
    refine (hc.image continuous_neg).of_isClosed_subset isClosed_closure ?_
    exact closure_minimal (image_mono subset_closure)
      (hc.image continuous_neg).isClosed
  obtain ⟨z, hz, hlow⟩ := exists_tendsto_of_antitone hK (u := fun n => -u n)
    (fun n => by simpa [sub_eq_add_neg, add_comm] using hinc n) hc'
  refine ⟨-z, by simpa using hz.neg, fun n => ?_⟩
  simpa [sub_eq_add_neg, add_comm] using hlow n

end ReactionDiffusionLib.LamLou.AppC

end
