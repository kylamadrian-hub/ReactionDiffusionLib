/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.Foundations.HeatKernelDuhamel.SystemSecondDerivLipschitz

/-!
# Diagonal Arzelà–Ascoli for translates

* `diag_subseq`: a double sequence `x k i`, bounded in `k` for each `i`, has a subsequence in `k`
  converging for every `i` (Cantor diagonal through compactness of a product of intervals);
* `translates_converge`: for a bounded, uniformly continuous `f : ℝ² → (κ → ℝ)` (`κ` finite) and
  any shifts `s n`, the translates `f(· + s n)` have a subsequence converging uniformly on every
  box `[−(j+1), j+1]²`.
-/

public section

namespace ReactionDiffusionLib.Heat

open Set Filter Topology

/-- The boxes `[−(j+1), j+1]²` exhausting `ℝ²`. -/
@[expose] def box (j : ℕ) : Set (ℝ × ℝ) :=
  Icc (-((j : ℝ) + 1)) ((j : ℝ) + 1) ×ˢ Icc (-((j : ℝ) + 1)) ((j : ℝ) + 1)

theorem isCompact_box (j : ℕ) : IsCompact (box j) := isCompact_Icc.prod isCompact_Icc

theorem box_mem_nhds (q : ℝ × ℝ) : ∃ j, box j ∈ 𝓝 q := by
  obtain ⟨j, hj⟩ := exists_nat_gt (max (|q.1|) (|q.2|))
  have h1 : |q.1| < j := lt_of_le_of_lt (le_max_left _ _) hj
  have h2 : |q.2| < j := lt_of_le_of_lt (le_max_right _ _) hj
  refine ⟨j, prod_mem_nhds (Icc_mem_nhds ?_ ?_) (Icc_mem_nhds ?_ ?_)⟩
  · have := neg_abs_le q.1; linarith
  · have := le_abs_self q.1; linarith
  · have := neg_abs_le q.2; linarith
  · have := le_abs_self q.2; linarith

/-- **Cantor diagonal through compactness.** -/
theorem diag_subseq {x : ℕ → ℕ → ℝ} {B : ℕ → ℝ} (hx : ∀ k i, |x k i| ≤ B i) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ i, ∃ a, Tendsto (fun k => x (φ k) i) atTop (𝓝 a) := by
  have hS : IsCompact (univ.pi fun i => Icc (-B i) (B i)) :=
    isCompact_univ_pi fun _ => isCompact_Icc
  have hcS : ∀ k, x k ∈ univ.pi fun i => Icc (-B i) (B i) := fun k i _ => abs_le.1 (hx k i)
  obtain ⟨a, -, φ, hφ, hlim⟩ := hS.tendsto_subseq hcS
  exact ⟨φ, hφ, fun i => ⟨a i, ((continuous_apply i).tendsto a).comp hlim⟩⟩

/-- **Diagonal Arzelà–Ascoli for translates of a bounded uniformly continuous function.** -/
theorem translates_converge {κ : Type*} [Finite κ] [Nonempty κ] {f : ℝ × ℝ → κ → ℝ} {B : ℝ}
    (hb : ∀ p k, |f p k| ≤ B) (hu : UniformContinuous f) (s : ℕ → ℝ × ℝ) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ F : ℝ × ℝ → κ → ℝ,
      ∀ j, TendstoUniformlyOn (fun n p => f (p + s (φ n))) F atTop (box j) := by
  have : Fintype κ := Fintype.ofFinite κ
  obtain ⟨e, he⟩ := exists_surjective_nat ((ℚ × ℚ) × κ)
  set pt : ℕ → ℝ × ℝ := fun i => (((e i).1.1 : ℝ), ((e i).1.2 : ℝ))
  set x : ℕ → ℕ → ℝ := fun n i => f (pt i + s n) (e i).2
  obtain ⟨φ, hφ, hconv⟩ := diag_subseq (x := x) (B := fun _ => B) fun n i => hb _ _
  set G : ℕ → ℝ × ℝ → κ → ℝ := fun n p => f (p + s (φ n))
  -- convergence at rational points, componentwise and then as vectors
  have hrat : ∀ r : ℚ × ℚ, CauchySeq fun n => G n ((r.1 : ℝ), (r.2 : ℝ)) := by
    intro r
    have hk : ∀ k, ∃ a, Tendsto (fun n => G n ((r.1 : ℝ), (r.2 : ℝ)) k) atTop (𝓝 a) := by
      intro k
      obtain ⟨i, hi⟩ := he (r, k)
      obtain ⟨a, ha⟩ := hconv i
      refine ⟨a, ha.congr fun n => ?_⟩
      simp only [x, pt, G, hi]
    choose a ha using hk
    exact (tendsto_pi_nhds.2 ha).cauchySeq
  -- uniform Cauchy on each box
  have hcauchy : ∀ j, UniformCauchySeqOn G atTop (box j) := by
    intro j
    rw [Metric.uniformCauchySeqOn_iff]
    intro ε hε
    obtain ⟨δ, hδ, hδu⟩ := Metric.uniformContinuous_iff.1 hu (ε / 3) (by linarith)
    obtain ⟨T, hT⟩ := (isCompact_box j).elim_finite_subcover
      (fun r : ℚ × ℚ => Metric.ball ((r.1 : ℝ), (r.2 : ℝ)) δ) (fun _ => Metric.isOpen_ball)
      (by
        intro q _
        obtain ⟨a, ha1, ha2⟩ := exists_rat_btwn (show q.1 - δ < q.1 + δ by linarith)
        obtain ⟨b, hb1, hb2⟩ := exists_rat_btwn (show q.2 - δ < q.2 + δ by linarith)
        refine mem_iUnion.2 ⟨(a, b), ?_⟩
        rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq]
        exact ⟨abs_lt.2 ⟨by simp only; linarith, by simp only; linarith⟩,
          abs_lt.2 ⟨by simp only; linarith, by simp only; linarith⟩⟩)
    have hnet : ∀ r ∈ T, ∃ Nr : ℕ, ∀ m ≥ Nr, ∀ n ≥ Nr,
        dist (G m ((r.1 : ℝ), (r.2 : ℝ))) (G n ((r.1 : ℝ), (r.2 : ℝ))) < ε / 3 := by
      intro r _
      exact Metric.cauchySeq_iff.1 (hrat r) (ε / 3) (by linarith)
    choose! Nr hNr using hnet
    refine ⟨T.sup Nr, fun m hm n hn q hq => ?_⟩
    obtain ⟨r, hrT, hqr⟩ := mem_iUnion₂.1 (hT hq)
    rw [Metric.mem_ball] at hqr
    have hshift : ∀ k, dist (q + s (φ k)) (((r.1 : ℝ), (r.2 : ℝ)) + s (φ k)) < δ := by
      intro k; rw [dist_add_right]; exact hqr
    have e1 := hδu (hshift m)
    have e2 := hδu (hshift n)
    have e3 := hNr r hrT m (le_trans (Finset.le_sup hrT) hm) n (le_trans (Finset.le_sup hrT) hn)
    calc dist (G m q) (G n q)
        ≤ dist (G m q) (G m ((r.1 : ℝ), (r.2 : ℝ))) +
          dist (G m ((r.1 : ℝ), (r.2 : ℝ))) (G n ((r.1 : ℝ), (r.2 : ℝ))) +
          dist (G n ((r.1 : ℝ), (r.2 : ℝ))) (G n q) := dist_triangle4 _ _ _ _
      _ < ε / 3 + ε / 3 + ε / 3 := by
          rw [dist_comm (G n _) (G n q)]
          exact add_lt_add (add_lt_add e1 e3) e2
      _ = ε := by ring
  -- the limit
  set F : ℝ × ℝ → κ → ℝ := fun q => limUnder atTop fun n => G n q
  have hpt : ∀ q, Tendsto (fun n => G n q) atTop (𝓝 (F q)) := by
    intro q
    obtain ⟨j, hj⟩ := box_mem_nhds q
    exact ((hcauchy j).cauchySeq (mem_of_mem_nhds hj)).tendsto_limUnder
  exact ⟨φ, hφ, F, fun j => (hcauchy j).tendstoUniformlyOn_of_tendsto fun q _ => hpt q⟩

end ReactionDiffusionLib.Heat
