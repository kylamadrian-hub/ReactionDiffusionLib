/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import Mathlib.Topology.Order.Real
public import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Components of a bounded open subset of the line with separated boundary points

Let `O ⊆ ℝ` be open and bounded, `δ > 0`, and suppose that at every boundary point `s` either
`(s, s + δ) ⊆ O` and `(s - δ, s) ∩ O = ∅` (we then set `N s = 1`: `s` is a left end point), or
the mirror statement holds (`N s = -1`). This is `SideCondition O δ N`; it holds for the
one-dimensional `C^{2,α}` domains.

For `x ∈ Ō` the end points of the component of `x` are
`leftEnd O x = sup {y < x | y ∉ O}` and `rightEnd O x = inf {y > x | y ∉ O}`. Every `x ∈ Ō` lies
in `[a, b]` for a pair `(a, b)` with `IsComponent O δ N a b`: `b - a ≥ δ`, `(a, b) ⊆ O`,
`a, b ∈ ∂O`, `N a = 1`, `N b = -1`, the end point maps are constant `= a, b` on `[a, b]`, and
`Ō` avoids `(a - δ, a)` and `(b, b + δ)`.

## Main definitions

* `ReactionDiffusionLib.ObliqueProblem.BaseProblemOneDim.SideCondition`.
* `ReactionDiffusionLib.ObliqueProblem.BaseProblemOneDim.leftEnd`,
  `ReactionDiffusionLib.ObliqueProblem.BaseProblemOneDim.rightEnd`.
* `ReactionDiffusionLib.ObliqueProblem.BaseProblemOneDim.IsComponent`.

## Main statements

* `ReactionDiffusionLib.ObliqueProblem.BaseProblemOneDim.exists_isComponent`.
-/

public section

namespace ReactionDiffusionLib.ObliqueProblem.BaseProblemOneDim

open Set Filter Topology

/-- At every boundary point of `O`, one side (of length `δ`) lies in `O` and the other avoids
`O`; `N s = 1` if `O` lies to the right of `s`, `N s = -1` if it lies to the left. -/
@[expose] def SideCondition (O : Set ℝ) (δ : ℝ) (N : ℝ → ℝ) : Prop :=
  ∀ s ∈ frontier O, (N s = 1 ∧ Ioo s (s + δ) ⊆ O ∧ Disjoint (Ioo (s - δ) s) O) ∨
    (N s = -1 ∧ Ioo (s - δ) s ⊆ O ∧ Disjoint (Ioo s (s + δ)) O)

/-- `sup {y < x | y ∉ O}`. -/
@[expose] noncomputable def leftEnd (O : Set ℝ) (x : ℝ) : ℝ := sSup {y | y < x ∧ y ∉ O}

/-- `inf {y > x | y ∉ O}`. -/
@[expose] noncomputable def rightEnd (O : Set ℝ) (x : ℝ) : ℝ := sInf {y | x < y ∧ y ∉ O}

/-- The data of a component `(a, b)` of `O`. -/
structure IsComponent (O : Set ℝ) (δ : ℝ) (N : ℝ → ℝ) (a b : ℝ) : Prop where
  le : a + δ ≤ b
  sub : Ioo a b ⊆ O
  left_fr : a ∈ frontier O
  right_fr : b ∈ frontier O
  left_N : N a = 1
  right_N : N b = -1
  ends : ∀ y ∈ Icc a b, leftEnd O y = a ∧ rightEnd O y = b
  sep : ∀ y ∈ closure O, y ∈ Icc a b ∨ y ≤ a - δ ∨ b + δ ≤ y

variable {O : Set ℝ} {δ : ℝ} {N : ℝ → ℝ}

theorem leftEnd_eq {a y : ℝ} (hay : a < y) (ha : a ∉ O) (hsub : Ioo a y ⊆ O) :
    leftEnd O y = a := by
  refine IsGreatest.csSup_eq ⟨⟨hay, ha⟩, fun w hw ↦ not_lt.1 fun haw ↦ hw.2 (hsub ⟨haw, hw.1⟩)⟩

theorem rightEnd_eq {b y : ℝ} (hyb : y < b) (hb : b ∉ O) (hsub : Ioo y b ⊆ O) :
    rightEnd O y = b := by
  refine IsLeast.csInf_eq ⟨⟨hyb, hb⟩, fun w hw ↦ not_lt.1 fun hwb ↦ hw.2 (hsub ⟨hw.1, hwb⟩)⟩

theorem leftEnd_self {s : ℝ} (hδ : 0 < δ) (hd : Disjoint (Ioo (s - δ) s) O) :
    leftEnd O s = s := by
  refine csSup_eq_of_forall_le_of_forall_lt_exists_gt ⟨s - δ / 2, by linarith,
    disjoint_left.1 hd ⟨by linarith, by linarith⟩⟩ (fun w hw ↦ hw.1.le) fun w hw ↦ ?_
  refine ⟨max w (s - δ / 2) + (s - max w (s - δ / 2)) / 2, ⟨?_, ?_⟩, ?_⟩
  · have := max_lt hw (show s - δ / 2 < s by linarith); linarith
  · refine disjoint_left.1 hd ⟨?_, ?_⟩
    · have := le_max_right w (s - δ / 2); have := max_lt hw (show s - δ / 2 < s by linarith)
      linarith
    · have := max_lt hw (show s - δ / 2 < s by linarith); linarith
  · have := le_max_left w (s - δ / 2); have := max_lt hw (show s - δ / 2 < s by linarith)
    linarith

theorem rightEnd_self {s : ℝ} (hδ : 0 < δ) (hd : Disjoint (Ioo s (s + δ)) O) :
    rightEnd O s = s := by
  refine csInf_eq_of_forall_ge_of_forall_gt_exists_lt ⟨s + δ / 2, by linarith,
    disjoint_left.1 hd ⟨by linarith, by linarith⟩⟩ (fun w hw ↦ hw.1.le) fun w hw ↦ ?_
  refine ⟨min w (s + δ / 2) - (min w (s + δ / 2) - s) / 2, ⟨?_, ?_⟩, ?_⟩
  · have := lt_min hw (show s < s + δ / 2 by linarith); linarith
  · refine disjoint_left.1 hd ⟨?_, ?_⟩
    · have := lt_min hw (show s < s + δ / 2 by linarith); linarith
    · have := min_le_right w (s + δ / 2); have := lt_min hw (show s < s + δ / 2 by linarith)
      linarith
  · have := min_le_left w (s + δ / 2); have := lt_min hw (show s < s + δ / 2 by linarith)
    linarith

/-- An open set disjoint from `O` is disjoint from `Ō`. -/
theorem notMem_closure_of_disjoint {U : Set ℝ} (hU : IsOpen U) (hd : Disjoint U O) {y : ℝ}
    (hy : y ∈ U) : y ∉ closure O := fun hc ↦ by
  obtain ⟨z, hzU, hzO⟩ := mem_closure_iff.1 hc U hU hy
  exact disjoint_left.1 hd hzU hzO

variable (hO : IsOpen O) {R₀ : ℝ} (hR : ∀ y ∈ O, |y| ≤ R₀)
include hO hR

/-- The end points of the component of a point of `O`. -/
theorem leftEnd_rightEnd_of_mem {x : ℝ} (hx : x ∈ O) :
    leftEnd O x < x ∧ x < rightEnd O x ∧ leftEnd O x ∉ O ∧ rightEnd O x ∉ O ∧
      Ioo (leftEnd O x) (rightEnd O x) ⊆ O := by
  have hout : ∀ y, R₀ < |y| → y ∉ O := fun y hy hyO ↦ by linarith [hR y hyO]
  have h0 : 0 ≤ R₀ := (abs_nonneg x).trans (hR x hx)
  have hx1 := neg_abs_le x
  have hx2 := le_abs_self x
  have hx3 := abs_nonneg x
  set S := {y | y < x ∧ y ∉ O}
  set T := {y | x < y ∧ y ∉ O}
  have hS : S.Nonempty := ⟨-R₀ - 1 - |x|, by
    constructor
    · linarith
    · refine hout _ ?_
      rw [abs_of_neg (by linarith)]; linarith⟩
  have hT : T.Nonempty := ⟨R₀ + 1 + |x|, by
    constructor
    · linarith
    · refine hout _ ?_
      rw [abs_of_pos (by linarith)]; linarith⟩
  have hSb : BddAbove S := ⟨x, fun y hy ↦ hy.1.le⟩
  have hTb : BddBelow T := ⟨x, fun y hy ↦ hy.1.le⟩
  have hLx : leftEnd O x ≤ x := csSup_le hS fun y hy ↦ hy.1.le
  have hxR : x ≤ rightEnd O x := le_csInf hT fun y hy ↦ hy.1.le
  have hLO : leftEnd O x ∉ O := fun hL ↦ by
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hO _ hL
    obtain ⟨w, hwS, hw⟩ := exists_lt_of_lt_csSup hS (show leftEnd O x - ε < leftEnd O x by linarith)
    have hwle : w ≤ leftEnd O x := le_csSup hSb hwS
    refine hwS.2 (hball ?_)
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith
  have hRO : rightEnd O x ∉ O := fun hR' ↦ by
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hO _ hR'
    obtain ⟨w, hwT, hw⟩ := exists_lt_of_csInf_lt hT
      (show rightEnd O x < rightEnd O x + ε by linarith)
    have hwle : rightEnd O x ≤ w := csInf_le hTb hwT
    refine hwT.2 (hball ?_)
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith
  have hLlt : leftEnd O x < x := lt_of_le_of_ne hLx fun h ↦ hLO (by rw [h]; exact hx)
  have hRgt : x < rightEnd O x := lt_of_le_of_ne hxR fun h ↦ hRO (by rw [← h]; exact hx)
  refine ⟨hLlt, hRgt, hLO, hRO, fun y hy ↦ ?_⟩
  rcases lt_trichotomy y x with h | rfl | h
  · by_contra hyO
    exact absurd (le_csSup hSb ⟨h, hyO⟩) (not_le.2 hy.1)
  · exact hx
  · by_contra hyO
    exact absurd (csInf_le hTb ⟨h, hyO⟩) (not_le.2 hy.2)

omit hR in
/-- `frontier O = Ō \ O` for open `O`; a point not in `O` adherent to an interval in `O`. -/
theorem mem_frontier_of_Ioo {a b : ℝ} (hab : a < b) (hsub : Ioo a b ⊆ O) (ha : a ∉ O) :
    a ∈ frontier O := by
  rw [hO.frontier_eq]
  refine ⟨closure_mono hsub ?_, ha⟩
  rw [closure_Ioo hab.ne]
  exact ⟨le_rfl, hab.le⟩

omit hR in
theorem mem_frontier_of_Ioo' {a b : ℝ} (hab : a < b) (hsub : Ioo a b ⊆ O) (hb : b ∉ O) :
    b ∈ frontier O := by
  rw [hO.frontier_eq]
  refine ⟨closure_mono hsub ?_, hb⟩
  rw [closure_Ioo hab.ne]
  exact ⟨hab.le, le_rfl⟩

variable (hδ : 0 < δ) (hside : SideCondition O δ N)
include hδ hside

/-- The component of a point of `O`. -/
theorem isComponent_of_mem {x : ℝ} (hx : x ∈ O) :
    IsComponent O δ N (leftEnd O x) (rightEnd O x) ∧
      x ∈ Ioo (leftEnd O x) (rightEnd O x) := by
  obtain ⟨hLx, hxR, hLO, hRO, hsub⟩ := leftEnd_rightEnd_of_mem hO hR hx
  set a := leftEnd O x
  set b := rightEnd O x
  have hab : a < b := hLx.trans hxR
  have haf := mem_frontier_of_Ioo hO hab hsub hLO
  have hbf := mem_frontier_of_Ioo' hO hab hsub hRO
  -- the sides at `a` and `b`
  set m := min (δ / 2) ((b - a) / 2) with hm
  have hm1 := min_le_left (δ / 2) ((b - a) / 2)
  have hm2 := min_le_right (δ / 2) ((b - a) / 2)
  have hm0 : 0 < m := lt_min (by linarith) (by linarith)
  have hA : N a = 1 ∧ Ioo a (a + δ) ⊆ O ∧ Disjoint (Ioo (a - δ) a) O := by
    rcases hside a haf with h | ⟨-, -, hd⟩
    · exact h
    · exfalso
      have h1 : a + m ∈ Ioo a (a + δ) := ⟨by linarith, by linarith⟩
      exact disjoint_left.1 hd h1 (hsub ⟨by linarith, by linarith⟩)
  have hB : N b = -1 ∧ Ioo (b - δ) b ⊆ O ∧ Disjoint (Ioo b (b + δ)) O := by
    rcases hside b hbf with ⟨-, -, hd⟩ | h
    · exfalso
      have h1 : b - m ∈ Ioo (b - δ) b := ⟨by linarith, by linarith⟩
      exact disjoint_left.1 hd h1 (hsub ⟨by linarith, by linarith⟩)
    · exact h
  have hle : a + δ ≤ b := not_lt.1 fun h ↦ hRO (hA.2.1 ⟨hab, h⟩)
  refine ⟨⟨hle, hsub, haf, hbf, hA.1, hB.1, fun y hy ↦ ⟨?_, ?_⟩, fun y hy ↦ ?_⟩, hLx, hxR⟩
  · rcases hy.1.eq_or_lt with h | h
    · rw [← h]; exact leftEnd_self hδ hA.2.2
    · exact leftEnd_eq h hLO fun w hw ↦ hsub ⟨hw.1, hw.2.trans_le hy.2⟩
  · rcases hy.2.eq_or_lt with h | h
    · rw [h]; exact rightEnd_self hδ hB.2.2
    · exact rightEnd_eq h hRO fun w hw ↦ hsub ⟨hy.1.trans_lt hw.1, hw.2⟩
  · by_cases h1 : y < a
    · refine Or.inr (Or.inl (not_lt.1 fun h2 ↦ ?_))
      exact notMem_closure_of_disjoint isOpen_Ioo hA.2.2 ⟨h2, h1⟩ hy
    by_cases h3 : b < y
    · refine Or.inr (Or.inr (not_lt.1 fun h2 ↦ ?_))
      exact notMem_closure_of_disjoint isOpen_Ioo hB.2.2 ⟨h3, h2⟩ hy
    exact Or.inl ⟨not_lt.1 h1, not_lt.1 h3⟩

/-- **Components.** Every point of `Ō` lies in `[a, b]` for a component `(a, b)` of `O`. -/
theorem exists_isComponent {x : ℝ} (hx : x ∈ closure O) :
    ∃ a b, IsComponent O δ N a b ∧ x ∈ Icc a b := by
  by_cases hxO : x ∈ O
  · obtain ⟨h, hmem⟩ := isComponent_of_mem hO hR hδ hside hxO
    exact ⟨_, _, h, Ioo_subset_Icc_self hmem⟩
  have hxf : x ∈ frontier O := by rw [hO.frontier_eq]; exact ⟨hx, hxO⟩
  rcases hside x hxf with ⟨-, hsub, -⟩ | ⟨-, hsub, -⟩
  · have hy : x + δ / 2 ∈ O := hsub ⟨by linarith, by linarith⟩
    obtain ⟨h, hmem⟩ := isComponent_of_mem hO hR hδ hside hy
    have hL : leftEnd O (x + δ / 2) = x :=
      leftEnd_eq (by linarith) hxO fun w hw ↦ hsub ⟨hw.1, by linarith [hw.2]⟩
    refine ⟨_, _, h, ?_, ?_⟩
    · rw [hL]
    · linarith [hmem.2, hL]
  · have hy : x - δ / 2 ∈ O := hsub ⟨by linarith, by linarith⟩
    obtain ⟨h, hmem⟩ := isComponent_of_mem hO hR hδ hside hy
    have hRe : rightEnd O (x - δ / 2) = x :=
      rightEnd_eq (by linarith) hxO fun w hw ↦ hsub ⟨by linarith [hw.1], hw.2⟩
    refine ⟨_, _, h, ?_, ?_⟩
    · linarith [hmem.1, hRe]
    · rw [hRe]

omit hO hR hδ hside in
/-- A component lies in `Ō`. -/
theorem IsComponent.Icc_subset_closure {a b : ℝ} (h : IsComponent O δ N a b) (hδ : 0 < δ) :
    Icc a b ⊆ closure O := by
  have hab : a < b := by linarith [h.le]
  rw [← closure_Ioo hab.ne]
  exact closure_mono h.sub

end ReactionDiffusionLib.ObliqueProblem.BaseProblemOneDim
