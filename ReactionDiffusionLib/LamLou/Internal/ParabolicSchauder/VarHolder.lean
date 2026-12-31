/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.ParabolicEmbedding.Defs.ParabolicDist
public import ReactionDiffusionLib.ParabolicEmbedding.Defs.HolderSeminormOn
public import ReactionDiffusionLib.ParabolicEmbedding.Defs.SupNormOn
public import TauCeti.Analysis.PDE.Parabolic.Holder.Two
import TauCeti.Topology.MetricSpace.Holder

/-!
# Parabolic Hölder functions on subsets of `E × ℝ` (internal)

`ParHolderOn α S f`: `|f X − f Y| ≤ C δ(X, Y)^α` on `S` for Chen's parabolic distance
`δ((x, t), (y, s)) = max (|x − y|, |t − s|^{1/2})` (`parabolicDist`). Closure under sums,
products of bounded functions, multiplication by a cut-off vanishing off `S`; Lipschitz functions
are parabolically Hölder; and a bounded parabolically Hölder function on `E × [t₁, t₁ + T]`
defines an element of Tau Ceti's `C_b^{α,α/2}(E × [0, T])` (`holderSpaceOf`).

## Main definitions

* `ReactionDiffusionLib.LamLou.Internal.ParabolicSchauder.ParHolderOn`
* `ReactionDiffusionLib.LamLou.Internal.ParabolicSchauder.holderSpaceOf`
-/

public section

noncomputable section

namespace ReactionDiffusionLib.LamLou.Internal.ParabolicSchauder

open Set TauCeti TauCeti.ParabolicSpaceTime ReactionDiffusionLib.ParabolicEmbedding
open scoped NNReal

variable {E : Type*} [NormedAddCommGroup E]

/-- `f` is `α`-Hölder on `S` for the parabolic distance (some constant). -/
@[expose] def ParHolderOn (α : ℝ) (S : Set (E × ℝ)) (f : E × ℝ → ℝ) : Prop :=
  ∃ C : ℝ, ∀ X ∈ S, ∀ Y ∈ S, |f X - f Y| ≤ C * parabolicDist X Y ^ α

/-- `f` is bounded on `S`. -/
@[expose] def BddOn (S : Set (E × ℝ)) (f : E × ℝ → ℝ) : Prop :=
  ∃ M : ℝ, ∀ X ∈ S, |f X| ≤ M

theorem parabolicDist_nonneg (X Y : E × ℝ) : 0 ≤ parabolicDist X Y :=
  le_max_of_le_left (norm_nonneg _)

theorem norm_sub_le_parabolicDist (X Y : E × ℝ) : ‖X.1 - Y.1‖ ≤ parabolicDist X Y :=
  le_max_left _ _

theorem abs_sub_le_parabolicDist_sq (X Y : E × ℝ) : |X.2 - Y.2| ≤ parabolicDist X Y ^ 2 := by
  have h : Real.sqrt |X.2 - Y.2| ≤ parabolicDist X Y := le_max_right _ _
  have h0 : 0 ≤ Real.sqrt |X.2 - Y.2| := Real.sqrt_nonneg _
  calc |X.2 - Y.2| = Real.sqrt |X.2 - Y.2| ^ 2 := (Real.sq_sqrt (abs_nonneg _)).symm
    _ ≤ parabolicDist X Y ^ 2 := pow_le_pow_left₀ h0 h 2

namespace ParHolderOn

variable {α : ℝ} {S T : Set (E × ℝ)} {f g : E × ℝ → ℝ}

/-- A nonnegative Hölder constant can always be chosen. -/
theorem exists_nonneg (hf : ParHolderOn α S f) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ X ∈ S, ∀ Y ∈ S, |f X - f Y| ≤ C * parabolicDist X Y ^ α := by
  obtain ⟨C, hC⟩ := hf
  refine ⟨max C 0, le_max_right _ _, fun X hX Y hY ↦ (hC X hX Y hY).trans ?_⟩
  exact mul_le_mul_of_nonneg_right (le_max_left _ _)
    (Real.rpow_nonneg (parabolicDist_nonneg X Y) _)

theorem mono (hf : ParHolderOn α S f) (hTS : T ⊆ S) : ParHolderOn α T f := by
  obtain ⟨C, hC⟩ := hf
  exact ⟨C, fun X hX Y hY ↦ hC X (hTS hX) Y (hTS hY)⟩

theorem const (α : ℝ) (S : Set (E × ℝ)) (k : ℝ) : ParHolderOn α S fun _ ↦ k :=
  ⟨0, fun X _ Y _ ↦ by simp⟩

theorem add (hf : ParHolderOn α S f) (hg : ParHolderOn α S g) :
    ParHolderOn α S fun X ↦ f X + g X := by
  obtain ⟨C, hC0, hC⟩ := hf.exists_nonneg
  obtain ⟨D, hD0, hD⟩ := hg.exists_nonneg
  refine ⟨C + D, fun X hX Y hY ↦ ?_⟩
  calc |f X + g X - (f Y + g Y)| = |(f X - f Y) + (g X - g Y)| := by ring_nf
    _ ≤ |f X - f Y| + |g X - g Y| := abs_add_le _ _
    _ ≤ C * parabolicDist X Y ^ α + D * parabolicDist X Y ^ α :=
        add_le_add (hC X hX Y hY) (hD X hX Y hY)
    _ = (C + D) * parabolicDist X Y ^ α := by ring

theorem neg (hf : ParHolderOn α S f) : ParHolderOn α S fun X ↦ -f X := by
  obtain ⟨C, hC⟩ := hf
  refine ⟨C, fun X hX Y hY ↦ ?_⟩
  rw [show -f X - -f Y = -(f X - f Y) by ring, abs_neg]
  exact hC X hX Y hY

theorem sub (hf : ParHolderOn α S f) (hg : ParHolderOn α S g) :
    ParHolderOn α S fun X ↦ f X - g X := by
  simpa [sub_eq_add_neg] using hf.add hg.neg

theorem sum {ι : Type*} (s : Finset ι) {F : ι → E × ℝ → ℝ} (hF : ∀ i ∈ s, ParHolderOn α S (F i)) :
    ParHolderOn α S fun X ↦ ∑ i ∈ s, F i X := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using const α S 0
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hF i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hF j (Finset.mem_insert_of_mem hj))

/-- Product of two bounded Hölder functions. -/
theorem mul (hf : ParHolderOn α S f) (hg : ParHolderOn α S g) (hfb : BddOn S f)
    (hgb : BddOn S g) : ParHolderOn α S fun X ↦ f X * g X := by
  obtain ⟨C, hC0, hC⟩ := hf.exists_nonneg
  obtain ⟨D, hD0, hD⟩ := hg.exists_nonneg
  obtain ⟨M, hM⟩ := hfb
  obtain ⟨K, hK⟩ := hgb
  refine ⟨|M| * D + |K| * C, fun X hX Y hY ↦ ?_⟩
  have hp := Real.rpow_nonneg (parabolicDist_nonneg X Y) α
  have h1 : |f X| ≤ |M| := (hM X hX).trans (le_abs_self M)
  have h2 : |g Y| ≤ |K| := (hK Y hY).trans (le_abs_self K)
  calc |f X * g X - f Y * g Y| = |f X * (g X - g Y) + g Y * (f X - f Y)| := by ring_nf
    _ ≤ |f X| * |g X - g Y| + |g Y| * |f X - f Y| := by
        rw [← abs_mul, ← abs_mul]; exact abs_add_le _ _
    _ ≤ |M| * (D * parabolicDist X Y ^ α) + |K| * (C * parabolicDist X Y ^ α) :=
        add_le_add (mul_le_mul h1 (hD X hX Y hY) (abs_nonneg _) (abs_nonneg _))
          (mul_le_mul h2 (hC X hX Y hY) (abs_nonneg _) (abs_nonneg _))
    _ = (|M| * D + |K| * C) * parabolicDist X Y ^ α := by ring

/-- Multiplication by a cut-off: if `φ` is Hölder and bounded on `A` and vanishes on `A \ S`, and
`f` is Hölder and bounded on `S`, then `φ f` is Hölder on `A` (the values of `f` off `S` do not
matter). -/
theorem cutoff_mul {A : Set (E × ℝ)} {φ : E × ℝ → ℝ} (hφ : ParHolderOn α A φ) (hφb : BddOn A φ)
    (hφS : ∀ X ∈ A, X ∉ S → φ X = 0) (hf : ParHolderOn α S f) (hfb : BddOn S f) :
    ParHolderOn α A fun X ↦ φ X * f X := by
  obtain ⟨C, hC0, hC⟩ := hφ.exists_nonneg
  obtain ⟨D, hD0, hD⟩ := hf.exists_nonneg
  obtain ⟨P, hP⟩ := hφb
  obtain ⟨M, hM⟩ := hfb
  refine ⟨|P| * D + |M| * C, fun X hXA Y hYA ↦ ?_⟩
  beta_reduce
  have hp := Real.rpow_nonneg (parabolicDist_nonneg X Y) α
  have hφX : |φ X - φ Y| ≤ C * parabolicDist X Y ^ α := hC X hXA Y hYA
  have hPD : 0 ≤ |P| * D * parabolicDist X Y ^ α := by positivity
  have hMC : 0 ≤ |M| * C * parabolicDist X Y ^ α := by positivity
  by_cases hX : X ∈ S <;> by_cases hY : Y ∈ S
  · have h1 : |φ X| ≤ |P| := (hP X hXA).trans (le_abs_self P)
    have h2 : |f Y| ≤ |M| := (hM Y hY).trans (le_abs_self M)
    calc |φ X * f X - φ Y * f Y| = |φ X * (f X - f Y) + f Y * (φ X - φ Y)| := by ring_nf
      _ ≤ |φ X| * |f X - f Y| + |f Y| * |φ X - φ Y| := by
          rw [← abs_mul, ← abs_mul]; exact abs_add_le _ _
      _ ≤ |P| * (D * parabolicDist X Y ^ α) + |M| * (C * parabolicDist X Y ^ α) :=
          add_le_add (mul_le_mul h1 (hD X hX Y hY) (abs_nonneg _) (abs_nonneg _))
            (mul_le_mul h2 hφX (abs_nonneg _) (abs_nonneg _))
      _ = (|P| * D + |M| * C) * parabolicDist X Y ^ α := by ring
  · have h2 : |f X| ≤ |M| := (hM X hX).trans (le_abs_self M)
    rw [hφS Y hYA hY, zero_mul, sub_zero, abs_mul]
    have hφX' : |φ X| ≤ C * parabolicDist X Y ^ α := by simpa [hφS Y hYA hY] using hφX
    calc |φ X| * |f X| ≤ C * parabolicDist X Y ^ α * |M| :=
          mul_le_mul hφX' h2 (abs_nonneg _) (by positivity)
      _ ≤ (|P| * D + |M| * C) * parabolicDist X Y ^ α := by nlinarith
  · have h2 : |f Y| ≤ |M| := (hM Y hY).trans (le_abs_self M)
    rw [hφS X hXA hX, zero_mul, zero_sub, abs_neg, abs_mul]
    have hφY' : |φ Y| ≤ C * parabolicDist X Y ^ α := by
      simpa [hφS X hXA hX, abs_neg] using hφX
    calc |φ Y| * |f Y| ≤ C * parabolicDist X Y ^ α * |M| :=
          mul_le_mul hφY' h2 (abs_nonneg _) (by positivity)
      _ ≤ (|P| * D + |M| * C) * parabolicDist X Y ^ α := by nlinarith
  · rw [hφS X hXA hX, hφS Y hYA hY]
    simp only [zero_mul, sub_self, abs_zero]
    positivity

/-- A Hölder function on a set of bounded parabolic diameter is bounded there. -/
theorem bddOn (hf : ParHolderOn α S f) (hα : 0 ≤ α) {R : ℝ}
    (hR : ∀ X ∈ S, ∀ Y ∈ S, parabolicDist X Y ≤ R) : BddOn S f := by
  rcases S.eq_empty_or_nonempty with he | ⟨Z, hZ⟩
  · exact ⟨0, by simp [he]⟩
  obtain ⟨C, hC0, hC⟩ := hf.exists_nonneg
  refine ⟨|f Z| + C * R ^ α, fun X hX ↦ ?_⟩
  have h1 := hC X hX Z hZ
  have h2 : parabolicDist X Z ^ α ≤ R ^ α :=
    Real.rpow_le_rpow (parabolicDist_nonneg X Z) (hR X hX Z hZ) hα
  calc |f X| = |(f X - f Z) + f Z| := by ring_nf
    _ ≤ |f X - f Z| + |f Z| := abs_add_le _ _
    _ ≤ C * R ^ α + |f Z| := add_le_add (h1.trans (mul_le_mul_of_nonneg_left h2 hC0)) le_rfl
    _ = |f Z| + C * R ^ α := by ring

end ParHolderOn

namespace BddOn

omit [NormedAddCommGroup E]

variable {S T : Set (E × ℝ)} {f g : E × ℝ → ℝ}

theorem mono (hf : BddOn S f) (hTS : T ⊆ S) : BddOn T f := by
  obtain ⟨M, hM⟩ := hf
  exact ⟨M, fun X hX ↦ hM X (hTS hX)⟩

theorem const (S : Set (E × ℝ)) (k : ℝ) : BddOn S fun _ ↦ k := ⟨|k|, fun _ _ ↦ le_rfl⟩

theorem add (hf : BddOn S f) (hg : BddOn S g) : BddOn S fun X ↦ f X + g X := by
  obtain ⟨M, hM⟩ := hf
  obtain ⟨K, hK⟩ := hg
  exact ⟨M + K, fun X hX ↦ (abs_add_le _ _).trans (add_le_add (hM X hX) (hK X hX))⟩

theorem neg (hf : BddOn S f) : BddOn S fun X ↦ -f X := by
  obtain ⟨M, hM⟩ := hf
  exact ⟨M, fun X hX ↦ by rw [abs_neg]; exact hM X hX⟩

theorem sub (hf : BddOn S f) (hg : BddOn S g) : BddOn S fun X ↦ f X - g X := by
  simpa [sub_eq_add_neg] using hf.add hg.neg

theorem mul (hf : BddOn S f) (hg : BddOn S g) : BddOn S fun X ↦ f X * g X := by
  obtain ⟨M, hM⟩ := hf
  obtain ⟨K, hK⟩ := hg
  refine ⟨|M| * |K|, fun X hX ↦ ?_⟩
  rw [abs_mul]
  exact mul_le_mul ((hM X hX).trans (le_abs_self M)) ((hK X hX).trans (le_abs_self K))
    (abs_nonneg _) (abs_nonneg _)

theorem sum {ι : Type*} (s : Finset ι) {F : ι → E × ℝ → ℝ} (hF : ∀ i ∈ s, BddOn S (F i)) :
    BddOn S fun X ↦ ∑ i ∈ s, F i X := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using const S 0
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hF i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hF j (Finset.mem_insert_of_mem hj))

end BddOn

/-- Bridge to Chen's seminorm: `ParHolderOn α S f` gives `[f]_{α;S} < ∞`. -/
theorem holderSeminormOn_lt_top {α : ℝ} {S : Set (E × ℝ)} {f : E × ℝ → ℝ}
    (hf : ParHolderOn α S f) : holderSeminormOn α S f < ⊤ := by
  obtain ⟨C, hC0, hC⟩ := hf.exists_nonneg
  refine lt_of_le_of_lt (iSup₂_le fun X hX ↦ iSup₂_le fun Y hY ↦ iSup_le fun hXY ↦ ?_)
    (ENNReal.ofReal_lt_top (r := C))
  refine ENNReal.ofReal_le_ofReal ?_
  have hpos : 0 < parabolicDist X Y := by
    rcases (parabolicDist_nonneg X Y).eq_or_lt with h0 | h0
    · exfalso
      apply hXY
      have h1 : ‖X.1 - Y.1‖ = 0 :=
        le_antisymm (h0 ▸ norm_sub_le_parabolicDist X Y) (norm_nonneg _)
      have h2 : |X.2 - Y.2| = 0 :=
        le_antisymm ((abs_sub_le_parabolicDist_sq X Y).trans (by rw [← h0]; norm_num))
          (abs_nonneg _)
      exact Prod.ext (sub_eq_zero.1 (norm_eq_zero.1 h1)) (sub_eq_zero.1 (abs_eq_zero.1 h2))
    · exact h0
  rw [div_le_iff₀ (Real.rpow_pos_of_pos hpos α), Real.norm_eq_abs]
  exact hC X hX Y hY

omit [NormedAddCommGroup E] in
/-- Bridge to Chen's sup norm: `BddOn S f` gives `|f|_{0;S} < ∞`. -/
theorem supNormOn_lt_top {S : Set (E × ℝ)} {f : E × ℝ → ℝ} (hf : BddOn S f) :
    supNormOn S f < ⊤ := by
  obtain ⟨M, hM⟩ := hf
  refine lt_of_le_of_lt (iSup₂_le fun X hX ↦ ?_) (ENNReal.ofReal_lt_top (r := M))
  rw [← ofReal_norm, Real.norm_eq_abs]
  exact ENNReal.ofReal_le_ofReal (hM X hX)

/-- A bounded function with `|f X − f Y| ≤ L (|x − y| + |t − s|)` on `S` is parabolically
`α`-Hölder on `S`, `0 < α ≤ 1`. -/
theorem parHolderOn_of_lip {α L B : ℝ} {S : Set (E × ℝ)} {f : E × ℝ → ℝ} (hα : 0 < α)
    (hα1 : α ≤ 1) (hL : 0 ≤ L)
    (hf : ∀ X ∈ S, ∀ Y ∈ S, |f X - f Y| ≤ L * (‖X.1 - Y.1‖ + |X.2 - Y.2|))
    (hb : ∀ X ∈ S, |f X| ≤ B) : ParHolderOn α S f := by
  refine ⟨2 * L + 2 * |B|, fun X hX Y hY ↦ ?_⟩
  set d := parabolicDist X Y with hd
  have hd0 : 0 ≤ d := parabolicDist_nonneg X Y
  have hdα : 0 ≤ d ^ α := Real.rpow_nonneg hd0 α
  rcases le_or_gt d 1 with hd1 | hd1
  · have hx : ‖X.1 - Y.1‖ ≤ d := norm_sub_le_parabolicDist X Y
    have ht : |X.2 - Y.2| ≤ d := (abs_sub_le_parabolicDist_sq X Y).trans (by nlinarith)
    have hdd : d ≤ d ^ α := by
      rcases hd0.eq_or_lt with h0 | h0
      · rw [← h0, Real.zero_rpow hα.ne']
      calc d = d ^ (1 : ℝ) := (Real.rpow_one d).symm
        _ ≤ d ^ α := Real.rpow_le_rpow_of_exponent_ge h0 hd1 hα1
    calc |f X - f Y| ≤ L * (‖X.1 - Y.1‖ + |X.2 - Y.2|) := hf X hX Y hY
      _ ≤ L * (2 * d) := mul_le_mul_of_nonneg_left (by linarith) hL
      _ ≤ (2 * L + 2 * |B|) * d ^ α := by nlinarith [abs_nonneg B]
  · have h1 : 1 ≤ d ^ α := Real.one_le_rpow hd1.le hα.le
    have hB : |f X - f Y| ≤ 2 * |B| := by
      calc |f X - f Y| ≤ |f X| + |f Y| := abs_sub _ _
        _ ≤ |B| + |B| := add_le_add ((hb X hX).trans (le_abs_self B))
            ((hb Y hY).trans (le_abs_self B))
        _ = 2 * |B| := by ring
    nlinarith [abs_nonneg B]

/-- A bounded function with `|f X − f Y| ≤ L δ(X, Y)` for `δ(X, Y) ≤ ρ` on `S` is parabolically
`α`-Hölder on `S`, `0 < α ≤ 1`. -/
theorem parHolderOn_of_local {α L B ρ : ℝ} {S : Set (E × ℝ)} {f : E × ℝ → ℝ} (hα : 0 < α)
    (hα1 : α ≤ 1) (hL : 0 ≤ L) (hρ : 0 < ρ)
    (hf : ∀ X ∈ S, ∀ Y ∈ S, parabolicDist X Y ≤ ρ → |f X - f Y| ≤ L * parabolicDist X Y)
    (hb : ∀ X ∈ S, |f X| ≤ B) : ParHolderOn α S f := by
  set ρ' := min ρ 1 with hρ'
  have hρ'0 : 0 < ρ' := lt_min hρ one_pos
  refine ⟨L + 2 * |B| * (ρ' ^ α)⁻¹, fun X hX Y hY ↦ ?_⟩
  set d := parabolicDist X Y with hd
  have hd0 : 0 ≤ d := parabolicDist_nonneg X Y
  have hdα : 0 ≤ d ^ α := Real.rpow_nonneg hd0 α
  have hρα : 0 < ρ' ^ α := Real.rpow_pos_of_pos hρ'0 α
  have hBρ : 0 ≤ 2 * |B| * (ρ' ^ α)⁻¹ := by positivity
  rcases le_or_gt d ρ' with hd1 | hd1
  · have hdd : d ≤ d ^ α := by
      rcases hd0.eq_or_lt with h0 | h0
      · rw [← h0, Real.zero_rpow hα.ne']
      calc d = d ^ (1 : ℝ) := (Real.rpow_one d).symm
        _ ≤ d ^ α := Real.rpow_le_rpow_of_exponent_ge h0 (hd1.trans (min_le_right _ _)) hα1
    calc |f X - f Y| ≤ L * d := hf X hX Y hY (hd1.trans (min_le_left _ _))
      _ ≤ L * d ^ α := mul_le_mul_of_nonneg_left hdd hL
      _ ≤ (L + 2 * |B| * (ρ' ^ α)⁻¹) * d ^ α := by nlinarith
  · have h1 : ρ' ^ α ≤ d ^ α := Real.rpow_le_rpow hρ'0.le hd1.le hα.le
    have hB : |f X - f Y| ≤ 2 * |B| := by
      calc |f X - f Y| ≤ |f X| + |f Y| := abs_sub _ _
        _ ≤ |B| + |B| := add_le_add ((hb X hX).trans (le_abs_self B))
            ((hb Y hY).trans (le_abs_self B))
        _ = 2 * |B| := by ring
    have h2 : 2 * |B| ≤ 2 * |B| * (ρ' ^ α)⁻¹ * d ^ α := by
      rw [mul_assoc]
      have : 1 ≤ (ρ' ^ α)⁻¹ * d ^ α := by
        rw [inv_mul_eq_div, le_div_iff₀ hρα]
        simpa using h1
      nlinarith [abs_nonneg B]
    nlinarith [mul_nonneg hL hdα]

/-- **From a parabolically Hölder function to Tau Ceti's `C_b^{α,α/2}`.** A function that is
bounded and parabolically `α`-Hölder on `E × [t₁, t₁ + T]` defines an element of
`C_b^{α,α/2}(E × [0, T])` by `(x, t) ↦ F(x, t + t₁)`. -/
def holderSpaceOf {α : ℝ≥0} {T : ℝ} (t₁ : ℝ) (F : E × ℝ → ℝ) (hα : 0 < α)
    (hF : ParHolderOn α (univ ×ˢ Icc t₁ (t₁ + T)) F)
    (hFb : BddOn (univ ×ˢ Icc t₁ (t₁ + T)) F) :
    HolderSpace α (slab (E := E) 0 T) ℝ :=
  have hmem : ∀ p : slab (E := E) 0 T,
      ((p : ParabolicSpaceTime E).space, (p : ParabolicSpaceTime E).time + t₁) ∈
        univ ×ˢ Icc t₁ (t₁ + T) := fun p ↦
    ⟨mem_univ _, by linarith [(mem_slab.1 p.2).1], by linarith [(mem_slab.1 p.2).2]⟩
  have hdist : ∀ p q : slab (E := E) 0 T,
      parabolicDist ((p : ParabolicSpaceTime E).space, (p : ParabolicSpaceTime E).time + t₁)
        ((q : ParabolicSpaceTime E).space, (q : ParabolicSpaceTime E).time + t₁) ≤ dist p q :=
    fun p q ↦ by
      rw [Subtype.dist_eq, dist_eq]
      refine max_le ?_ ?_
      · simp [dist_eq_norm]
      · simp only [add_sub_add_right_eq_sub]
        exact le_add_of_nonneg_left dist_nonneg
  have hhol : ∃ C : ℝ≥0, HolderWith C α fun p : slab (E := E) 0 T ↦
      F ((p : ParabolicSpaceTime E).space, (p : ParabolicSpaceTime E).time + t₁) := by
    obtain ⟨C, hC0, hC⟩ := hF.exists_nonneg
    refine ⟨⟨C, hC0⟩, holderOnWith_univ.1 (HolderOnWith.of_dist_le fun p _ q _ ↦ ?_)⟩
    rw [Real.dist_eq]
    exact (hC _ (hmem p) _ (hmem q)).trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (parabolicDist_nonneg _ _) (hdist p q) α.2) hC0)
  have hcont : Continuous fun p : slab (E := E) 0 T ↦
      F ((p : ParabolicSpaceTime E).space, (p : ParabolicSpaceTime E).time + t₁) :=
    hhol.elim fun _ h ↦ h.continuous hα
  HolderSpace.ofBoundedContinuousFunction
    (BoundedContinuousFunction.mkOfBound ⟨_, hcont⟩ (2 * |hFb.choose|) fun p q ↦ by
      have h1 := hFb.choose_spec _ (hmem p)
      have h2 := hFb.choose_spec _ (hmem q)
      simp only [ContinuousMap.coe_mk, Real.dist_eq]
      calc _ ≤ |F _| + |F _| := abs_sub _ _
        _ ≤ |hFb.choose| + |hFb.choose| :=
            add_le_add (h1.trans (le_abs_self _)) (h2.trans (le_abs_self _))
        _ = _ := by ring)
    (hhol.elim fun C h ↦ ⟨C, h⟩)

@[simp]
theorem holderSpaceOf_apply {α : ℝ≥0} {T : ℝ} (t₁ : ℝ) (F : E × ℝ → ℝ) (hα : 0 < α)
    (hF : ParHolderOn α (univ ×ˢ Icc t₁ (t₁ + T)) F)
    (hFb : BddOn (univ ×ˢ Icc t₁ (t₁ + T)) F) (x : E) (t : Icc (0 : ℝ) T) :
    holderSpaceOf t₁ F hα hF hFb (slabMk x t) = F (x, t + t₁) := by
  simp [holderSpaceOf]

theorem holderSpaceOf_apply' {α : ℝ≥0} {T : ℝ} (t₁ : ℝ) (F : E × ℝ → ℝ) (hα : 0 < α)
    (hF : ParHolderOn α (univ ×ˢ Icc t₁ (t₁ + T)) F)
    (hFb : BddOn (univ ×ˢ Icc t₁ (t₁ + T)) F) (p : slab (E := E) 0 T) :
    holderSpaceOf t₁ F hα hF hFb p =
      F ((p : ParabolicSpaceTime E).space, (p : ParabolicSpaceTime E).time + t₁) := by
  conv_lhs => rw [← slabMk_space_slabTime p]
  rw [holderSpaceOf_apply, coe_slabTime]

end ReactionDiffusionLib.LamLou.Internal.ParabolicSchauder

end
