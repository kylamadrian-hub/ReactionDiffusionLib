/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.Competition.Internal.Cauchy.Picard2

/-!
# Picard iteration for a system of `n` semilinear heat equations on `ℝ`

Let `δ i ≥ 0` be diffusion rates, `φ i` measurable data and `F u i` a source depending on the
vector `u = (u_1, …, u_n)` of functions of `(t, x)`. Under `PicardData F B Λ` (the source of
measurable functions is measurable, `|F u i| ≤ B`, and
`|F u i − F u' i| ≤ Λ ∑ⱼ |u j − u' j|` pointwise), the iterates (`picIter`)

`u_{k+1} i = G_{δᵢ t} ∗ φ i + ∫₀ᵗ G_{δᵢ(t−τ)} ∗ F u_k i`

are jointly measurable, vanish for `t ≤ 0`, and satisfy
`|u_{k+1} i − u_k i| ≤ B (nΛ)^k t^{k+1}/(k+1)!` (`picIter_diff_le`). They converge pointwise to
`picLim`, which is measurable and solves the Duhamel system (`picLim_duhamel`). The kernel
operators `lvConv`, `lvDuh` and the one-step estimate `lv_step` are those of the two-species
development.
-/

public section

open ReactionDiffusionLib.Cauchy

namespace ReactionDiffusionLib.Competition.Internal.N

open Set Filter Topology MeasureTheory ReactionDiffusionLib.Competition.Internal.Cauchy

variable {n : ℕ}

/-- Hypotheses on the source of a system: measurability, a uniform bound `B`, and a pointwise
Lipschitz bound with constant `Λ` in the `ℓ¹`-distance of the components. -/
structure PicardData (F : (Fin n → ℝ × ℝ → ℝ) → Fin n → ℝ × ℝ → ℝ) (B Λ : ℝ) : Prop where
  /-- The source of a measurable vector is measurable. -/
  measurable : ∀ u, (∀ j, Measurable (u j)) → ∀ i, Measurable (F u i)
  /-- The source is bounded by `B`. -/
  bound : ∀ u i q, |F u i q| ≤ B
  /-- The source is Lipschitz in the vector of values at the same point. -/
  lip : ∀ u u' i q, |F u i q - F u' i q| ≤ Λ * ∑ j, |u j q - u' j q|
  /-- The Lipschitz constant is nonnegative. -/
  lip_nonneg : 0 ≤ Λ

/-- The Picard iterates of the system with diffusion rates `δ`, data `φ` and source `F`. -/
@[expose] noncomputable def picIter (δ : Fin n → ℝ) (φ : Fin n → ℝ → ℝ)
    (F : (Fin n → ℝ × ℝ → ℝ) → Fin n → ℝ × ℝ → ℝ) : ℕ → Fin n → ℝ × ℝ → ℝ
  | 0 => fun i q => lvConv (δ i) q.1 (φ i) q.2
  | k + 1 => fun i q =>
    lvConv (δ i) q.1 (φ i) q.2 + lvDuh (δ i) (F (picIter δ φ F k) i) q.1 q.2

variable {δ : Fin n → ℝ} {φ : Fin n → ℝ → ℝ} {F : (Fin n → ℝ × ℝ → ℝ) → Fin n → ℝ × ℝ → ℝ}
  {B Λ : ℝ}

lemma picIter_succ_apply (k : ℕ) (i : Fin n) (q : ℝ × ℝ) :
    picIter δ φ F (k + 1) i q =
      lvConv (δ i) q.1 (φ i) q.2 + lvDuh (δ i) (F (picIter δ φ F k) i) q.1 q.2 := rfl

lemma picIter_measurable (hF : PicardData F B Λ) (hδ : ∀ i, 0 ≤ δ i)
    (hφ : ∀ i, Measurable (φ i)) (k : ℕ) (i : Fin n) : Measurable (picIter δ φ F k i) := by
  induction k generalizing i with
  | zero => exact lv_conv_measurable (δ i) (hφ i)
  | succ k ih =>
    exact (lv_conv_measurable (δ i) (hφ i)).add
      (lv_duh_measurable (hδ i) (hF.measurable _ ih i))

lemma picIter_of_nonpos (hδ : ∀ i, 0 ≤ δ i) (k : ℕ) (i : Fin n) {q : ℝ × ℝ} (hq : q.1 ≤ 0) :
    picIter δ φ F k i q = 0 := by
  cases k with
  | zero => exact lv_conv_of_nonpos (hδ i) hq _ _
  | succ k =>
    simp only [picIter]
    rw [lv_conv_of_nonpos (hδ i) hq, lv_duh_of_nonpos (hδ i) hq, add_zero]

/-- **Contraction estimate** for every component, `t ≥ 0`. -/
lemma picIter_diff_le (hF : PicardData F B Λ) (hδ : ∀ i, 0 ≤ δ i)
    (hφ : ∀ i, Measurable (φ i)) (k : ℕ) :
    ∀ t, 0 ≤ t → ∀ x i,
      |picIter δ φ F (k + 1) i (t, x) - picIter δ φ F k i (t, x)| ≤
        B * (n * Λ) ^ k * t ^ (k + 1) / (Nat.factorial (k + 1) : ℝ) := by
  have hm := picIter_measurable hF hδ hφ
  induction k with
  | zero =>
    intro t ht x i
    simp only [picIter, add_sub_cancel_left, pow_zero, mul_one, zero_add, Nat.factorial_one,
      Nat.cast_one, div_one, pow_one]
    exact lv_duh_abs_le (hF.bound _ i) ht x
  | succ k ih =>
    intro t ht x i
    rw [picIter_succ_apply (k := k + 1), picIter_succ_apply (k := k), add_sub_add_left_eq_sub]
    refine lv_step (δ := δ i) (B := B) (L := n * Λ) k (hF.measurable _ (hm (k + 1)) i)
      (hF.measurable _ (hm k) i) (hF.bound _ i) (hF.bound _ i)
      (fun τ z hτ => (hF.lip _ _ i (τ, z)).trans ?_) ht x
    calc Λ * ∑ j, |picIter δ φ F (k + 1) j (τ, z) - picIter δ φ F k j (τ, z)|
        ≤ Λ * ∑ _j : Fin n, B * (n * Λ) ^ k * τ ^ (k + 1) / (Nat.factorial (k + 1) : ℝ) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => ih τ hτ z j) hF.lip_nonneg
      _ = n * Λ * (B * (n * Λ) ^ k * τ ^ (k + 1) / (Nat.factorial (k + 1) : ℝ)) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          ring

/-- The limit of the Picard iterates. -/
@[expose] noncomputable def picLim (δ : Fin n → ℝ) (φ : Fin n → ℝ → ℝ)
    (F : (Fin n → ℝ × ℝ → ℝ) → Fin n → ℝ × ℝ → ℝ) (i : Fin n) (q : ℝ × ℝ) : ℝ :=
  picIter δ φ F 0 i q + ∑' k, (picIter δ φ F (k + 1) i q - picIter δ φ F k i q)

lemma picIter_tendsto (hF : PicardData F B Λ) (hδ : ∀ i, 0 ≤ δ i)
    (hφ : ∀ i, Measurable (φ i)) (i : Fin n) (q : ℝ × ℝ) :
    Tendsto (fun k => picIter δ φ F k i q) atTop (𝓝 (picLim δ φ F i q)) := by
  obtain ⟨t, x⟩ := q
  refine lv_tendsto_of_summable (f := fun k => picIter δ φ F k i (t, x)) ?_
  rcases le_or_gt t 0 with hq | hq
  · have h0 := fun k => picIter_of_nonpos (φ := φ) (F := F) hδ k i (q := (t, x)) hq
    simp only [h0, sub_self]
    exact summable_zero
  · have hB : 0 ≤ B := (abs_nonneg _).trans (hF.bound (fun _ _ => 0) i (0, 0))
    exact lv_summable (f := fun k => picIter δ φ F k i (t, x)) hB
      (mul_nonneg (Nat.cast_nonneg n) hF.lip_nonneg) hq.le
      fun k => picIter_diff_le hF hδ hφ k t hq.le x i

lemma picLim_measurable (hF : PicardData F B Λ) (hδ : ∀ i, 0 ≤ δ i)
    (hφ : ∀ i, Measurable (φ i)) (i : Fin n) : Measurable (picLim δ φ F i) :=
  measurable_of_tendsto_metrizable (fun k => picIter_measurable hF hδ hφ k i)
    (tendsto_pi_nhds.2 fun q => picIter_tendsto hF hδ hφ i q)

/-- **The limit solves the Duhamel system** (for every `t`). -/
theorem picLim_duhamel (hF : PicardData F B Λ) (hδ : ∀ i, 0 ≤ δ i)
    (hφ : ∀ i, Measurable (φ i)) (i : Fin n) (t x : ℝ) :
    picLim δ φ F i (t, x) = lvConv (δ i) t (φ i) x + lvDuh (δ i) (F (picLim δ φ F) i) t x := by
  have hlim := picIter_tendsto hF hδ hφ
  have hFlim : ∀ q, Tendsto (fun k => F (picIter δ φ F k) i q) atTop
      (𝓝 (F (picLim δ φ F) i q)) := by
    intro q
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hj : ∀ j, Tendsto (fun k => |picIter δ φ F k j q - picLim δ φ F j q|) atTop (𝓝 0) :=
      fun j => by
        have h := ((hlim j q).sub_const (picLim δ φ F j q)).abs
        rwa [sub_self, abs_zero] at h
    have hs := (tendsto_finsetSum Finset.univ fun j _ => hj j).const_mul Λ
    rw [Finset.sum_const_zero, mul_zero] at hs
    exact squeeze_zero (fun k => norm_nonneg _) (fun k => hF.lip _ _ i q) hs
  have hd := lv_duh_tendsto (δ := δ i) (fun k => hF.measurable _ (picIter_measurable hF hδ hφ k) i)
    (fun k => hF.bound _ i) hFlim t x
  have h1 := (tendsto_add_atTop_iff_nat 1).2 (hlim i (t, x))
  exact tendsto_nhds_unique h1 (hd.const_add (lvConv (δ i) t (φ i) x))

end ReactionDiffusionLib.Competition.Internal.N

end
