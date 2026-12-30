/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.Foundations.ComPrinSuperSub.ComPrinCompSysDomains
public import ReactionDiffusionLib.Competition.IsLVClassicalSolution
public import ReactionDiffusionLib.Foundations.ComPrinSuperSub.CompSysReactionShift

/-!
# Comparison for classical solutions of the Lotka–Volterra system

Bridge from `IsLVClassicalSolution` (curried, derivatives by `deriv`)
to the library's comparison principles for generalized sub- and super-pairs
(`compComparison_wholeLine`, `compComparison_rightHalf`, `compComparison_leftHalf`).

The library comparison asks the competitive structure for all real arguments, so it is applied to
the modified reactions `lvM₁ = z(1 − z) − a z⁺w⁺`, `lvM₂ = r(w(1 − w) − b z⁺w⁺)`, which agree with
the Lotka–Volterra reactions `lvR₁ = z(1 − z − aw)`, `lvR₂ = rw(1 − w − bz)` for `z, w ≥ 0`.
Nonnegativity and the bound `≤ 1` come first, from a scalar comparison (`scalar_comparisonD`,
obtained from the pair comparison with a decoupled first equation).

## Main definitions

* `lvR₁`, `lvR₂`: the reactions in the format of the comparison principles.

## Main statements

* `hasC21_of_isC12On`, `scalar_comparisonD`
* `lvClassical_mem_Icc`: `0 ≤ u, v ≤ 1` for data in `[0, 1]`
* `lvClassical_ge_subPair`, `lvClassical_le_superPair` (whole line),
  `lvClassical_ge_subPair_rightHalf`, `lvClassical_ge_subPair_leftHalf`
* `lvClassical_unique`
-/

@[expose] public section

namespace GirardinLam.Internal

open Set ReactionDiffusionLib ReactionDiffusionLib.Comparison

/-- The `u`-reaction `z(1 − z − aw)` in the format of the comparison principles. -/
def lvR₁ (a : ℝ) : ℝ × ℝ → ℝ → ℝ → ℝ := fun _ z w => z * (1 - z - a * w)

/-- The `v`-reaction `rw(1 − w − bz)` (`z` the value of `u`, `w` that of `v`). -/
def lvR₂ (r b : ℝ) : ℝ × ℝ → ℝ → ℝ → ℝ := fun _ z w => r * w * (1 - w - b * z)

/-- Modified `u`-reaction, competitive for all real arguments. -/
noncomputable def lvM₁ (a : ℝ) : ℝ × ℝ → ℝ → ℝ → ℝ :=
  fun _ z w => z * (1 - z) - a * max z 0 * max w 0

/-- Modified `v`-reaction, competitive for all real arguments. -/
noncomputable def lvM₂ (r b : ℝ) : ℝ × ℝ → ℝ → ℝ → ℝ :=
  fun _ z w => r * (w * (1 - w) - b * max z 0 * max w 0)

end GirardinLam.Internal

end

public section

namespace GirardinLam.Internal

open Set Filter Topology ReactionDiffusionLib ReactionDiffusionLib.Competition
  ReactionDiffusionLib.Comparison

variable {d r a b : ℝ}

theorem lvM₁_eq {p : ℝ × ℝ} {z w : ℝ} (hz : 0 ≤ z) (hw : 0 ≤ w) :
    lvM₁ a p z w = lvR₁ a p z w := by
  simp only [lvM₁, lvR₁, max_eq_left hz, max_eq_left hw]
  ring

theorem lvM₂_eq {p : ℝ × ℝ} {z w : ℝ} (hz : 0 ≤ z) (hw : 0 ≤ w) :
    lvM₂ r b p z w = lvR₂ r b p z w := by
  simp only [lvM₂, lvR₂, max_eq_left hz, max_eq_left hw]
  ring

theorem isCompetitive_lvM (ha : 0 ≤ a) (hr : 0 ≤ r) (hb : 0 ≤ b) (D : Set (ℝ × ℝ)) :
    IsCompetitive (lvM₁ a) (lvM₂ r b) D := by
  refine ⟨fun p _ z w w' hww => ?_, fun p _ z z' w hzz => ?_⟩
  · simp only [lvM₁]
    have h1 : max w 0 ≤ max w' 0 := max_le_max hww le_rfl
    have h2 : 0 ≤ a * max z 0 := mul_nonneg ha (le_max_right _ _)
    nlinarith [mul_le_mul_of_nonneg_left h1 h2]
  · simp only [lvM₂]
    have h1 : max z 0 ≤ max z' 0 := max_le_max hzz le_rfl
    have h2 : 0 ≤ b * max w 0 := mul_nonneg hb (le_max_right _ _)
    have h3 : b * max z 0 * max w 0 ≤ b * max z' 0 * max w 0 := by
      have := mul_le_mul_of_nonneg_left h1 h2
      linarith [show b * max z 0 * max w 0 = b * max w 0 * max z 0 by ring,
        show b * max z' 0 * max w 0 = b * max w 0 * max z' 0 by ring]
    exact mul_le_mul_of_nonneg_left (by linarith) hr

private theorem abs_max_sub_max_le (z z' : ℝ) : |max z 0 - max z' 0| ≤ |z - z'| :=
  abs_max_sub_max_le_abs z z' 0

private theorem lip_prod_max {M z z' w w' : ℝ} (hz : |z| ≤ M) (hw' : |w'| ≤ M) :
    |max z 0 * max w 0 - max z' 0 * max w' 0| ≤ M * (|z - z'| + |w - w'|) := by
  have hM : 0 ≤ M := (abs_nonneg _).trans hz
  have e : max z 0 * max w 0 - max z' 0 * max w' 0 =
      max z 0 * (max w 0 - max w' 0) + (max z 0 - max z' 0) * max w' 0 := by ring
  rw [e]
  have h1 : |max z 0| ≤ M := by
    rw [abs_of_nonneg (le_max_right _ _)]
    exact max_le ((le_abs_self z).trans hz) hM
  have h2 : |max w' 0| ≤ M := by
    rw [abs_of_nonneg (le_max_right _ _)]
    exact max_le ((le_abs_self w').trans hw') hM
  calc |max z 0 * (max w 0 - max w' 0) + (max z 0 - max z' 0) * max w' 0|
      ≤ |max z 0| * |max w 0 - max w' 0| + |max z 0 - max z' 0| * |max w' 0| := by
        rw [← abs_mul, ← abs_mul]; exact abs_add_le _ _
    _ ≤ M * |w - w'| + |z - z'| * M :=
        add_le_add (mul_le_mul h1 (abs_max_sub_max_le w w') (abs_nonneg _) hM)
          (mul_le_mul (abs_max_sub_max_le z z') h2 (abs_nonneg _) (abs_nonneg _))
    _ = M * (|z - z'| + |w - w'|) := by ring

private theorem lip_logistic {M z z' : ℝ} (hz : |z| ≤ M) (hz' : |z'| ≤ M) :
    |z * (1 - z) - z' * (1 - z')| ≤ (1 + 2 * M) * |z - z'| := by
  have e : z * (1 - z) - z' * (1 - z') = (z - z') * (1 - z - z') := by ring
  rw [e, abs_mul, mul_comm]
  refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
  calc |1 - z - z'| ≤ |1 - z| + |z'| := by
        rw [show 1 - z - z' = (1 - z) + -z' by ring]
        exact (abs_add_le _ _).trans (by rw [abs_neg])
    _ ≤ 1 + |z| + |z'| := by
        have := abs_sub (1 : ℝ) z
        rw [abs_one] at this
        linarith
    _ ≤ 1 + 2 * M := by linarith

theorem pairCoeffHyp_lvM (ha : 0 ≤ a) (hr : 0 ≤ r) (hb : 0 ≤ b) (D : Set (ℝ × ℝ)) :
    PairCoeffHyp (fun _ => 0) (fun _ => 0) (lvM₁ a) (lvM₂ r b) D := by
  refine ⟨fun _ => ⟨0, fun _ _ _ => by simp⟩, fun _ => ⟨0, fun _ _ _ => by simp⟩,
    fun M _ => ⟨1 + 2 * M + a * M, fun _ _ z z' w w' hz hz' hw hw' => ?_⟩,
    fun M _ => ⟨r * (1 + 2 * M + b * M), fun _ _ z z' w w' hz hz' hw hw' => ?_⟩⟩
  · simp only [lvM₁]
    have h1 := lip_logistic hz hz'
    have h2 := lip_prod_max (w := w) (z' := z') hz hw'
    have e : z * (1 - z) - a * max z 0 * max w 0 - (z' * (1 - z') - a * max z' 0 * max w' 0) =
        (z * (1 - z) - z' * (1 - z')) - a * (max z 0 * max w 0 - max z' 0 * max w' 0) := by
      ring
    rw [e]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_of_nonneg ha]
    have h3 := mul_le_mul_of_nonneg_left h2 ha
    have h4 : 0 ≤ |w - w'| := abs_nonneg _
    have h5 : 0 ≤ |z - z'| := abs_nonneg _
    nlinarith
  · simp only [lvM₂]
    have h1 := lip_logistic hw hw'
    have h2 := lip_prod_max (w := w) (z' := z') hz hw'
    have e : r * (w * (1 - w) - b * max z 0 * max w 0) -
        r * (w' * (1 - w') - b * max z' 0 * max w' 0) =
        r * ((w * (1 - w) - w' * (1 - w')) - b * (max z 0 * max w 0 - max z' 0 * max w' 0)) := by
      ring
    rw [e, abs_mul, abs_of_nonneg hr, mul_assoc]
    refine mul_le_mul_of_nonneg_left ((abs_sub _ _).trans ?_) hr
    rw [abs_mul, abs_of_nonneg hb]
    have h3 := mul_le_mul_of_nonneg_left h2 hb
    have h4 : 0 ≤ |w - w'| := abs_nonneg _
    have h5 : 0 ≤ |z - z'| := abs_nonneg _
    nlinarith

/-- `IsC12On` gives the `C^{2,1}` structure of the comparison principles. -/
theorem hasC21_of_isC12On {w : ℝ → ℝ → ℝ} {Q : Set (ℝ × ℝ)} (h : IsC12On w Q) :
    HasC21 (Function.uncurry w) (fun p => deriv (fun s => w s p.2) p.1)
      (fun p => deriv (w p.1) p.2) (fun p => deriv (deriv (w p.1)) p.2) Q := by
  obtain ⟨hd, hc, ht, hx, hxx⟩ := h
  exact ⟨fun p hp => (hd p hp).1.hasDerivAt, fun p hp => (hd p hp).2.1.hasDerivAt,
    fun p hp => (hd p hp).2.2.hasDerivAt, ht, hx, hxx⟩

/-- The constant function `k` is `C^{2,1}`. -/
theorem hasC21_const (k : ℝ) (O : Set (ℝ × ℝ)) :
    HasC21 (fun _ => k) (fun _ => 0) (fun _ => 0) (fun _ => 0) O :=
  ⟨fun _ _ => hasDerivAt_const _ _, fun _ _ => hasDerivAt_const _ _,
    fun _ _ => hasDerivAt_const _ _, continuousOn_const, continuousOn_const, continuousOn_const⟩

/-- **Scalar comparison with diffusion `D`** on `[t₀, T₁] × ℝ`, from the pair comparison with a
decoupled first equation. -/
theorem scalar_comparisonD {t₀ T₁ D : ℝ} (hD : 0 ≤ D) {f : ℝ × ℝ → ℝ → ℝ}
    {w₁ w₂ : ℝ × ℝ → ℝ}
    (hlip : ∀ M > (0 : ℝ), ∃ L : ℝ, ∀ p ∈ Ioi t₀ ×ˢ (univ : Set ℝ), ∀ z z' : ℝ, |z| ≤ M →
      |z'| ≤ M → |f p z - f p z'| ≤ L * |z - z'|)
    (hc₁ : ContinuousOn w₁ (Icc t₀ T₁ ×ˢ univ)) (hc₂ : ContinuousOn w₂ (Icc t₀ T₁ ×ˢ univ))
    (hM : ∃ M : ℝ, ∀ p ∈ Icc t₀ T₁ ×ˢ (univ : Set ℝ), |w₁ p| ≤ M ∧ |w₂ p| ≤ M)
    (hsub : IsGenSubD D (fun _ => 0) f w₁ (Ioi t₀ ×ˢ univ))
    (hsup : IsGenSuperD D (fun _ => 0) f w₂ (Ioi t₀ ×ˢ univ))
    (hinit : ∀ x, w₁ (t₀, x) ≤ w₂ (t₀, x)) :
    ∀ t ∈ Icc t₀ T₁, ∀ x, w₁ (t, x) ≤ w₂ (t, x) := by
  have hO : IsOpen (Ioi t₀ ×ˢ (univ : Set ℝ)) := isOpen_Ioi.prod isOpen_univ
  have h0sub : IsGenSubD 1 (fun _ => 0) (frozenV (fun _ _ _ => (0 : ℝ)) w₂) (fun _ => 0)
      (Ioi t₀ ×ˢ univ) :=
    isGenSubD_of_isClassicalSubD hO ⟨_, _, _, hasC21_const 0 _, fun p _ => by
      simp [parabolicOpD, frozenV]⟩
  have h0sup : IsGenSuperD 1 (fun _ => 0) (frozenV (fun _ _ _ => (0 : ℝ)) w₁) (fun _ => 0)
      (Ioi t₀ ×ˢ univ) :=
    isGenSuperD_of_isClassicalSuperD hO ⟨_, _, _, hasC21_const 0 _, fun p _ => by
      simp [parabolicOpD, frozenV]⟩
  have key := compComparison_wholeLine (t₀ := t₀) (T₁ := T₁) (d₁ := 1) (d₂ := D)
    (b₁ := fun _ => 0) (b₂ := fun _ => 0) (f₁ := fun _ _ _ => 0) (f₂ := fun p _ w => f p w)
    (u₁ := fun _ => 0) (v₁ := w₂) (u₂ := fun _ => 0) (v₂ := w₁) zero_le_one hD
    ⟨fun _ => ⟨0, fun _ _ _ => by simp⟩, fun _ => ⟨0, fun _ _ _ => by simp⟩,
      fun M _ => ⟨0, fun _ _ _ _ _ _ _ _ _ _ => by simp⟩,
      fun M hM => by
        obtain ⟨L, hL⟩ := hlip M hM
        refine ⟨max L 0, fun p hp z z' w w' _ _ hw hw' => ?_⟩
        refine (hL p hp w w' hw hw').trans ?_
        have := abs_nonneg (z - z')
        have := abs_nonneg (w - w')
        nlinarith [le_max_left L 0, le_max_right L 0]⟩
    ⟨fun _ _ _ _ _ _ => le_rfl, fun _ _ _ _ _ _ => le_rfl⟩
    continuousOn_const hc₂ continuousOn_const hc₁
    (by
      obtain ⟨M, hM⟩ := hM
      exact ⟨M, fun p hp => ⟨(abs_nonneg _).trans (hM p hp).1 |>.trans_eq' (by simp),
        (hM p hp).2, (abs_nonneg _).trans (hM p hp).1 |>.trans_eq' (by simp), (hM p hp).1⟩⟩)
    ⟨h0sub, hsup⟩ ⟨h0sup, hsub⟩ (fun x => ⟨le_rfl, hinit x⟩)
  exact fun t ht x => (key t ht x).2

/-- A `C^{2,1}` solution of `w_t − D w_xx = f(·, w)` is a generalized sub- and supersolution. -/
theorem isGenSubD_superD_of_eq {D : ℝ} {f : ℝ × ℝ → ℝ → ℝ} {w wt wx wxx : ℝ × ℝ → ℝ}
    {O : Set (ℝ × ℝ)} (hO : IsOpen O) (hw : HasC21 w wt wx wxx O)
    (heq : ∀ p ∈ O, wt p - D * wxx p = f p (w p)) :
    IsGenSubD D (fun _ => 0) f w O ∧ IsGenSuperD D (fun _ => 0) f w O := by
  refine ⟨isGenSubD_of_isClassicalSubD hO ⟨wt, wx, wxx, hw, fun p hp => ?_⟩,
    isGenSuperD_of_isClassicalSuperD hO ⟨wt, wx, wxx, hw, fun p hp => ?_⟩⟩ <;>
  · simp only [parabolicOpD]
    linarith [heq p hp]

/-- A constant `k` with `f(·, k) ≤ 0` is a generalized supersolution. -/
theorem isGenSuperD_const {D k : ℝ} {f : ℝ × ℝ → ℝ → ℝ} {O : Set (ℝ × ℝ)} (hO : IsOpen O)
    (hf : ∀ p ∈ O, f p k ≤ 0) : IsGenSuperD D (fun _ => 0) f (fun _ => k) O :=
  isGenSuperD_of_isClassicalSuperD hO ⟨_, _, _, hasC21_const k O, fun p hp => by
    simp only [parabolicOpD]; linarith [hf p hp]⟩

/-- A constant `k` with `f(·, k) ≥ 0` is a generalized subsolution. -/
theorem isGenSubD_const {D k : ℝ} {f : ℝ × ℝ → ℝ → ℝ} {O : Set (ℝ × ℝ)} (hO : IsOpen O)
    (hf : ∀ p ∈ O, 0 ≤ f p k) : IsGenSubD D (fun _ => 0) f (fun _ => k) O :=
  isGenSubD_of_isClassicalSubD hO ⟨_, _, _, hasC21_const k O, fun p hp => by
    simp only [parabolicOpD]; linarith [hf p hp]⟩

variable {u₀ v₀ : ℝ → ℝ} {u v : ℝ → ℝ → ℝ}

/-- The `C^{2,1}` structure and the two equations of a classical solution, uncurried. -/
theorem lvClassical_hasC21 (hsol : IsLVClassicalSolution d r a b u₀ v₀ u v) :
    HasC21 (Function.uncurry u) (fun p => deriv (fun s => u s p.2) p.1)
      (fun p => deriv (u p.1) p.2) (fun p => deriv (deriv (u p.1)) p.2) (Ioi 0 ×ˢ univ) ∧
    HasC21 (Function.uncurry v) (fun p => deriv (fun s => v s p.2) p.1)
      (fun p => deriv (v p.1) p.2) (fun p => deriv (deriv (v p.1)) p.2) (Ioi 0 ×ˢ univ) ∧
    (∀ p ∈ Ioi (0 : ℝ) ×ˢ (univ : Set ℝ), deriv (fun s => u s p.2) p.1 -
      1 * deriv (deriv (u p.1)) p.2 = u p.1 p.2 * (1 - u p.1 p.2 - a * v p.1 p.2)) ∧
    ∀ p ∈ Ioi (0 : ℝ) ×ˢ (univ : Set ℝ), deriv (fun s => v s p.2) p.1 -
      d * deriv (deriv (v p.1)) p.2 = r * v p.1 p.2 * (1 - v p.1 p.2 - b * u p.1 p.2) := by
  refine ⟨hasC21_of_isC12On hsol.2.2.1, hasC21_of_isC12On hsol.2.2.2.1, fun p hp => ?_,
    fun p hp => (hsol.2.2.2.2.2.2 p.1 hp.1 p.2).2⟩
  rw [one_mul]
  exact (hsol.2.2.2.2.2.2 p.1 hp.1 p.2).1

/-- **`0 ≤ u, v ≤ 1`** for data in `[0, 1]`. -/
theorem lvClassical_mem_Icc (hd : 0 < d) (hr : 0 < r) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hu₀I : ∀ x, u₀ x ∈ Icc (0 : ℝ) 1) (hv₀I : ∀ x, v₀ x ∈ Icc (0 : ℝ) 1)
    (hsol : IsLVClassicalSolution d r a b u₀ v₀ u v) :
    ∀ t, 0 ≤ t → ∀ x, u t x ∈ Icc (0 : ℝ) 1 ∧ v t x ∈ Icc (0 : ℝ) 1 := by
  obtain ⟨hU, hV, hUeq, hVeq⟩ := lvClassical_hasC21 hsol
  obtain ⟨M, hM⟩ := hsol.2.2.2.2.1
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0 le_rfl 0).1
  have hinit := hsol.2.2.2.2.2.1
  have hO : IsOpen (Ioi (0 : ℝ) ×ˢ (univ : Set ℝ)) := isOpen_Ioi.prod isOpen_univ
  have hcu : ∀ T, ContinuousOn (Function.uncurry u) (Icc 0 T ×ˢ univ) := fun T =>
    hsol.1.mono (prod_mono Icc_subset_Ici_self subset_rfl)
  have hcv : ∀ T, ContinuousOn (Function.uncurry v) (Icc 0 T ×ˢ univ) := fun T =>
    hsol.2.1.mono (prod_mono Icc_subset_Ici_self subset_rfl)
  have hMp : ∀ p ∈ Icc (0 : ℝ) 0 ×ˢ (univ : Set ℝ), True := fun _ _ => trivial
  clear hMp
  have hbdU : ∀ p : ℝ × ℝ, 0 ≤ p.1 → |u p.1 p.2| ≤ M := fun p hp => (hM _ hp _).1
  have hbdV : ∀ p : ℝ × ℝ, 0 ≤ p.1 → |v p.1 p.2| ≤ M := fun p hp => (hM _ hp _).2
  -- linear Lipschitz bound
  have hlin : ∀ (c : ℝ × ℝ → ℝ) (C : ℝ), (∀ p ∈ Ioi (0 : ℝ) ×ˢ (univ : Set ℝ), |c p| ≤ C) →
      ∀ M' > (0 : ℝ), ∃ L : ℝ, ∀ p ∈ Ioi (0 : ℝ) ×ˢ (univ : Set ℝ), ∀ z z' : ℝ, |z| ≤ M' →
        |z'| ≤ M' → |c p * z - c p * z'| ≤ L * |z - z'| := by
    intro c C hc M' _
    refine ⟨C, fun p hp z z' _ _ => ?_⟩
    rw [← mul_sub, abs_mul]
    exact mul_le_mul_of_nonneg_right (hc p hp) (abs_nonneg _)
  -- `u ≥ 0`
  have hu0 : ∀ t, 0 ≤ t → ∀ x, 0 ≤ u t x := by
    intro t ht x
    set c : ℝ × ℝ → ℝ := fun p => 1 - u p.1 p.2 - a * v p.1 p.2
    have hc : ∀ p ∈ Ioi (0 : ℝ) ×ˢ (univ : Set ℝ), |c p| ≤ 1 + M + a * M := by
      intro p hp
      have h1 := abs_le.1 (hbdU p (le_of_lt hp.1))
      have h2 := abs_le.1 (hbdV p (le_of_lt hp.1))
      have h3 := mul_le_mul_of_nonneg_left h2.2 ha
      have h4 := mul_le_mul_of_nonneg_left h2.1 ha
      rw [abs_le]; constructor <;> simp only [c] <;> nlinarith
    have := scalar_comparisonD (t₀ := 0) (T₁ := t) (D := 1) zero_le_one
      (f := fun p z => c p * z) (w₁ := fun _ => 0) (w₂ := Function.uncurry u)
      (hlin c _ hc) continuousOn_const (hcu t)
      ⟨M, fun p hp => ⟨by simp [hM0], hbdU p hp.1.1⟩⟩
      (isGenSubD_const hO fun p _ => by simp)
      (isGenSubD_superD_of_eq hO hU fun p hp => by
        rw [hUeq p hp]; change _ = c p * u p.1 p.2; simp only [c]; ring).2
      (fun x => by simpa [(hinit x).1] using (hu₀I x).1) t ⟨ht, le_rfl⟩ x
    simpa using this
  -- `v ≥ 0`
  have hv0 : ∀ t, 0 ≤ t → ∀ x, 0 ≤ v t x := by
    intro t ht x
    set c : ℝ × ℝ → ℝ := fun p => r * (1 - v p.1 p.2 - b * u p.1 p.2)
    have hc : ∀ p ∈ Ioi (0 : ℝ) ×ˢ (univ : Set ℝ), |c p| ≤ r * (1 + M + b * M) := by
      intro p hp
      have h1 := abs_le.1 (hbdU p (le_of_lt hp.1))
      have h2 := abs_le.1 (hbdV p (le_of_lt hp.1))
      have h3 := mul_le_mul_of_nonneg_left h1.2 hb
      have h4 := mul_le_mul_of_nonneg_left h1.1 hb
      simp only [c]
      rw [abs_mul, abs_of_pos hr]
      refine mul_le_mul_of_nonneg_left ?_ hr.le
      rw [abs_le]; constructor <;> nlinarith
    have := scalar_comparisonD (t₀ := 0) (T₁ := t) (D := d) hd.le
      (f := fun p z => c p * z) (w₁ := fun _ => 0) (w₂ := Function.uncurry v)
      (hlin c _ hc) continuousOn_const (hcv t)
      ⟨M, fun p hp => ⟨by simp [hM0], hbdV p hp.1.1⟩⟩
      (isGenSubD_const hO fun p _ => by simp)
      (isGenSubD_superD_of_eq hO hV fun p hp => by
        rw [hVeq p hp]; change _ = c p * v p.1 p.2; simp only [c]; ring).2
      (fun x => by simpa [(hinit x).2] using (hv₀I x).1) t ⟨ht, le_rfl⟩ x
    simpa using this
  -- `u ≤ 1`
  have hu1 : ∀ t, 0 ≤ t → ∀ x, u t x ≤ 1 := by
    intro t ht x
    set f : ℝ × ℝ → ℝ → ℝ := fun p z => z * (1 - z - a * v p.1 p.2)
    have hlip : ∀ M' > (0 : ℝ), ∃ L : ℝ, ∀ p ∈ Ioi (0 : ℝ) ×ˢ (univ : Set ℝ), ∀ z z' : ℝ,
        |z| ≤ M' → |z'| ≤ M' → |f p z - f p z'| ≤ L * |z - z'| := by
      intro M' _
      refine ⟨1 + 2 * M' + a * M, fun p hp z z' hz hz' => ?_⟩
      have hv := abs_le.1 (hbdV p (le_of_lt hp.1))
      have e : f p z - f p z' = (z - z') * (1 - z - z' - a * v p.1 p.2) := by
        simp only [f]; ring
      rw [e, abs_mul, mul_comm]
      refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
      have := abs_le.1 hz
      have := abs_le.1 hz'
      have h3 := mul_le_mul_of_nonneg_left hv.2 ha
      have h4 := mul_le_mul_of_nonneg_left hv.1 ha
      rw [abs_le]; constructor <;> nlinarith
    have := scalar_comparisonD (t₀ := 0) (T₁ := t) (D := 1) zero_le_one
      (f := f) (w₁ := Function.uncurry u) (w₂ := fun _ => 1) hlip (hcu t) continuousOn_const
      ⟨max M 1, fun p hp => ⟨(hbdU p hp.1.1).trans (le_max_left _ _), by simp⟩⟩
      (isGenSubD_superD_of_eq hO hU fun p hp => by rw [hUeq p hp]; rfl).1
      (isGenSuperD_const hO fun p hp => by
        simp only [f]
        have := mul_nonneg ha (hv0 p.1 (le_of_lt hp.1) p.2)
        linarith)
      (fun x => by simpa [(hinit x).1] using (hu₀I x).2) t ⟨ht, le_rfl⟩ x
    simpa using this
  -- `v ≤ 1`
  have hv1 : ∀ t, 0 ≤ t → ∀ x, v t x ≤ 1 := by
    intro t ht x
    set f : ℝ × ℝ → ℝ → ℝ := fun p z => r * z * (1 - z - b * u p.1 p.2)
    have hlip : ∀ M' > (0 : ℝ), ∃ L : ℝ, ∀ p ∈ Ioi (0 : ℝ) ×ˢ (univ : Set ℝ), ∀ z z' : ℝ,
        |z| ≤ M' → |z'| ≤ M' → |f p z - f p z'| ≤ L * |z - z'| := by
      intro M' _
      refine ⟨r * (1 + 2 * M' + b * M), fun p hp z z' hz hz' => ?_⟩
      have hu := abs_le.1 (hbdU p (le_of_lt hp.1))
      have e : f p z - f p z' = r * ((z - z') * (1 - z - z' - b * u p.1 p.2)) := by
        simp only [f]; ring
      rw [e, abs_mul, abs_of_pos hr, abs_mul, mul_assoc, mul_comm |z - z'|]
      refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)) hr.le
      have := abs_le.1 hz
      have := abs_le.1 hz'
      have h3 := mul_le_mul_of_nonneg_left hu.2 hb
      have h4 := mul_le_mul_of_nonneg_left hu.1 hb
      rw [abs_le]; constructor <;> nlinarith
    have := scalar_comparisonD (t₀ := 0) (T₁ := t) (D := d) hd.le
      (f := f) (w₁ := Function.uncurry v) (w₂ := fun _ => 1) hlip (hcv t) continuousOn_const
      ⟨max M 1, fun p hp => ⟨(hbdV p hp.1.1).trans (le_max_left _ _), by simp⟩⟩
      (isGenSubD_superD_of_eq hO hV fun p hp => by rw [hVeq p hp]; rfl).1
      (isGenSuperD_const hO fun p hp => by
        simp only [f]
        have := mul_nonneg (mul_nonneg hr.le hb) (hu0 p.1 (le_of_lt hp.1) p.2)
        nlinarith)
      (fun x => by simpa [(hinit x).2] using (hv₀I x).2) t ⟨ht, le_rfl⟩ x
    simpa using this
  exact fun t ht x => ⟨⟨hu0 t ht x, hu1 t ht x⟩, ⟨hv0 t ht x, hv1 t ht x⟩⟩

/-- The solution is a generalized sub- and super-pair of the modified system on every open
`O ⊆ (0, ∞) × ℝ`. -/
theorem lvClassical_pairs (hd : 0 < d) (hr : 0 < r) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hu₀I : ∀ x, u₀ x ∈ Icc (0 : ℝ) 1) (hv₀I : ∀ x, v₀ x ∈ Icc (0 : ℝ) 1)
    (hsol : IsLVClassicalSolution d r a b u₀ v₀ u v) {O : Set (ℝ × ℝ)} (hO : IsOpen O)
    (hOs : O ⊆ Ioi 0 ×ˢ univ) :
    IsGenSubPair 1 d (fun _ => 0) (fun _ => 0) (lvM₁ a) (lvM₂ r b) (Function.uncurry u)
      (Function.uncurry v) O ∧
    IsGenSuperPair 1 d (fun _ => 0) (fun _ => 0) (lvM₁ a) (lvM₂ r b) (Function.uncurry u)
      (Function.uncurry v) O := by
  obtain ⟨hU, hV, hUeq, hVeq⟩ := lvClassical_hasC21 hsol
  have hmem := lvClassical_mem_Icc hd hr ha hb hu₀I hv₀I hsol
  have hUs := isGenSubD_superD_of_eq (f := frozenV (lvM₁ a) (Function.uncurry v)) hO
    (hU.mono hOs) fun p hp => by
      have hp' := hOs hp
      rw [hUeq p hp']
      have h1 := hmem p.1 (le_of_lt hp'.1) p.2
      change _ = lvM₁ a p (u p.1 p.2) (v p.1 p.2)
      rw [lvM₁_eq h1.1.1 h1.2.1]
      rfl
  have hVs := isGenSubD_superD_of_eq (f := frozenU (lvM₂ r b) (Function.uncurry u)) hO
    (hV.mono hOs) fun p hp => by
      have hp' := hOs hp
      rw [hVeq p hp']
      have h1 := hmem p.1 (le_of_lt hp'.1) p.2
      change _ = lvM₂ r b p (u p.1 p.2) (v p.1 p.2)
      rw [lvM₂_eq h1.1.1 h1.2.1]
      rfl
  exact ⟨⟨hUs.1, hVs.2⟩, ⟨hUs.2, hVs.1⟩⟩

/-- A sub-pair of the Lotka–Volterra system with nonnegative components is a sub-pair of the
modified system. -/
theorem isGenSubPair_lvM {us vs : ℝ × ℝ → ℝ} {O : Set (ℝ × ℝ)}
    (h : IsGenSubPair 1 d (fun _ => 0) (fun _ => 0) (lvR₁ a) (lvR₂ r b) us vs O)
    (hnn : ∀ p ∈ O, 0 ≤ us p ∧ 0 ≤ vs p) :
    IsGenSubPair 1 d (fun _ => 0) (fun _ => 0) (lvM₁ a) (lvM₂ r b) us vs O :=
  ⟨IsGenSubD.of_reaction_le h.1 fun p hp =>
      le_of_eq (lvM₁_eq (hnn p hp).1 (hnn p hp).2).symm,
    IsGenSuperD.of_reaction_ge h.2 fun p hp => le_of_eq (lvM₂_eq (hnn p hp).1 (hnn p hp).2)⟩

/-- A super-pair of the Lotka–Volterra system with nonnegative components is a super-pair of
the modified system. -/
theorem isGenSuperPair_lvM {us vs : ℝ × ℝ → ℝ} {O : Set (ℝ × ℝ)}
    (h : IsGenSuperPair 1 d (fun _ => 0) (fun _ => 0) (lvR₁ a) (lvR₂ r b) us vs O)
    (hnn : ∀ p ∈ O, 0 ≤ us p ∧ 0 ≤ vs p) :
    IsGenSuperPair 1 d (fun _ => 0) (fun _ => 0) (lvM₁ a) (lvM₂ r b) us vs O :=
  ⟨IsGenSuperD.of_reaction_ge h.1 fun p hp => le_of_eq (lvM₁_eq (hnn p hp).1 (hnn p hp).2),
    IsGenSubD.of_reaction_le h.2 fun p hp =>
      le_of_eq (lvM₂_eq (hnn p hp).1 (hnn p hp).2).symm⟩

/-- **Order against a generalized sub-pair on the whole line** (lower `u`, upper `v`) from time
`t₀ ≥ 0` on. -/
theorem lvClassical_ge_subPair (hd : 0 < d) (hr : 0 < r) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hu₀I : ∀ x, u₀ x ∈ Icc (0 : ℝ) 1) (hv₀I : ∀ x, v₀ x ∈ Icc (0 : ℝ) 1)
    (hsol : IsLVClassicalSolution d r a b u₀ v₀ u v) {t₀ : ℝ} (ht₀ : 0 ≤ t₀)
    {us vs : ℝ × ℝ → ℝ}
    (hsub : IsGenSubPair 1 d (fun _ => 0) (fun _ => 0) (lvR₁ a) (lvR₂ r b) us vs
      (Ioi t₀ ×ˢ univ))
    (hcu : ContinuousOn us (Ici t₀ ×ˢ univ)) (hcv : ContinuousOn vs (Ici t₀ ×ˢ univ))
    (hbd : ∃ M : ℝ, ∀ p ∈ Ici t₀ ×ˢ (univ : Set ℝ), |us p| ≤ M ∧ |vs p| ≤ M)
    (hnn : ∀ p ∈ Ioi t₀ ×ˢ (univ : Set ℝ), 0 ≤ us p ∧ 0 ≤ vs p)
    (h0 : ∀ x, us (t₀, x) ≤ u t₀ x ∧ v t₀ x ≤ vs (t₀, x)) :
    ∀ t, t₀ ≤ t → ∀ x, us (t, x) ≤ u t x ∧ v t x ≤ vs (t, x) := by
  intro t ht x
  have hmem := lvClassical_mem_Icc hd hr ha hb hu₀I hv₀I hsol
  have hO : IsOpen (Ioi t₀ ×ˢ (univ : Set ℝ)) := isOpen_Ioi.prod isOpen_univ
  have hOs : Ioi t₀ ×ˢ (univ : Set ℝ) ⊆ Ioi 0 ×ˢ univ :=
    prod_mono (Ioi_subset_Ioi ht₀) subset_rfl
  obtain ⟨-, hsup⟩ := lvClassical_pairs hd hr ha hb hu₀I hv₀I hsol hO hOs
  obtain ⟨M, hM⟩ := hbd
  have hI : Icc t₀ t ×ˢ (univ : Set ℝ) ⊆ Ici t₀ ×ˢ univ :=
    prod_mono Icc_subset_Ici_self subset_rfl
  have hI0 : Icc t₀ t ×ˢ (univ : Set ℝ) ⊆ Ici 0 ×ˢ univ :=
    fun p hp => ⟨ht₀.trans hp.1.1, trivial⟩
  exact compComparison_wholeLine (t₀ := t₀) (T₁ := t) zero_le_one hd.le
    (pairCoeffHyp_lvM ha hr.le hb _) (isCompetitive_lvM ha hr.le hb _) (hcu.mono hI)
    (hcv.mono hI) (hsol.1.mono hI0) (hsol.2.1.mono hI0)
    ⟨max M 1, fun p hp => ⟨(hM p (hI hp)).1.trans (le_max_left _ _),
      (hM p (hI hp)).2.trans (le_max_left _ _),
      by
        have h1 := hmem p.1 (ht₀.trans hp.1.1) p.2
        exact (abs_le.2 ⟨by linarith [h1.1.1], h1.1.2⟩).trans (le_max_right _ _),
      by
        have h1 := hmem p.1 (ht₀.trans hp.1.1) p.2
        exact (abs_le.2 ⟨by linarith [h1.2.1], h1.2.2⟩).trans (le_max_right _ _)⟩⟩
    (isGenSubPair_lvM hsub hnn) hsup h0 t ⟨ht, le_rfl⟩ x

/-- **Order against a generalized super-pair on the whole line** (upper `u`, lower `v`). -/
theorem lvClassical_le_superPair (hd : 0 < d) (hr : 0 < r) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hu₀I : ∀ x, u₀ x ∈ Icc (0 : ℝ) 1) (hv₀I : ∀ x, v₀ x ∈ Icc (0 : ℝ) 1)
    (hsol : IsLVClassicalSolution d r a b u₀ v₀ u v) {t₀ : ℝ} (ht₀ : 0 ≤ t₀)
    {us vs : ℝ × ℝ → ℝ}
    (hsup : IsGenSuperPair 1 d (fun _ => 0) (fun _ => 0) (lvR₁ a) (lvR₂ r b) us vs
      (Ioi t₀ ×ˢ univ))
    (hcu : ContinuousOn us (Ici t₀ ×ˢ univ)) (hcv : ContinuousOn vs (Ici t₀ ×ˢ univ))
    (hbd : ∃ M : ℝ, ∀ p ∈ Ici t₀ ×ˢ (univ : Set ℝ), |us p| ≤ M ∧ |vs p| ≤ M)
    (hnn : ∀ p ∈ Ioi t₀ ×ˢ (univ : Set ℝ), 0 ≤ us p ∧ 0 ≤ vs p)
    (h0 : ∀ x, u t₀ x ≤ us (t₀, x) ∧ vs (t₀, x) ≤ v t₀ x) :
    ∀ t, t₀ ≤ t → ∀ x, u t x ≤ us (t, x) ∧ vs (t, x) ≤ v t x := by
  intro t ht x
  have hmem := lvClassical_mem_Icc hd hr ha hb hu₀I hv₀I hsol
  have hO : IsOpen (Ioi t₀ ×ˢ (univ : Set ℝ)) := isOpen_Ioi.prod isOpen_univ
  have hOs : Ioi t₀ ×ˢ (univ : Set ℝ) ⊆ Ioi 0 ×ˢ univ :=
    prod_mono (Ioi_subset_Ioi ht₀) subset_rfl
  obtain ⟨hsub, -⟩ := lvClassical_pairs hd hr ha hb hu₀I hv₀I hsol hO hOs
  obtain ⟨M, hM⟩ := hbd
  have hI : Icc t₀ t ×ˢ (univ : Set ℝ) ⊆ Ici t₀ ×ˢ univ :=
    prod_mono Icc_subset_Ici_self subset_rfl
  have hI0 : Icc t₀ t ×ˢ (univ : Set ℝ) ⊆ Ici 0 ×ˢ univ :=
    fun p hp => ⟨ht₀.trans hp.1.1, trivial⟩
  exact compComparison_wholeLine (t₀ := t₀) (T₁ := t) zero_le_one hd.le
    (pairCoeffHyp_lvM ha hr.le hb _) (isCompetitive_lvM ha hr.le hb _)
    (hsol.1.mono hI0) (hsol.2.1.mono hI0) (hcu.mono hI) (hcv.mono hI)
    ⟨max M 1, fun p hp => ⟨
      by
        have h1 := hmem p.1 (ht₀.trans hp.1.1) p.2
        exact (abs_le.2 ⟨by linarith [h1.1.1], h1.1.2⟩).trans (le_max_right _ _),
      by
        have h1 := hmem p.1 (ht₀.trans hp.1.1) p.2
        exact (abs_le.2 ⟨by linarith [h1.2.1], h1.2.2⟩).trans (le_max_right _ _),
      (hM p (hI hp)).1.trans (le_max_left _ _), (hM p (hI hp)).2.trans (le_max_left _ _)⟩⟩
    hsub (isGenSuperPair_lvM hsup hnn) h0 t ⟨ht, le_rfl⟩ x

/-- **Order against a generalized sub-pair on a moving right half-line** `{t > t₀, x > r₁(t)}`,
with the order at `t = t₀` and on `x = r₁(t)`. -/
theorem lvClassical_ge_subPair_rightHalf (hd : 0 < d) (hr : 0 < r) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hu₀I : ∀ x, u₀ x ∈ Icc (0 : ℝ) 1) (hv₀I : ∀ x, v₀ x ∈ Icc (0 : ℝ) 1)
    (hsol : IsLVClassicalSolution d r a b u₀ v₀ u v) {t₀ : ℝ} (ht₀ : 0 ≤ t₀) {r₁ : ℝ → ℝ}
    (hr₁ : ContinuousOn r₁ (Ici t₀)) {us vs : ℝ × ℝ → ℝ}
    (hsub : IsGenSubPair 1 d (fun _ => 0) (fun _ => 0) (lvR₁ a) (lvR₂ r b) us vs
      (openRightHalf t₀ r₁))
    (hcu : ContinuousOn us (closedRightHalf t₀ r₁)) (hcv : ContinuousOn vs (closedRightHalf t₀ r₁))
    (hbd : ∃ M : ℝ, ∀ p ∈ closedRightHalf t₀ r₁, |us p| ≤ M ∧ |vs p| ≤ M)
    (hnn : ∀ p ∈ openRightHalf t₀ r₁, 0 ≤ us p ∧ 0 ≤ vs p)
    (h0 : ∀ x, r₁ t₀ ≤ x → us (t₀, x) ≤ u t₀ x ∧ v t₀ x ≤ vs (t₀, x))
    (hbdry : ∀ t, t₀ ≤ t → us (t, r₁ t) ≤ u t (r₁ t) ∧ v t (r₁ t) ≤ vs (t, r₁ t)) :
    ∀ t, t₀ ≤ t → ∀ x, r₁ t ≤ x → us (t, x) ≤ u t x ∧ v t x ≤ vs (t, x) := by
  intro t ht x hx
  have hmem := lvClassical_mem_Icc hd hr ha hb hu₀I hv₀I hsol
  have hO := isOpen_openRightHalf hr₁
  have hOs : openRightHalf t₀ r₁ ⊆ Ioi 0 ×ˢ univ := fun p hp => ⟨ht₀.trans_lt hp.1, trivial⟩
  obtain ⟨-, hsup⟩ := lvClassical_pairs hd hr ha hb hu₀I hv₀I hsol hO hOs
  obtain ⟨M, hM⟩ := hbd
  have hI : closedRightHalf t₀ r₁ ∩ {p | p.1 ≤ t} ⊆ closedRightHalf t₀ r₁ := inter_subset_left
  have hI0 : closedRightHalf t₀ r₁ ∩ {p | p.1 ≤ t} ⊆ Ici 0 ×ˢ univ :=
    fun p hp => ⟨ht₀.trans hp.1.1, trivial⟩
  exact compComparison_rightHalf (t₀ := t₀) (T₁ := t) hr₁ zero_le_one hd.le
    (pairCoeffHyp_lvM ha hr.le hb _) (isCompetitive_lvM ha hr.le hb _) (hcu.mono hI)
    (hcv.mono hI) (hsol.1.mono hI0) (hsol.2.1.mono hI0)
    ⟨max M 1, fun p hp => ⟨(hM p (hI hp)).1.trans (le_max_left _ _),
      (hM p (hI hp)).2.trans (le_max_left _ _),
      by
        have h1 := hmem p.1 (ht₀.trans hp.1.1) p.2
        exact (abs_le.2 ⟨by linarith [h1.1.1], h1.1.2⟩).trans (le_max_right _ _),
      by
        have h1 := hmem p.1 (ht₀.trans hp.1.1) p.2
        exact (abs_le.2 ⟨by linarith [h1.2.1], h1.2.2⟩).trans (le_max_right _ _)⟩⟩
    (isGenSubPair_lvM hsub hnn) hsup h0 (fun s hs => hbdry s hs.1) (t, x) ⟨ht, hx⟩ le_rfl

/-- **Order against a generalized sub-pair on a moving left half-line** `{t > t₀, x < r₂(t)}`. -/
theorem lvClassical_ge_subPair_leftHalf (hd : 0 < d) (hr : 0 < r) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hu₀I : ∀ x, u₀ x ∈ Icc (0 : ℝ) 1) (hv₀I : ∀ x, v₀ x ∈ Icc (0 : ℝ) 1)
    (hsol : IsLVClassicalSolution d r a b u₀ v₀ u v) {t₀ : ℝ} (ht₀ : 0 ≤ t₀) {r₂ : ℝ → ℝ}
    (hr₂ : ContinuousOn r₂ (Ici t₀)) {us vs : ℝ × ℝ → ℝ}
    (hsub : IsGenSubPair 1 d (fun _ => 0) (fun _ => 0) (lvR₁ a) (lvR₂ r b) us vs
      (openLeftHalf t₀ r₂))
    (hcu : ContinuousOn us (closedLeftHalf t₀ r₂)) (hcv : ContinuousOn vs (closedLeftHalf t₀ r₂))
    (hbd : ∃ M : ℝ, ∀ p ∈ closedLeftHalf t₀ r₂, |us p| ≤ M ∧ |vs p| ≤ M)
    (hnn : ∀ p ∈ openLeftHalf t₀ r₂, 0 ≤ us p ∧ 0 ≤ vs p)
    (h0 : ∀ x, x ≤ r₂ t₀ → us (t₀, x) ≤ u t₀ x ∧ v t₀ x ≤ vs (t₀, x))
    (hbdry : ∀ t, t₀ ≤ t → us (t, r₂ t) ≤ u t (r₂ t) ∧ v t (r₂ t) ≤ vs (t, r₂ t)) :
    ∀ t, t₀ ≤ t → ∀ x, x ≤ r₂ t → us (t, x) ≤ u t x ∧ v t x ≤ vs (t, x) := by
  intro t ht x hx
  have hmem := lvClassical_mem_Icc hd hr ha hb hu₀I hv₀I hsol
  have hO := isOpen_openLeftHalf hr₂
  have hOs : openLeftHalf t₀ r₂ ⊆ Ioi 0 ×ˢ univ := fun p hp => ⟨ht₀.trans_lt hp.1, trivial⟩
  obtain ⟨-, hsup⟩ := lvClassical_pairs hd hr ha hb hu₀I hv₀I hsol hO hOs
  obtain ⟨M, hM⟩ := hbd
  have hI : closedLeftHalf t₀ r₂ ∩ {p | p.1 ≤ t} ⊆ closedLeftHalf t₀ r₂ := inter_subset_left
  have hI0 : closedLeftHalf t₀ r₂ ∩ {p | p.1 ≤ t} ⊆ Ici 0 ×ˢ univ :=
    fun p hp => ⟨ht₀.trans hp.1.1, trivial⟩
  exact compComparison_leftHalf (t₀ := t₀) (T₁ := t) hr₂ zero_le_one hd.le
    (pairCoeffHyp_lvM ha hr.le hb _) (isCompetitive_lvM ha hr.le hb _) (hcu.mono hI)
    (hcv.mono hI) (hsol.1.mono hI0) (hsol.2.1.mono hI0)
    ⟨max M 1, fun p hp => ⟨(hM p (hI hp)).1.trans (le_max_left _ _),
      (hM p (hI hp)).2.trans (le_max_left _ _),
      by
        have h1 := hmem p.1 (ht₀.trans hp.1.1) p.2
        exact (abs_le.2 ⟨by linarith [h1.1.1], h1.1.2⟩).trans (le_max_right _ _),
      by
        have h1 := hmem p.1 (ht₀.trans hp.1.1) p.2
        exact (abs_le.2 ⟨by linarith [h1.2.1], h1.2.2⟩).trans (le_max_right _ _)⟩⟩
    (isGenSubPair_lvM hsub hnn) hsup h0 (fun s hs => hbdry s hs.1) (t, x) ⟨ht, hx⟩ le_rfl

/-- **Uniqueness** of bounded classical solutions with data in `[0, 1]`. -/
theorem lvClassical_unique (hd : 0 < d) (hr : 0 < r) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hu₀I : ∀ x, u₀ x ∈ Icc (0 : ℝ) 1) (hv₀I : ∀ x, v₀ x ∈ Icc (0 : ℝ) 1)
    (hsol : IsLVClassicalSolution d r a b u₀ v₀ u v) {u' v' : ℝ → ℝ → ℝ}
    (hsol' : IsLVClassicalSolution d r a b u₀ v₀ u' v') :
    ∀ t, 0 ≤ t → ∀ x, u t x = u' t x ∧ v t x = v' t x := by
  intro t ht x
  have hO : IsOpen (Ioi (0 : ℝ) ×ˢ (univ : Set ℝ)) := isOpen_Ioi.prod isOpen_univ
  have hmem := lvClassical_mem_Icc hd hr ha hb hu₀I hv₀I hsol
  have hmem' := lvClassical_mem_Icc hd hr ha hb hu₀I hv₀I hsol'
  obtain ⟨hsub, hsup⟩ := lvClassical_pairs hd hr ha hb hu₀I hv₀I hsol hO subset_rfl
  obtain ⟨hsub', hsup'⟩ := lvClassical_pairs hd hr ha hb hu₀I hv₀I hsol' hO subset_rfl
  have hI0 : Icc 0 t ×ˢ (univ : Set ℝ) ⊆ Ici 0 ×ˢ univ :=
    prod_mono Icc_subset_Ici_self subset_rfl
  have hbd : ∀ p ∈ Icc 0 t ×ˢ (univ : Set ℝ), |u p.1 p.2| ≤ 1 ∧ |v p.1 p.2| ≤ 1 ∧
      |u' p.1 p.2| ≤ 1 ∧ |v' p.1 p.2| ≤ 1 := by
    intro p hp
    have h1 := hmem p.1 hp.1.1 p.2
    have h2 := hmem' p.1 hp.1.1 p.2
    exact ⟨abs_le.2 ⟨by linarith [h1.1.1], h1.1.2⟩, abs_le.2 ⟨by linarith [h1.2.1], h1.2.2⟩,
      abs_le.2 ⟨by linarith [h2.1.1], h2.1.2⟩, abs_le.2 ⟨by linarith [h2.2.1], h2.2.2⟩⟩
  have hi := hsol.2.2.2.2.2.1
  have hi' := hsol'.2.2.2.2.2.1
  have k1 := compComparison_wholeLine (t₀ := 0) (T₁ := t) zero_le_one hd.le
    (pairCoeffHyp_lvM ha hr.le hb _) (isCompetitive_lvM ha hr.le hb _)
    (hsol.1.mono hI0) (hsol.2.1.mono hI0) (hsol'.1.mono hI0) (hsol'.2.1.mono hI0)
    ⟨1, hbd⟩ hsub hsup' (fun y => ⟨by
      change u 0 y ≤ u' 0 y; rw [(hi y).1, (hi' y).1], by
      change v' 0 y ≤ v 0 y; rw [(hi y).2, (hi' y).2]⟩) t ⟨ht, le_rfl⟩ x
  have k2 := compComparison_wholeLine (t₀ := 0) (T₁ := t) zero_le_one hd.le
    (pairCoeffHyp_lvM ha hr.le hb _) (isCompetitive_lvM ha hr.le hb _)
    (hsol'.1.mono hI0) (hsol'.2.1.mono hI0) (hsol.1.mono hI0) (hsol.2.1.mono hI0)
    ⟨1, fun p hp => ⟨(hbd p hp).2.2.1, (hbd p hp).2.2.2, (hbd p hp).1, (hbd p hp).2.1⟩⟩
    hsub' hsup (fun y => ⟨by
      change u' 0 y ≤ u 0 y; rw [(hi y).1, (hi' y).1], by
      change v 0 y ≤ v' 0 y; rw [(hi y).2, (hi' y).2]⟩) t ⟨ht, le_rfl⟩ x
  exact ⟨le_antisymm k1.1 k2.1, le_antisymm k2.2 k1.2⟩

end GirardinLam.Internal

end
