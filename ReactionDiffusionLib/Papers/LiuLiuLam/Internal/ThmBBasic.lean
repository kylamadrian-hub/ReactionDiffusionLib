/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.Papers.LiuLiuLam.III.IsSolution
public import ReactionDiffusionLib.Papers.GirardinLam.Internal.LVComparison
public import ReactionDiffusionLib.Papers.GirardinLam.Internal.LVPositivity

/-!
# Theorem B, basic tools: comparison on closed domains, bounds, positivity

Q. Liu, S. Liu, K.-Y. Lam, *Stacked invasion waves in a competition–diffusion model with three
species* (arXiv:1910.04217v2), Theorem B, p. 6. Tools for the proof:

* `scalar_comparisonD_closed`: comparison for a scalar equation with diffusion `D` on an open set
  `Dm` with closed hull `C` (from the pair comparison `compComparison_of_closed` with a decoupled
  first equation, as `GirardinLam.Internal.scalar_comparisonD`);
* `lvn_mem_Icc`: every component of a classical solution of the `n`-species system with data in
  `[0, 1]` stays in `[0, 1]` (`Aᵢᵢ = 1`, `Aᵢⱼ ≥ 0`);
* `hasC21_rescale_Ioi`, `lvn_pos`: `uᵢ > 0` for `t > 0` if `u_{i,0} ≢ 0` (rescaling of space
  and the Gaussian barrier of `GirardinLam.Internal.pos_propagates_halfSpace`).
-/

public section

namespace LiuLiuLam.Internal.ThmB

open Set Filter Topology Real ReactionDiffusionLib ReactionDiffusionLib.Competition
  ReactionDiffusionLib.Comparison GirardinLam.Internal

/-- **Scalar comparison with diffusion `D`** on an open set `Dm ⊆ {t > t₀}` with closed hull
`C`: a sub- and a supersolution ordered on `C \ Dm` (up to time `T₁`) are ordered on `C`. -/
theorem scalar_comparisonD_closed {t₀ T₁ D : ℝ} (hD : 0 ≤ D) {Dm C : Set (ℝ × ℝ)}
    (hDo : IsOpen Dm) (hDt : Dm ⊆ {p | t₀ < p.1}) (hDC : Dm ⊆ C) (hC : IsClosed C)
    {f : ℝ × ℝ → ℝ → ℝ} {w₁ w₂ : ℝ × ℝ → ℝ}
    (hlip : ∀ M > (0 : ℝ), ∃ L : ℝ, ∀ p ∈ Dm, ∀ z z' : ℝ, |z| ≤ M →
      |z'| ≤ M → |f p z - f p z'| ≤ L * |z - z'|)
    (hc₁ : ContinuousOn w₁ (C ∩ {p | p.1 ≤ T₁})) (hc₂ : ContinuousOn w₂ (C ∩ {p | p.1 ≤ T₁}))
    (hM : ∃ M : ℝ, ∀ p ∈ C ∩ {p | p.1 ≤ T₁}, |w₁ p| ≤ M ∧ |w₂ p| ≤ M)
    (hsub : IsGenSubD D (fun _ => 0) f w₁ Dm) (hsup : IsGenSuperD D (fun _ => 0) f w₂ Dm)
    (hbd : ∀ p ∈ C, p ∉ Dm → p.1 ≤ T₁ → w₁ p ≤ w₂ p) :
    ∀ p ∈ C, p.1 ≤ T₁ → w₁ p ≤ w₂ p := by
  have h0sub : IsGenSubD 1 (fun _ => 0) (frozenV (fun _ _ _ => (0 : ℝ)) w₂) (fun _ => 0) Dm :=
    isGenSubD_of_isClassicalSubD hDo ⟨_, _, _, hasC21_const 0 _, fun p _ => by
      simp [parabolicOpD, frozenV]⟩
  have h0sup : IsGenSuperD 1 (fun _ => 0) (frozenV (fun _ _ _ => (0 : ℝ)) w₁) (fun _ => 0) Dm :=
    isGenSuperD_of_isClassicalSuperD hDo ⟨_, _, _, hasC21_const 0 _, fun p _ => by
      simp [parabolicOpD, frozenV]⟩
  have key := compComparison_of_closed (t₀ := t₀) (T₁ := T₁) (d₁ := 1) (d₂ := D)
    (b₁ := fun _ => 0) (b₂ := fun _ => 0) (f₁ := fun _ _ _ => 0) (f₂ := fun p _ w => f p w)
    (u₁ := fun _ => 0) (v₁ := w₂) (u₂ := fun _ => 0) (v₂ := w₁) hDo hDt hDC hC zero_le_one hD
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
    ⟨h0sub, hsup⟩ ⟨h0sup, hsub⟩ (fun p hp hpD hpT => ⟨le_rfl, hbd p hp hpD hpT⟩)
  exact fun p hp hpT => (key p hp hpT).2

/-- Lipschitz bound of the logistic reaction `ρ z (g − z)` for `|g| ≤ G`. -/
theorem lip_logisticG {ρ G M g z z' : ℝ} (hG : |g| ≤ G) (hz : |z| ≤ M) (hz' : |z'| ≤ M) :
    |ρ * z * (g - z) - ρ * z' * (g - z')| ≤ |ρ| * (G + 2 * M) * |z - z'| := by
  have e : ρ * z * (g - z) - ρ * z' * (g - z') = ρ * (g - z - z') * (z - z') := by ring
  rw [e, abs_mul, abs_mul]
  refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (abs_nonneg _))
    (abs_nonneg _)
  calc |g - z - z'| ≤ |g| + |z| + |z'| := by
        have := abs_sub (g - z) z'; have := abs_sub g z; linarith
    _ ≤ G + 2 * M := by linarith

variable {n : ℕ} {d r : Fin n → ℝ} {A : Fin n → Fin n → ℝ} {u₀ : Fin n → ℝ → ℝ}
  {u : Fin n → ℝ → ℝ → ℝ}

/-- The `C^{2,1}` structure of a component, uncurried. -/
theorem lvn_hasC21 (hsol : IsLVnClassicalSolution d r A u₀ u) (i : Fin n) :
    HasC21 (Function.uncurry (u i)) (fun p => deriv (fun s => u i s p.2) p.1)
      (fun p => deriv (u i p.1) p.2) (fun p => deriv (deriv (u i p.1)) p.2)
      (Ioi 0 ×ˢ univ) :=
  hasC21_of_isC12On (hsol i).2.1

/-- A uniform bound for all components on `t ≥ 0`. -/
theorem lvn_bound (hsol : IsLVnClassicalSolution d r A u₀ u) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ i, ∀ t, 0 ≤ t → ∀ x, |u i t x| ≤ M := by
  choose M hM using fun i => (hsol i).2.2.1
  refine ⟨∑ i, |M i|, Finset.sum_nonneg fun i _ => abs_nonneg _, fun i t ht x => ?_⟩
  exact (hM i t ht x).trans ((le_abs_self _).trans
    (Finset.single_le_sum (f := fun i => |M i|) (fun j _ => abs_nonneg _) (Finset.mem_univ i)))

/-- The coefficient `g = 1 − Σⱼ Aᵢⱼuⱼ + uᵢ` of the logistic form `uᵢ(g − uᵢ)`. -/
noncomputable def coefG (A : Fin n → Fin n → ℝ) (u : Fin n → ℝ → ℝ → ℝ) (i : Fin n) :
    ℝ × ℝ → ℝ :=
  fun p => 1 - ∑ j, A i j * u j p.1 p.2 + u i p.1 p.2

theorem abs_coefG_le (hsol : IsLVnClassicalSolution d r A u₀ u) :
    ∃ G : ℝ, ∀ i, ∀ p : ℝ × ℝ, 0 ≤ p.1 → |coefG A u i p| ≤ G := by
  obtain ⟨M, hM0, hM⟩ := lvn_bound hsol
  refine ⟨1 + (∑ i, ∑ j, |A i j|) * M + M, fun i p hp => ?_⟩
  have h1 : |∑ j, A i j * u j p.1 p.2| ≤ (∑ j, |A i j|) * M := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun j _ => ?_
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hM j p.1 hp p.2) (abs_nonneg _)
  have h2 : (∑ j, |A i j|) ≤ ∑ i, ∑ j, |A i j| :=
    Finset.single_le_sum (f := fun i => ∑ j, |A i j|)
      (fun k _ => Finset.sum_nonneg fun j _ => abs_nonneg _) (Finset.mem_univ i)
  have h3 := mul_le_mul_of_nonneg_right h2 hM0
  simp only [coefG]
  have := abs_sub (1 - ∑ j, A i j * u j p.1 p.2) (-u i p.1 p.2)
  have h4 := abs_sub (1 : ℝ) (∑ j, A i j * u j p.1 p.2)
  rw [sub_neg_eq_add, abs_neg] at this
  have := hM i p.1 hp p.2
  simp only [abs_one] at h4
  linarith

/-- The equation of the `i`-th component in logistic form. -/
theorem lvn_eq_logistic (hsol : IsLVnClassicalSolution d r A u₀ u) (i : Fin n) :
    ∀ p ∈ Ioi (0 : ℝ) ×ˢ (univ : Set ℝ), deriv (fun s => u i s p.2) p.1 -
      d i * deriv (deriv (u i p.1)) p.2 =
      r i * u i p.1 p.2 * (coefG A u i p - u i p.1 p.2) := by
  intro p hp
  rw [(hsol i).2.2.2.2 p.1 hp.1 p.2]
  simp only [coefG]
  ring

/-- **Bounds `0 ≤ uᵢ ≤ 1`** for data in `[0, 1]`, `Aᵢᵢ = 1`, `Aᵢⱼ ≥ 0`. -/
theorem lvn_mem_Icc (hd : ∀ i, 0 < d i) (hr : ∀ i, 0 < r i) (hA : ∀ i j, 0 ≤ A i j)
    (hAii : ∀ i, A i i = 1)
    (hu₀ : ∀ i x, u₀ i x ∈ Icc (0 : ℝ) 1) (hsol : IsLVnClassicalSolution d r A u₀ u) :
    ∀ i, ∀ t, 0 ≤ t → ∀ x, u i t x ∈ Icc (0 : ℝ) 1 := by
  obtain ⟨M, hM0, hM⟩ := lvn_bound hsol
  obtain ⟨G, hG⟩ := abs_coefG_le hsol
  have hO : IsOpen (Ioi (0 : ℝ) ×ˢ (univ : Set ℝ)) := isOpen_Ioi.prod isOpen_univ
  -- the scalar comparison for component `i`, with constant `k` below or above
  have hcmp : ∀ i : Fin n, ∀ T : ℝ, ∀ (w₁ w₂ : ℝ × ℝ → ℝ),
      ContinuousOn w₁ (Icc 0 T ×ˢ univ) → ContinuousOn w₂ (Icc 0 T ×ˢ univ) →
      (∃ M : ℝ, ∀ p ∈ Icc 0 T ×ˢ (univ : Set ℝ), |w₁ p| ≤ M ∧ |w₂ p| ≤ M) →
      IsGenSubD (d i) (fun _ => 0) (fun p z => r i * z * (coefG A u i p - z)) w₁
        (Ioi 0 ×ˢ univ) →
      IsGenSuperD (d i) (fun _ => 0) (fun p z => r i * z * (coefG A u i p - z)) w₂
        (Ioi 0 ×ˢ univ) →
      (∀ x, w₁ (0, x) ≤ w₂ (0, x)) → ∀ t ∈ Icc 0 T, ∀ x, w₁ (t, x) ≤ w₂ (t, x) :=
    fun i T w₁ w₂ hc₁ hc₂ hMb hsub hsup hinit =>
      scalar_comparisonD (f := fun p z => r i * z * (coefG A u i p - z)) (hd i).le
        (fun M' _ => ⟨|r i| * (G + 2 * M'), fun p hp z z' hz hz' =>
        lip_logisticG (hG i p hp.1.le) hz hz'⟩) hc₁ hc₂ hMb hsub hsup hinit
  have hU : ∀ i, IsGenSubD (d i) (fun _ => 0) (fun p z => r i * z * (coefG A u i p - z))
      (Function.uncurry (u i)) (Ioi 0 ×ˢ univ) ∧
      IsGenSuperD (d i) (fun _ => 0) (fun p z => r i * z * (coefG A u i p - z))
      (Function.uncurry (u i)) (Ioi 0 ×ˢ univ) := fun i =>
    isGenSubD_superD_of_eq hO (lvn_hasC21 hsol i) (lvn_eq_logistic hsol i)
  have hcu : ∀ i T, ContinuousOn (Function.uncurry (u i)) (Icc 0 T ×ˢ univ) := fun i T =>
    (hsol i).1.mono (prod_mono Icc_subset_Ici_self subset_rfl)
  -- nonnegativity
  have hnn : ∀ i, ∀ t, 0 ≤ t → ∀ x, 0 ≤ u i t x := by
    intro i t ht x
    have h0 : IsGenSubD (d i) (fun _ => 0) (fun p z => r i * z * (coefG A u i p - z))
        (fun _ => 0) (Ioi 0 ×ˢ univ) := isGenSubD_const hO fun p _ => by simp
    exact hcmp i t _ _ continuousOn_const (hcu i t)
      ⟨M, fun p hp => ⟨by simpa using hM0, hM i p.1 hp.1.1 p.2⟩⟩ h0 (hU i).2
      (fun x => by
        change (0 : ℝ) ≤ u i 0 x
        rw [(hsol i).2.2.2.1 x]; exact (hu₀ i x).1) t ⟨ht, le_rfl⟩ x
  -- the coefficient is at most `1`
  have hg1 : ∀ i, ∀ p : ℝ × ℝ, 0 ≤ p.1 → coefG A u i p ≤ 1 := by
    intro i p hp
    have : A i i * u i p.1 p.2 ≤ ∑ j, A i j * u j p.1 p.2 :=
      Finset.single_le_sum (f := fun j => A i j * u j p.1 p.2)
        (fun j _ => mul_nonneg (hA i j) (hnn j p.1 hp p.2)) (Finset.mem_univ i)
    rw [hAii, one_mul] at this
    simp only [coefG]
    linarith
  intro i t ht x
  refine ⟨hnn i t ht x, ?_⟩
  have h1 : IsGenSuperD (d i) (fun _ => 0) (fun p z => r i * z * (coefG A u i p - z))
      (fun _ => 1) (Ioi 0 ×ˢ univ) := isGenSuperD_const hO fun p hp => by
    have := hg1 i p hp.1.le
    have hr := (hr i).le
    nlinarith
  exact hcmp i t _ _ (hcu i t) continuousOn_const
    ⟨max M 1, fun p hp => ⟨(hM i p.1 hp.1.1 p.2).trans (le_max_left _ _), by
      simp⟩⟩ (hU i).1 h1
    (fun x => by
      change u i 0 x ≤ 1
      rw [(hsol i).2.2.2.1 x]; exact (hu₀ i x).2) t ⟨ht, le_rfl⟩ x

/-- Rescaling of space `y = s x` preserves `C^{2,1}` on a half-space `{t > t₀}`. -/
theorem hasC21_rescale_Ioi {w wt wy wyy : ℝ × ℝ → ℝ} {t₀ : ℝ} (s : ℝ)
    (hw : HasC21 w wt wy wyy (Ioi t₀ ×ˢ univ)) :
    HasC21 (fun p => w (p.1, s * p.2)) (fun p => wt (p.1, s * p.2))
      (fun p => s * wy (p.1, s * p.2)) (fun p => s * (s * wyy (p.1, s * p.2)))
      (Ioi t₀ ×ˢ univ) := by
  have hφ : Continuous fun p : ℝ × ℝ => (p.1, s * p.2) := by fun_prop
  have hmaps : MapsTo (fun p : ℝ × ℝ => (p.1, s * p.2)) (Ioi t₀ ×ˢ univ) (Ioi t₀ ×ˢ univ) :=
    fun p hp => ⟨hp.1, trivial⟩
  have hlin : ∀ x : ℝ, HasDerivAt (fun x => s * x) s x := fun x => by
    simpa using (hasDerivAt_id x).const_mul s
  refine ⟨fun p hp => hw.hasDerivAt_t (p.1, s * p.2) (hmaps hp), fun p hp => ?_,
    fun p hp => ?_, ?_, ?_, ?_⟩
  · have h1 : HasDerivAt (fun y => w (p.1, y)) (wy (p.1, s * p.2)) (s * p.2) :=
      hw.hasDerivAt_x (p.1, s * p.2) (hmaps hp)
    exact (h1.comp p.2 (hlin p.2)).congr_deriv (mul_comm _ _)
  · have h1 : HasDerivAt (fun y => wy (p.1, y)) (wyy (p.1, s * p.2)) (s * p.2) :=
      hw.hasDerivAt_xx (p.1, s * p.2) (hmaps hp)
    exact ((h1.comp p.2 (hlin p.2)).const_mul s).congr_deriv (by ring)
  · exact hw.continuousOn_t.comp hφ.continuousOn hmaps
  · exact continuousOn_const.mul (hw.continuousOn_x.comp hφ.continuousOn hmaps)
  · exact continuousOn_const.mul (continuousOn_const.mul
      (hw.continuousOn_xx.comp hφ.continuousOn hmaps))

/-- **Positivity**: if `u_{i,0} ≢ 0`, then `uᵢ > 0` for `t > 0`. -/
theorem lvn_pos (hd : ∀ i, 0 < d i) (hr : ∀ i, 0 < r i) (hA : ∀ i j, 0 ≤ A i j)
    (hAii : ∀ i, A i i = 1) (hu₀ : ∀ i x, u₀ i x ∈ Icc (0 : ℝ) 1)
    (hsol : IsLVnClassicalSolution d r A u₀ u) (i : Fin n) (hne : u₀ i ≠ 0) :
    ∀ t, 0 < t → ∀ x, 0 < u i t x := by
  have hmem := lvn_mem_Icc hd hr hA hAii hu₀ hsol
  obtain ⟨G, hG⟩ := abs_coefG_le hsol
  obtain ⟨x₀, hx₀⟩ : ∃ x₀, 0 < u₀ i x₀ := by
    by_contra h
    push Not at h
    exact hne (funext fun x => le_antisymm (h x) (hu₀ i x).1)
  have hc0 : ContinuousWithinAt (Function.uncurry (u i)) (Ici 0 ×ˢ univ) (0, x₀) :=
    (hsol i).1 _ ⟨le_rfl, trivial⟩
  have hu0x : Function.uncurry (u i) (0, x₀) = u₀ i x₀ := (hsol i).2.2.2.1 x₀
  obtain ⟨ε, hε, hball⟩ := Metric.continuousWithinAt_iff.1 hc0 (u₀ i x₀ / 2) (by positivity)
  intro t ht x
  set t₁ := min (ε / 2) (t / 2) with ht₁
  have ht₁0 : 0 < t₁ := lt_min (by positivity) (by positivity)
  have ht₁t : t₁ < t := (min_le_right _ _).trans_lt (by linarith)
  have hpos1 : 0 < u i t₁ x₀ := by
    have h := hball (show (t₁, x₀) ∈ Ici (0 : ℝ) ×ˢ univ from ⟨ht₁0.le, trivial⟩)
      (by
        rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, sub_zero, sub_self, abs_zero,
          abs_of_pos ht₁0]
        exact max_lt ((min_le_left _ _).trans_lt (by linarith)) hε)
    rw [hu0x, Real.dist_eq, abs_lt] at h
    change 0 < Function.uncurry (u i) (t₁, x₀)
    linarith [h.1]
  set s := Real.sqrt (d i) with hs
  have hs0 : 0 < s := Real.sqrt_pos.2 (hd i)
  have hss : s * s = d i := Real.mul_self_sqrt (hd i).le
  set W : ℝ × ℝ → ℝ := fun p => Function.uncurry (u i) (p.1, s * p.2) with hW
  set K := r i * (|G| + 1) with hK
  have hK0 : 0 ≤ K := mul_nonneg (hr i).le (by positivity)
  have hO : IsOpen (Ioi t₁ ×ˢ (univ : Set ℝ)) := isOpen_Ioi.prod isOpen_univ
  have hOs : Ioi t₁ ×ˢ (univ : Set ℝ) ⊆ Ioi 0 ×ˢ univ :=
    prod_mono (Ioi_subset_Ioi ht₁0.le) subset_rfl
  have hWC := hasC21_rescale_Ioi s ((lvn_hasC21 hsol i).mono hOs)
  have hsuper : IsGenSuper (fun _ => 0) (fun _ z => -(K * z)) W (Ioi t₁ ×ˢ univ) := by
    refine isGenSuper_of_isClassicalSuper hO ⟨_, _, _, hWC, fun p hp => ?_⟩
    have hq : (p.1, s * p.2) ∈ Ioi (0 : ℝ) ×ˢ (univ : Set ℝ) := hOs ⟨hp.1, trivial⟩
    have e := lvn_eq_logistic hsol i (p.1, s * p.2) hq
    have h1 := hmem i p.1 (le_of_lt hq.1) (s * p.2)
    have hg := abs_le.1 ((hG i (p.1, s * p.2) (le_of_lt hq.1)).trans (le_abs_self G))
    unfold parabolicOp
    simp only [hW, Function.uncurry_apply_pair] at e ⊢
    have e2 : s * (s * deriv (deriv (u i p.1)) (s * p.2)) =
        d i * deriv (deriv (u i p.1)) (s * p.2) := by rw [← mul_assoc, hss]
    rw [e2]
    have h3 : 0 ≤ u i p.1 (s * p.2) * (coefG A u i (p.1, s * p.2) - u i p.1 (s * p.2) +
        (|G| + 1)) := mul_nonneg h1.1 (by linarith [h1.2])
    have h4 := mul_nonneg (hr i).le h3
    nlinarith
  have hpos2 : 0 < W (t₁, x₀ / s) := by
    simp only [hW, Function.uncurry_apply_pair]
    rwa [mul_div_cancel₀ _ hs0.ne']
  have key := pos_propagates_halfSpace (W := W) (y₀ := x / s) hK0
    ((hsol i).1.comp (by fun_prop) (fun p hp => ⟨ht₁0.le.trans hp.1.1, trivial⟩))
    hsuper (fun p hp => (hmem i p.1 (ht₁0.le.trans hp.1.1) _).1) ht₁t hpos2
  simpa [hW, mul_div_cancel₀ _ hs0.ne'] using key

end LiuLiuLam.Internal.ThmB

end
