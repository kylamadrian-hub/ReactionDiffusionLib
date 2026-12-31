/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.LamLou.Ch01.IsParabolicSetting
public import ReactionDiffusionLib.LamLou.Ch01.IsParabolicGenSubsolution
import ReactionDiffusionLib.LamLou.Internal.Ch03Max.Reduction

/-!
# Strong maximum principle for cooperative parabolic systems (internal)

Lam–Lou, Theorem 3.1.2 and Remark 3.1.3 (p. 60), for generalized subsolutions of
`(u_k)_t + L_k u_k ≤ ∑_ℓ c_{kℓ} u_ℓ` with `u_k ≤ 0` in `Ω_T` and `u_{k₀}(x₀, t₀) = 0`.

* `strong_max_component` (first conclusion): `u_{k₀} ≡ 0` on `Ω × (0, t₀]`. As printed: `u_{k₀}`
  is a nonpositive generalized subsolution of the scalar inequality (3.2), and the interior strong
  maximum principle applies.
* `strong_max_all` (second conclusion, `inf c_{ij} > 0` for `i ≠ j`): at `(x₀, t₀)` the touching
  function of `u_{k₀} ≡ 0` has a parabolic local maximum, so `∑_ℓ c_{k₀ℓ} u_ℓ(x₀, t₀) ≥ 0`, hence
  every `u_ℓ(x₀, t₀) = 0`, and the first conclusion applies to each `ℓ`.
* `strong_max_irreducible` (Remark 3.1.3, irreducibility of `(sup_{x ∈ Ω} c_{kℓ}(x, t))` on each
  time slice): let `Z` be the set of components vanishing on `Ω × (0, t₀]`. A component outside
  `Z` is negative on `Ω × {t₀}` (first conclusion), and the previous argument at the points
  `(x, t₀)` gives `c_{ℓm}(x, t₀) = 0` for `ℓ ∈ Z`, `m ∉ Z`; then the matrix of suprema at time `t₀`
  has a zero block and is reducible.

## References

* K.-Y. Lam and Y. Lou, *Introduction to Reaction-Diffusion Equations*, Springer 2022, §3.1,
  pp. 59–60; Theorem 3.2.6 (irreducibility), p. 65.
-/

public section

namespace ReactionDiffusionLib.LamLou.Internal.Ch03Max

open Set Filter Topology ReactionDiffusionLib.LamLou TauCeti.PDE

variable {N K : ℕ}

set_option hygiene false in
local notation "E" => EuclideanSpace ℝ (Fin N)

variable {Ω : Set E} {T : ℝ} {a : Fin K → E × ℝ → Matrix (Fin N) (Fin N) ℝ}
  {b : Fin K → E × ℝ → E} {C : E × ℝ → Matrix (Fin K) (Fin K) ℝ} {u : Fin K → E × ℝ → ℝ}

/-- **Lam–Lou, Theorem 3.1.2, first conclusion** (internal). -/
theorem strong_max_component (hset : ∀ k, IsParabolicSetting Ω T (a k) (b k) (fun _ => 0))
    (hC : ContinuousOn C (closure Ω ×ˢ Icc 0 T))
    (hcoop : ∀ k l, k ≠ l → ∀ X ∈ Ω ×ˢ Ioc 0 T, 0 ≤ C X k l)
    (hu_cont : ∀ k, ContinuousOn (u k) (closure Ω ×ˢ Icc 0 T))
    (hu_nonpos : ∀ k, ∀ X ∈ Ω ×ˢ Ioc 0 T, u k X ≤ 0)
    (hu : ∀ k, IsParabolicGenSubsolution (Ω ×ˢ Ioc 0 T) (a k) (b k) (fun _ => 0)
      (fun X _ _ => ∑ l, C X k l * u l X) (u k))
    {k0 : Fin K} {X0 : E × ℝ} (hX0 : X0 ∈ Ω ×ˢ Ioc 0 T) (hzero : u k0 X0 = 0) :
    ∀ X ∈ Ω ×ˢ Ioc 0 X0.2, u k0 X = 0 := by
  have hset' : IsParabolicSetting Ω T (a k0) (b k0) (fun X => C X k0 k0) := by
    obtain ⟨h1, h2, h3, h4, -, h6⟩ := hset k0
    exact ⟨h1, h2, h3, h4, (continuous_id.matrix_elem k0 k0).comp_continuousOn hC, h6⟩
  exact eq_zero_of_interior_zero hset' (hu_cont k0) (hu_nonpos k0)
    (isParabolicGenSubsolution_diag k0 (fun l hl X hX => hcoop k0 l (Ne.symm hl) X hX)
      hu_nonpos (hu k0)) hX0 hzero

/-- The domain of the standing setting is open. -/
theorem isOpen_of_isParabolicSetting {a : E × ℝ → Matrix (Fin N) (Fin N) ℝ} {b : E × ℝ → E}
    {c : E × ℝ → ℝ} (hset : IsParabolicSetting Ω T a b c) : IsOpen Ω := by
  have h := hset.1
  rw [isSmoothConnectedDomain_def] at h
  exact (isSmoothBoundedDomain_iff.1 h.1).1

/-- Positive semidefiniteness of `a_k` in `Ω_T` from uniform ellipticity. -/
theorem psd_of_isParabolicSetting {a : E × ℝ → Matrix (Fin N) (Fin N) ℝ} {b : E × ℝ → E}
    {c : E × ℝ → ℝ} (hset : IsParabolicSetting Ω T a b c) {X : E × ℝ}
    (hX : X ∈ Ω ×ˢ Ioc 0 T) (ξ : E) : 0 ≤ ∑ i, ∑ j, a X i j * ξ i * ξ j := by
  obtain ⟨-, -, -, -, -, lam0, hlam0, hell⟩ := hset
  exact (by positivity : 0 ≤ lam0 * ‖ξ‖ ^ 2).trans (hell X hX ξ)

/-- **Lam–Lou, Theorem 3.1.2, second conclusion** (internal). -/
theorem strong_max_all (hset : ∀ k, IsParabolicSetting Ω T (a k) (b k) (fun _ => 0))
    (hC : ContinuousOn C (closure Ω ×ˢ Icc 0 T))
    (hcoop : ∀ k l, k ≠ l → ∀ X ∈ Ω ×ˢ Ioc 0 T, 0 ≤ C X k l)
    (hu_cont : ∀ k, ContinuousOn (u k) (closure Ω ×ˢ Icc 0 T))
    (hu_nonpos : ∀ k, ∀ X ∈ Ω ×ˢ Ioc 0 T, u k X ≤ 0)
    (hu : ∀ k, IsParabolicGenSubsolution (Ω ×ˢ Ioc 0 T) (a k) (b k) (fun _ => 0)
      (fun X _ _ => ∑ l, C X k l * u l X) (u k))
    {k0 : Fin K} {X0 : E × ℝ} (hX0 : X0 ∈ Ω ×ˢ Ioc 0 T) (hzero : u k0 X0 = 0)
    (hpos : ∀ i j, i ≠ j → ∃ ε : ℝ, 0 < ε ∧ ∀ X ∈ Ω ×ˢ Ioc 0 T, ε ≤ C X i j) :
    ∀ k, ∀ X ∈ Ω ×ˢ Ioc 0 X0.2, u k X = 0 := by
  have hΩo : IsOpen Ω := isOpen_of_isParabolicSetting (hset k0)
  have h0 := strong_max_component hset hC hcoop hu_cont hu_nonpos hu hX0 hzero
  have hX0' : X0 ∈ Ω ×ˢ Ioc 0 X0.2 := ⟨hX0.1, hX0.2.1, le_rfl⟩
  have hterm := mul_eq_zero_of_component_zero hΩo hX0.2.2 (hu k0) h0 hX0'
    (psd_of_isParabolicSetting (hset k0) hX0) (fun l hl => hcoop k0 l (Ne.symm hl) X0 hX0)
    (fun l => hu_nonpos l X0 hX0)
  intro k
  have hk : u k X0 = 0 := by
    rcases eq_or_ne k k0 with rfl | hk
    · exact hzero
    · obtain ⟨ε, hε, hεC⟩ := hpos k0 k (Ne.symm hk)
      have hCpos : C X0 k0 k ≠ 0 := (hε.trans_le (hεC X0 hX0)).ne'
      exact (mul_eq_zero.1 (hterm k)).resolve_left hCpos
  exact strong_max_component hset hC hcoop hu_cont hu_nonpos hu hX0 hk

/-- Matrices with a zero block `A_{ℓm} = 0` (`ℓ ∈ Z`, `m ∉ Z`) are closed under powers. -/
theorem pow_apply_eq_zero_of_block (Z : Set (Fin K)) (A : Matrix (Fin K) (Fin K) ℝ)
    (hA : ∀ l ∈ Z, ∀ m ∉ Z, A l m = 0) (n : ℕ) : ∀ l ∈ Z, ∀ m ∉ Z, (A ^ n) l m = 0 := by
  induction n with
  | zero =>
    intro l hl m hm
    have hlm : l ≠ m := fun h => hm (h ▸ hl)
    simp [Matrix.one_apply_ne hlm]
  | succ n ih =>
    intro l hl m hm
    rw [pow_succ, Matrix.mul_apply]
    refine Finset.sum_eq_zero fun j _ => ?_
    by_cases hj : j ∈ Z
    · rw [hA j hj m hm, mul_zero]
    · rw [ih l hl j hj, zero_mul]

/-- **Lam–Lou, Remark 3.1.3** (internal; irreducibility of the matrix of suprema over each time
slice `Ω × {t}`). -/
theorem strong_max_irreducible (hset : ∀ k, IsParabolicSetting Ω T (a k) (b k) (fun _ => 0))
    (hC : ContinuousOn C (closure Ω ×ˢ Icc 0 T))
    (hcoop : ∀ k l, k ≠ l → ∀ X ∈ Ω ×ˢ Ioc 0 T, 0 ≤ C X k l)
    (hirr : ∀ t ∈ Ioc 0 T, ∃ M : Matrix (Fin K) (Fin K) ℝ,
      (∀ k l, IsLUB ((fun x => C (x, t) k l) '' Ω) (M k l)) ∧
      ∃ m : ℕ, 1 ≤ m ∧ ∃ α : ℝ, 0 < α ∧
        ∀ k l, 0 < ((α • (1 : Matrix (Fin K) (Fin K) ℝ) + M) ^ m) k l)
    (hu_cont : ∀ k, ContinuousOn (u k) (closure Ω ×ˢ Icc 0 T))
    (hu_nonpos : ∀ k, ∀ X ∈ Ω ×ˢ Ioc 0 T, u k X ≤ 0)
    (hu : ∀ k, IsParabolicGenSubsolution (Ω ×ˢ Ioc 0 T) (a k) (b k) (fun _ => 0)
      (fun X _ _ => ∑ l, C X k l * u l X) (u k))
    {k0 : Fin K} {X0 : E × ℝ} (hX0 : X0 ∈ Ω ×ˢ Ioc 0 T) (hzero : u k0 X0 = 0) :
    ∀ k, ∀ X ∈ Ω ×ˢ Ioc 0 X0.2, u k X = 0 := by
  have hΩo : IsOpen Ω := isOpen_of_isParabolicSetting (hset k0)
  set t0 := X0.2 with ht0
  have ht0T : t0 ≤ T := hX0.2.2
  set Z : Set (Fin K) := {l | ∀ X ∈ Ω ×ˢ Ioc 0 t0, u l X = 0} with hZ
  have hk0 : k0 ∈ Z := strong_max_component hset hC hcoop hu_cont hu_nonpos hu hX0 hzero
  by_contra hne
  push Not at hne
  obtain ⟨m0, hm0⟩ : ∃ m0, m0 ∉ Z := by
    obtain ⟨k, X, hX, hX'⟩ := hne
    exact ⟨k, fun h => hX' (h X hX)⟩
  -- a component outside `Z` is negative on `Ω × {t₀}`
  have hneg : ∀ m ∉ Z, ∀ x ∈ Ω, u m (x, t0) < 0 := by
    intro m hm x hx
    have hxS : (x, t0) ∈ Ω ×ˢ Ioc 0 T := ⟨hx, hX0.2.1, ht0T⟩
    refine lt_of_le_of_ne (hu_nonpos m _ hxS) fun h => hm ?_
    exact strong_max_component (X0 := (x, t0)) hset hC hcoop hu_cont hu_nonpos hu hxS h
  -- zero block of `c(·, t₀)`
  have hblock : ∀ l ∈ Z, ∀ m ∉ Z, ∀ x ∈ Ω, C (x, t0) l m = 0 := by
    intro l hl m hm x hx
    have hxS : (x, t0) ∈ Ω ×ˢ Ioc 0 T := ⟨hx, hX0.2.1, ht0T⟩
    have hx' : (x, t0) ∈ Ω ×ˢ Ioc 0 t0 := ⟨hx, hX0.2.1, le_rfl⟩
    have hlm : l ≠ m := fun h => hm (h ▸ hl)
    have hterm := mul_eq_zero_of_component_zero hΩo ht0T (hu l) hl hx'
      (psd_of_isParabolicSetting (hset l) hxS) (fun j hj => hcoop l j (Ne.symm hj) _ hxS)
      (fun j => hu_nonpos j _ hxS) m
    exact (mul_eq_zero.1 hterm).resolve_right (hneg m hm x hx).ne
  obtain ⟨M, hM, n, -, α, -, hpos⟩ := hirr t0 ⟨hX0.2.1, ht0T⟩
  have hMblock : ∀ l ∈ Z, ∀ m ∉ Z, M l m = 0 := by
    intro l hl m hm
    have hsub : (fun x => C (x, t0) l m) '' Ω ⊆ {0} := by
      rintro _ ⟨x, hx, rfl⟩
      exact hblock l hl m hm x hx
    have hmem : (0 : ℝ) ∈ (fun x => C (x, t0) l m) '' Ω :=
      ⟨X0.1, hX0.1, hblock l hl m hm X0.1 hX0.1⟩
    exact le_antisymm ((hM l m).2 fun y hy => (hsub hy).le) ((hM l m).1 hmem)
  have hAblock : ∀ l ∈ Z, ∀ m ∉ Z,
      (α • (1 : Matrix (Fin K) (Fin K) ℝ) + M) l m = 0 := by
    intro l hl m hm
    have hlm : l ≠ m := fun h => hm (h ▸ hl)
    simp [Matrix.one_apply_ne hlm, hMblock l hl m hm]
  have := pow_apply_eq_zero_of_block Z _ hAblock n k0 hk0 m0 hm0
  exact (hpos k0 m0).ne' this

end ReactionDiffusionLib.LamLou.Internal.Ch03Max
