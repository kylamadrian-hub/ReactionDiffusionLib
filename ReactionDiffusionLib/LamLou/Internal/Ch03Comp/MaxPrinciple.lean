/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.LamLou.Ch01.IsParabolicObliqueSetting
public import ReactionDiffusionLib.LamLou.Ch01.IsParabolicGenSubsolution
public import ReactionDiffusionLib.LamLou.Ch01.IsParabolicGenSupersolution
public import ReactionDiffusionLib.LamLou.Ch01.IsParabolicGenBoundarySubsolution
public import ReactionDiffusionLib.LamLou.Ch01.IsParabolicGenBoundarySupersolution
import ReactionDiffusionLib.LamLou.Internal.Ch01Gen.Touching
import ReactionDiffusionLib.LamLou.Internal.Ch01Gen.LocalMax
import ReactionDiffusionLib.LamLou.Ch03.Thm3_1_4
import ReactionDiffusionLib.LamLou.Ch03.Thm3_1_2_i

/-!
# Maximum principles for competitive systems of two equations (internal)

Lam–Lou, Theorem 3.3.1 (p. 69). The change of variables `(u, v) ↦ (u, −v)` turns the competitive
system `u_t + L₁ u ≤ c₁₁ u + c₁₂ v`, `v_t + L₂ v ≥ c₂₁ u + c₂₂ v` (`c₁₂, c₂₁ ≤ 0`) into the
cooperative system for `(u, −v)` with the coupling matrix `[[c₁₁, −c₁₂], [−c₂₁, c₂₂]]`; the
Theorems 3.1.4 (weak maximum principle) and 3.1.2 (strong maximum principle) then apply.

For the second part (pointwise `c₁₂, c₂₁ < 0`) the vanishing of one component on
`Ω × (0, t₀]` forces the other to vanish, by the touching inequality at a parabolic local
maximum of the vanishing component (no uniform bound `inf (−c_{kℓ}) > 0` is needed; this differs
from the book's appeal to the second part of Theorem 3.1.2, which needs that bound).

## Main statements

* `ReactionDiffusionLib.LamLou.Internal.Ch03Comp.thm_3_3_1_i`
* `ReactionDiffusionLib.LamLou.Internal.Ch03Comp.thm_3_3_1_ii`
-/

public section

namespace ReactionDiffusionLib.LamLou.Internal.Ch03Comp

open Set Filter Topology ReactionDiffusionLib.LamLou

variable {N : ℕ}

set_option hygiene false in
local notation "E" => EuclideanSpace ℝ (Fin N)

/-- The coupling matrix of `(u, −v)`: off-diagonal entries negated. -/
@[expose] noncomputable def flipC (C : E × ℝ → Matrix (Fin 2) (Fin 2) ℝ) (X : E × ℝ) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j => (if i = j then 1 else -1) * C X i j

/-- The pair `(u, −v)`. -/
@[expose] def flipU (u v : E × ℝ → ℝ) : Fin 2 → E × ℝ → ℝ := ![u, fun X => -v X]

theorem continuousOn_flipC {C : E × ℝ → Matrix (Fin 2) (Fin 2) ℝ} {s : Set (E × ℝ)}
    (hC : ContinuousOn C s) : ContinuousOn (flipC C) s := by
  refine continuousOn_pi.2 fun i => continuousOn_pi.2 fun j => ?_
  exact continuousOn_const.mul
    ((continuous_apply j).comp_continuousOn ((continuous_apply i).comp_continuousOn hC))

theorem flipC_coop {C : E × ℝ → Matrix (Fin 2) (Fin 2) ℝ} {s : Set (E × ℝ)}
    (hcomp : ∀ X ∈ s, C X 0 1 ≤ 0 ∧ C X 1 0 ≤ 0) :
    ∀ k l : Fin 2, k ≠ l → ∀ X ∈ s, 0 ≤ flipC C X k l := by
  intro k l hkl X hX
  fin_cases k <;> fin_cases l
  · exact absurd rfl hkl
  · simp [flipC]; linarith [(hcomp X hX).1]
  · simp [flipC]; linarith [(hcomp X hX).2]
  · exact absurd rfl hkl

theorem sum_flip_zero (C : E × ℝ → Matrix (Fin 2) (Fin 2) ℝ) (u v : E × ℝ → ℝ) (X : E × ℝ) :
    ∑ l, flipC C X 0 l * flipU u v l X = C X 0 0 * u X + C X 0 1 * v X := by
  simp [flipC, flipU, Fin.sum_univ_two]

theorem sum_flip_one (C : E × ℝ → Matrix (Fin 2) (Fin 2) ℝ) (u v : E × ℝ → ℝ) (X : E × ℝ) :
    ∑ l, flipC C X 1 l * flipU u v l X = -(C X 1 0 * u X + C X 1 1 * v X) := by
  simp [flipC, flipU, Fin.sum_univ_two]
  ring

/-- A function continuous on `Ω̄ × [0, T]` vanishing on `Ω × (0, t₀]` (`0 < t₀ ≤ T`) vanishes on
`Ω × [0, t₀]`. -/
theorem eq_zero_Icc {Ω : Set E} {T t₀ : ℝ} {g : E × ℝ → ℝ}
    (hg : ContinuousOn g (closure Ω ×ˢ Icc 0 T)) (ht₀ : 0 < t₀) (ht₀T : t₀ ≤ T)
    (h : ∀ X ∈ Ω ×ˢ Ioc 0 t₀, g X = 0) : ∀ X ∈ Ω ×ˢ Icc 0 t₀, g X = 0 := by
  rintro ⟨x, t⟩ ⟨hx, ht⟩
  have hs : ContinuousOn (fun s => g (x, s)) (Icc 0 t₀) :=
    hg.comp (continuous_const.prodMk continuous_id).continuousOn
      fun s hs => ⟨subset_closure hx, hs.1, hs.2.trans ht₀T⟩
  have heq : EqOn (fun s => g (x, s)) (fun _ => (0 : ℝ)) (Ioc 0 t₀) :=
    fun s hs => h (x, s) ⟨hx, hs⟩
  have hcl : Icc 0 t₀ ⊆ closure (Ioc 0 t₀) := by rw [closure_Ioc ht₀.ne]
  exact EqOn.of_subset_closure heq hs continuousOn_const Ioc_subset_Icc_self hcl ht

/-- **Lam–Lou, Theorem 3.3.1, first part** (internal form of `lamlou_thm_3_3_1_i`). -/
theorem thm_3_3_1_i {Ω : Set E} {T : ℝ}
    {a : Fin 2 → E × ℝ → Matrix (Fin N) (Fin N) ℝ} {b p : Fin 2 → E × ℝ → E}
    {p0 : Fin 2 → E × ℝ → ℝ} {C : E × ℝ → Matrix (Fin 2) (Fin 2) ℝ}
    (hset : ∀ k, IsParabolicObliqueSetting Ω T (a k) (b k) (fun _ => 0) (p k) (p0 k))
    (hC : ContinuousOn C (closure Ω ×ˢ Icc 0 T))
    (hcomp : ∀ X ∈ Ω ×ˢ Ioc 0 T, C X 0 1 ≤ 0 ∧ C X 1 0 ≤ 0)
    {u v : E × ℝ → ℝ}
    (hu_cont : ContinuousOn u (closure Ω ×ˢ Icc 0 T))
    (hv_cont : ContinuousOn v (closure Ω ×ˢ Icc 0 T))
    (h0 : ∀ x ∈ Ω, u (x, 0) ≤ 0 ∧ 0 ≤ v (x, 0))
    (hu : IsParabolicGenSubsolution (Ω ×ˢ Ioc 0 T) (a 0) (b 0) (fun _ => 0)
      (fun X _ _ => C X 0 0 * u X + C X 0 1 * v X) u)
    (hv : IsParabolicGenSupersolution (Ω ×ˢ Ioc 0 T) (a 1) (b 1) (fun _ => 0)
      (fun X _ _ => C X 1 0 * u X + C X 1 1 * v X) v)
    (huB : IsParabolicGenBoundarySubsolution (frontier Ω ×ˢ Ioc 0 T)
      (closure Ω ×ˢ Icc 0 T) (p 0) (p0 0) (fun _ => 0) u)
    (hvB : IsParabolicGenBoundarySupersolution (frontier Ω ×ˢ Ioc 0 T)
      (closure Ω ×ˢ Icc 0 T) (p 1) (p0 1) (fun _ => 0) v) :
    (∀ X ∈ Ω ×ˢ Ioc 0 T, u X ≤ 0 ∧ 0 ≤ v X) ∧
      (∀ X₀ ∈ Ω ×ˢ Ioc 0 T, u X₀ = 0 → ∀ X ∈ Ω ×ˢ Icc 0 X₀.2, u X = 0) ∧
      ∀ X₀ ∈ Ω ×ˢ Ioc 0 T, v X₀ = 0 → ∀ X ∈ Ω ×ˢ Icc 0 X₀.2, v X = 0 := by
  set U := flipU u v with hU
  have hU0 : U 0 = u := rfl
  have hU1 : U 1 = fun X => -v X := rfl
  have hUc : ∀ k, ContinuousOn (U k) (closure Ω ×ˢ Icc 0 T) := by
    intro k; fin_cases k
    · exact hu_cont
    · exact hv_cont.neg
  have hUsub : ∀ k, IsParabolicGenSubsolution (Ω ×ˢ Ioc 0 T) (a k) (b k) (fun _ => 0)
      (fun X _ _ => ∑ l, flipC C X k l * U l X) (U k) := by
    intro k; fin_cases k
    · simp only [Fin.zero_eta, Fin.isValue, hU, sum_flip_zero]
      exact hu
    · have h := (Ch01Gen.isParabolicGenSupersolution_iff_neg).1 hv
      simp only [Fin.mk_one, Fin.isValue, hU, sum_flip_one]
      exact h
  have hUB : ∀ k, IsParabolicGenBoundarySubsolution (frontier Ω ×ˢ Ioc 0 T)
      (closure Ω ×ˢ Icc 0 T) (p k) (p0 k) (fun _ => 0) (U k) := by
    intro k; fin_cases k
    · exact huB
    · have h := (Ch01Gen.isParabolicGenBoundarySupersolution_iff_neg).1 hvB
      simp only [neg_zero] at h
      exact h
  have hU00 : ∀ k, ∀ x ∈ Ω, U k (x, 0) ≤ 0 := by
    intro k x hx; fin_cases k
    · exact (h0 x hx).1
    · simp only [Fin.mk_one, Fin.isValue, hU1, Left.neg_nonpos_iff]; exact (h0 x hx).2
  have hweak := lamlou_thm_3_1_4 hset (continuousOn_flipC hC) (flipC_coop hcomp) hUc hU00
    hUsub hUB
  have hnp : ∀ X ∈ Ω ×ˢ Ioc 0 T, u X ≤ 0 ∧ 0 ≤ v X := fun X hX =>
    ⟨hweak 0 X hX, by have := hweak 1 X hX; simp only [hU1] at this; linarith⟩
  have hset' : ∀ k, IsParabolicSetting Ω T (a k) (b k) (fun _ => 0) := fun k => (hset k).1
  refine ⟨hnp, fun X₀ hX₀ hz => ?_, fun X₀ hX₀ hz => ?_⟩
  · have h := lamlou_thm_3_1_2_i hset' (continuousOn_flipC hC) (flipC_coop hcomp) hUc
      (fun k X hX => hweak k X hX) hUsub (k0 := 0) hX₀ hz
    exact eq_zero_Icc hu_cont hX₀.2.1 hX₀.2.2 h
  · have hz' : U 1 X₀ = 0 := by simp [hU1, hz]
    have h := lamlou_thm_3_1_2_i hset' (continuousOn_flipC hC) (flipC_coop hcomp) hUc
      (fun k X hX => hweak k X hX) hUsub (k0 := 1) hX₀ hz'
    exact eq_zero_Icc hv_cont hX₀.2.1 hX₀.2.2 fun X hX => by
      have := h X hX; simp only [hU1, neg_eq_zero] at this; exact this

/-- Positive semidefiniteness of `a` at points of `Ω_T`, from the uniform ellipticity of the
standing setting. -/
theorem psd_of_setting {Ω : Set E} {T : ℝ} {a : E × ℝ → Matrix (Fin N) (Fin N) ℝ} {b : E × ℝ → E}
    {c : E × ℝ → ℝ} (h : IsParabolicSetting Ω T a b c) {X : E × ℝ} (hX : X ∈ Ω ×ˢ Ioc 0 T) :
    ∀ ξ : E, 0 ≤ ∑ i, ∑ j, a X i j * ξ i * ξ j := by
  obtain ⟨-, -, -, -, -, lam0, hlam0, hell⟩ := h
  exact fun ξ => le_trans (by positivity) (hell X hX ξ)

/-- If `u ≤ 0` is a generalized subsolution of `u_t + L u ≤ f` (with `c = 0`) and `u = 0` on
`Ω × (0, t₀]`, then `f(X, 0, 0) ≥ 0` at every `X ∈ Ω × (0, t₀]`; the touching function has a
parabolic local maximum there. -/
theorem zero_le_of_vanish {Ω : Set E} (hΩ : IsOpen Ω) {T t₀ : ℝ} (ht₀T : t₀ ≤ T)
    {a : E × ℝ → Matrix (Fin N) (Fin N) ℝ} {b : E × ℝ → E}
    (hA : ∀ X ∈ Ω ×ˢ Ioc 0 T, ∀ ξ : E, 0 ≤ ∑ i, ∑ j, a X i j * ξ i * ξ j)
    {g u : E × ℝ → ℝ}
    (hu : IsParabolicGenSubsolution (Ω ×ˢ Ioc 0 T) a b (fun _ => 0) (fun X _ _ => g X) u)
    (hz : ∀ X ∈ Ω ×ˢ Ioc 0 t₀, u X = 0) : ∀ X ∈ Ω ×ˢ Ioc 0 t₀, 0 ≤ g X := by
  intro X hX
  have hXT : X.2 ≤ T := hX.2.2.trans ht₀T
  have hXS : X ∈ Ω ×ˢ Ioc 0 T := ⟨hX.1, hX.2.1, hXT⟩
  obtain ⟨V, hXV, θ, hθ, hle, heq, hop⟩ := hu X hXS
  have hX' : X ∈ Ω ×ˢ Ioc 0 X.2 := ⟨hX.1, hX.2.1, le_rfl⟩
  have hR := Ch01Gen.prod_Ioc_mem_nhdsWithin_past hΩ hX'
  have hmax : IsLocalMaxOn u (Ω ×ˢ Ioc 0 X.2) X := by
    refine eventually_nhdsWithin_of_forall fun Y hY => ?_
    rw [hz Y ⟨hY.1, hY.2.1, hY.2.2.trans hX.2.2⟩, hz X hX]
  have hle' : ∀ Y ∈ V ∩ (Ω ×ˢ Ioc 0 X.2), θ Y ≤ u Y := fun Y hY =>
    hle Y ⟨hY.1, hY.2.1, hY.2.2.1, hY.2.2.2.trans hXT⟩
  have hθmax := Ch01Gen.isLocalMaxOn_past_of_touch hθ.1 hXV hle' heq hmax hR
  have h := Ch01Gen.neg_mul_le_parabolicOp_of_isLocalMaxOn_past (b := b) (c := fun _ => 0) hθ
    hXV (hA X hXS) hθmax
  simp only [zero_mul, neg_zero] at h
  exact h.trans hop

/-- **Lam–Lou, Theorem 3.3.1, second part** (internal form of `lamlou_thm_3_3_1_ii`). -/
theorem thm_3_3_1_ii {Ω : Set E} {T : ℝ}
    {a : Fin 2 → E × ℝ → Matrix (Fin N) (Fin N) ℝ} {b p : Fin 2 → E × ℝ → E}
    {p0 : Fin 2 → E × ℝ → ℝ} {C : E × ℝ → Matrix (Fin 2) (Fin 2) ℝ}
    (hset : ∀ k, IsParabolicObliqueSetting Ω T (a k) (b k) (fun _ => 0) (p k) (p0 k))
    (hC : ContinuousOn C (closure Ω ×ˢ Icc 0 T))
    (hcomp : ∀ X ∈ Ω ×ˢ Ioc 0 T, C X 0 1 ≤ 0 ∧ C X 1 0 ≤ 0)
    {u v : E × ℝ → ℝ}
    (hu_cont : ContinuousOn u (closure Ω ×ˢ Icc 0 T))
    (hv_cont : ContinuousOn v (closure Ω ×ˢ Icc 0 T))
    (h0 : ∀ x ∈ Ω, u (x, 0) ≤ 0 ∧ 0 ≤ v (x, 0))
    (hu : IsParabolicGenSubsolution (Ω ×ˢ Ioc 0 T) (a 0) (b 0) (fun _ => 0)
      (fun X _ _ => C X 0 0 * u X + C X 0 1 * v X) u)
    (hv : IsParabolicGenSupersolution (Ω ×ˢ Ioc 0 T) (a 1) (b 1) (fun _ => 0)
      (fun X _ _ => C X 1 0 * u X + C X 1 1 * v X) v)
    (huB : IsParabolicGenBoundarySubsolution (frontier Ω ×ˢ Ioc 0 T)
      (closure Ω ×ˢ Icc 0 T) (p 0) (p0 0) (fun _ => 0) u)
    (hvB : IsParabolicGenBoundarySupersolution (frontier Ω ×ˢ Ioc 0 T)
      (closure Ω ×ˢ Icc 0 T) (p 1) (p0 1) (fun _ => 0) v)
    (hneg : ∀ X ∈ Ω ×ˢ Ioc 0 T, C X 0 1 < 0 ∧ C X 1 0 < 0) :
    ∀ X₀ ∈ Ω ×ˢ Ioc 0 T, min (-u X₀) (v X₀) = 0 →
      ∀ X ∈ Ω ×ˢ Icc 0 X₀.2, u X = 0 ∧ v X = 0 := by
  obtain ⟨hnp, hu0, hv0⟩ := thm_3_3_1_i hset hC hcomp hu_cont hv_cont h0 hu hv huB hvB
  have hΩ : IsOpen Ω := (hset 0).1.1.isOpen
  intro X₀ hX₀ hmin
  have ht₀ := hX₀.2.1
  have ht₀T := hX₀.2.2
  have hsub : ∀ X ∈ Ω ×ˢ Ioc 0 X₀.2, X ∈ Ω ×ˢ Ioc 0 T := fun X hX =>
    ⟨hX.1, hX.2.1, hX.2.2.trans ht₀T⟩
  rcases le_total (-u X₀) (v X₀) with h | h
  · rw [min_eq_left h] at hmin
    have huz := hu0 X₀ hX₀ (by linarith)
    have huz' : ∀ X ∈ Ω ×ˢ Ioc 0 X₀.2, u X = 0 := fun X hX =>
      huz X ⟨hX.1, Ioc_subset_Icc_self hX.2⟩
    have hg := zero_le_of_vanish hΩ ht₀T (fun X hX => psd_of_setting (hset 0).1 hX) hu huz'
    have hvz : ∀ X ∈ Ω ×ˢ Ioc 0 X₀.2, v X = 0 := fun X hX => by
      have h1 := hg X hX
      rw [huz' X hX, mul_zero, zero_add] at h1
      have h2 := (hneg X (hsub X hX)).1
      have h3 := (hnp X (hsub X hX)).2
      nlinarith
    exact fun X hX => ⟨huz X hX, eq_zero_Icc hv_cont ht₀ ht₀T hvz X hX⟩
  · rw [min_eq_right h] at hmin
    have hvz := hv0 X₀ hX₀ hmin
    have hvz' : ∀ X ∈ Ω ×ˢ Ioc 0 X₀.2, v X = 0 := fun X hX =>
      hvz X ⟨hX.1, Ioc_subset_Icc_self hX.2⟩
    have hv' := (Ch01Gen.isParabolicGenSupersolution_iff_neg).1 hv
    have hg := zero_le_of_vanish hΩ ht₀T (fun X hX => psd_of_setting (hset 1).1 hX)
      (g := fun X => -(C X 1 0 * u X + C X 1 1 * v X)) hv'
      (fun X hX => by simp only [hvz' X hX, neg_zero])
    have huz : ∀ X ∈ Ω ×ˢ Ioc 0 X₀.2, u X = 0 := fun X hX => by
      have h1 := hg X hX
      simp only [hvz' X hX, mul_zero, add_zero] at h1
      have h2 := (hneg X (hsub X hX)).2
      have h3 := (hnp X (hsub X hX)).1
      nlinarith
    exact fun X hX => ⟨eq_zero_Icc hu_cont ht₀ ht₀T huz X hX, hvz X hX⟩

end ReactionDiffusionLib.LamLou.Internal.Ch03Comp

end
