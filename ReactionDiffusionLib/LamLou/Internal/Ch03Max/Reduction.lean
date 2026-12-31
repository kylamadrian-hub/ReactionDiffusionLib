/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.LamLou.Ch01.IsParabolicSetting
public import ReactionDiffusionLib.LamLou.Ch01.IsParabolicGenSubsolution
import ReactionDiffusionLib.LamLou.Internal.Ch01Hopf.StrongMaxZero

/-!
# Cooperative systems: reduction to scalar inequalities (internal)

Lam–Lou, §3.1 (pp. 59–61). For a cooperative system
`(u_k)_t + L_k u_k ≤ ∑_ℓ c_{kℓ} u_ℓ` (generalized sense, `c_{kℓ} ≥ 0` for `k ≠ ℓ`):

* `isParabolicGenSubsolution_diag`: where all `u_ℓ ≤ 0`, the component `u_k` is a generalized
  subsolution of the scalar inequality `v_t + L_k v − c_{kk} v ≤ 0` ((3.2) of the book);
* `eq_zero_of_interior_zero`: the interior strong maximum principle for a nonpositive generalized
  subsolution with a zero in `Ω_T` (Lam–Lou, proof of Theorem 1.1.9, via the growth lemma 1.1.8);
* `mul_eq_zero_of_component_zero`: if `u_k ≡ 0` on a parabolic neighbourhood `Ω × (0, t₀]` of
  `X`, then every term `c_{kℓ}(X) u_ℓ(X)` vanishes (the touching function has a parabolic local
  maximum at `X`).

## References

* K.-Y. Lam and Y. Lou, *Introduction to Reaction-Diffusion Equations*, Springer 2022, §3.1,
  pp. 59–62; Theorem 1.1.9 and Lemma 1.1.8, p. 8.
-/

public section

namespace ReactionDiffusionLib.LamLou.Internal.Ch03Max

open Set Filter Topology ReactionDiffusionLib.LamLou TauCeti.PDE
open ReactionDiffusionLib.LamLou.Internal.Ch01Gen ReactionDiffusionLib.LamLou.Internal.Ch01Hopf

variable {N K : ℕ}

set_option hygiene false in
local notation "E" => EuclideanSpace ℝ (Fin N)

/-- `∑_ℓ c_ℓ u_ℓ − c_k u_k ≤ 0` when `c_ℓ ≥ 0` (`ℓ ≠ k`) and `u_ℓ ≤ 0`. -/
theorem sum_sub_diag_nonpos (k : Fin K) (c v : Fin K → ℝ) (hc : ∀ l, l ≠ k → 0 ≤ c l)
    (hv : ∀ l, v l ≤ 0) : ∑ l, c l * v l - c k * v k ≤ 0 := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k), add_sub_cancel_left]
  exact Finset.sum_nonpos fun l hl =>
    mul_nonpos_of_nonneg_of_nonpos (hc l (Finset.ne_of_mem_erase hl)) (hv l)

/-- **Reduction to the diagonal** ((3.2) of Lam–Lou): where every component is `≤ 0`, the `k`-th
component of a cooperative generalized subsolution is a generalized subsolution of the scalar
inequality with zeroth-order coefficient `c = c_{kk}` and right side `0`. -/
theorem isParabolicGenSubsolution_diag {S : Set (E × ℝ)}
    {a : E × ℝ → Matrix (Fin N) (Fin N) ℝ} {b : E × ℝ → E}
    {C : E × ℝ → Matrix (Fin K) (Fin K) ℝ} {u : Fin K → E × ℝ → ℝ} (k : Fin K)
    (hcoop : ∀ l, l ≠ k → ∀ X ∈ S, 0 ≤ C X k l) (hnonpos : ∀ l, ∀ X ∈ S, u l X ≤ 0)
    (hu : IsParabolicGenSubsolution S a b (fun _ => 0) (fun X _ _ => ∑ l, C X k l * u l X)
      (u k)) :
    IsParabolicGenSubsolution S a b (fun X => C X k k) (fun _ _ _ => 0) (u k) := by
  intro X₀ hX₀
  obtain ⟨V, hX₀V, θ, hθ, hle, heq, hineq⟩ := hu X₀ hX₀
  refine ⟨V, hX₀V, θ, hθ, hle, heq, ?_⟩
  have h := parabolicOp_add_c a b (fun _ => 0) (fun X => C X k k) θ X₀
  simp only [zero_add] at h
  rw [h, heq]
  have := sum_sub_diag_nonpos k (fun l => C X₀ k l) (fun l => u l X₀)
    (fun l hl => hcoop l hl X₀ hX₀) (fun l => hnonpos l X₀ hX₀)
  simp only at hineq this
  linarith

/-- `u ≤ 0` on `Ω × (0, T]` and continuity on `Ω̄ × [0, T]` give `u ≤ 0` on `Ω̄ × [0, T]`. -/
theorem nonpos_closure {Ω : Set E} {T : ℝ} (hT : 0 < T) {u : E × ℝ → ℝ}
    (hu_cont : ContinuousOn u (closure Ω ×ˢ Icc 0 T)) (hu : ∀ X ∈ Ω ×ˢ Ioc 0 T, u X ≤ 0) :
    ∀ X ∈ closure Ω ×ˢ Icc 0 T, u X ≤ 0 := by
  intro X hX
  have hcl : closure (Ω ×ˢ Ioc (0 : ℝ) T) = closure Ω ×ˢ Icc 0 T := by
    rw [closure_prod_eq, closure_Ioc hT.ne]
  have hXc : X ∈ closure (Ω ×ˢ Ioc (0 : ℝ) T) := hcl ▸ hX
  have hsub : Ω ×ˢ Ioc (0 : ℝ) T ⊆ closure Ω ×ˢ Icc 0 T :=
    prod_mono subset_closure Ioc_subset_Icc_self
  exact ContinuousWithinAt.closure_le hXc ((hu_cont X hX).mono hsub) continuousWithinAt_const hu

/-- **Interior strong maximum principle** (Lam–Lou, Lemma 1.1.8 as used in the proof of
Theorem 3.1.2): a generalized subsolution of `u_t + L u ≤ 0` with `u ≤ 0` in `Ω_T` and a zero at
`X₀ ∈ Ω_T` vanishes on `Ω × (0, t₀]`. -/
theorem eq_zero_of_interior_zero {Ω : Set E} {T : ℝ}
    {a : E × ℝ → Matrix (Fin N) (Fin N) ℝ} {b : E × ℝ → E} {c : E × ℝ → ℝ}
    (hset : IsParabolicSetting Ω T a b c) {u : E × ℝ → ℝ}
    (hu_cont : ContinuousOn u (closure Ω ×ˢ Icc 0 T)) (hnonpos : ∀ X ∈ Ω ×ˢ Ioc 0 T, u X ≤ 0)
    (hu : IsParabolicGenSubsolution (Ω ×ˢ Ioc 0 T) a b c (fun _ _ _ => 0) u)
    {X₀ : E × ℝ} (hX₀ : X₀ ∈ Ω ×ˢ Ioc 0 T) (hzero : u X₀ = 0) :
    ∀ X ∈ Ω ×ˢ Ioc 0 X₀.2, u X = 0 := by
  obtain ⟨hΩsc, hT, ha, hbc, hcc, lam0, hlam0, hell⟩ := hset
  rw [isSmoothConnectedDomain_def] at hΩsc
  obtain ⟨hΩs, hΩc⟩ := hΩsc
  obtain ⟨hΩo, hΩb, -⟩ := isSmoothBoundedDomain_iff.1 hΩs
  have hKc : IsCompact (closure Ω ×ˢ Icc 0 T) :=
    (Metric.isCompact_of_isClosed_isBounded isClosed_closure hΩb.closure).prod isCompact_Icc
  obtain ⟨Λ, Λ₁, Λ₂, -, hΛ₂, hbd⟩ := exists_coeff_bounds hKc ha hbc hcc
  have hd : SMPData Ω T a b c u lam0 Λ Λ₁ Λ₂ :=
    ⟨hΩo, hlam0, hΛ₂, hell, hbd, hu_cont, hu, nonpos_closure hT hu_cont hnonpos⟩
  have h := eq_zero_of_eq_zero_interior hd hΩc.isPreconnected hX₀.1 hX₀.2.1 hX₀.2.2
    (by simpa using hzero)
  intro X hX
  simpa using h X.1 hX.1 X.2 hX.2

/-- **A vanishing component.** If `u_k ≡ 0` on `Ω × (0, t₀]` (`t₀ ≤ T`, `Ω` open), `a_k` is
positive semidefinite at `X ∈ Ω × (0, t₀]` and `u_ℓ ≤ 0` there, then every term
`c_{kℓ}(X) u_ℓ(X)` is zero: the touching function of `u_k` at `X` has a parabolic local maximum,
so `0 ≤ θ_t + L_k θ ≤ ∑_ℓ c_{kℓ} u_ℓ ≤ 0`. -/
theorem mul_eq_zero_of_component_zero {Ω : Set E} (hΩ : IsOpen Ω) {T t₀ : ℝ} (ht₀ : t₀ ≤ T)
    {a : E × ℝ → Matrix (Fin N) (Fin N) ℝ} {b : E × ℝ → E}
    {C : E × ℝ → Matrix (Fin K) (Fin K) ℝ} {u : Fin K → E × ℝ → ℝ} {k : Fin K}
    (hu : IsParabolicGenSubsolution (Ω ×ˢ Ioc 0 T) a b (fun _ => 0)
      (fun X _ _ => ∑ l, C X k l * u l X) (u k))
    (hzero : ∀ X ∈ Ω ×ˢ Ioc 0 t₀, u k X = 0) {X : E × ℝ} (hX : X ∈ Ω ×ˢ Ioc 0 t₀)
    (hA : ∀ ξ : E, 0 ≤ ∑ i, ∑ j, a X i j * ξ i * ξ j)
    (hcoop : ∀ l, l ≠ k → 0 ≤ C X k l) (hnonpos : ∀ l, u l X ≤ 0) :
    ∀ l, C X k l * u l X = 0 := by
  have hXS : X ∈ Ω ×ˢ Ioc 0 T := ⟨hX.1, hX.2.1, hX.2.2.trans ht₀⟩
  obtain ⟨V, hXV, θ, hθ, hle, heq, hineq⟩ := hu X hXS
  have hR : Ω ×ˢ Ioc 0 t₀ ∈ 𝓝[{Y | Y.2 ≤ X.2}] X := prod_Ioc_mem_nhdsWithin_past hΩ hX
  have hmax : IsLocalMaxOn (u k) (Ω ×ˢ Ioc 0 t₀) X :=
    Filter.eventually_of_mem self_mem_nhdsWithin fun Y hY => by
      rw [hzero Y hY, hzero X hX]
  have hle' : ∀ Y ∈ V ∩ Ω ×ˢ Ioc 0 t₀, θ Y ≤ u k Y := fun Y hY =>
    hle Y ⟨hY.1, hY.2.1, hY.2.2.1, hY.2.2.2.trans ht₀⟩
  have hloc := isLocalMaxOn_past_of_touch (IsC21On.isOpen hθ) hXV hle' heq hmax hR
  have h0 := neg_mul_le_parabolicOp_of_isLocalMaxOn_past (b := b) (c := fun _ => 0) hθ hXV hA
    hloc
  simp only [zero_mul, neg_zero] at h0
  have hsum : 0 ≤ ∑ l, C X k l * u l X := h0.trans hineq
  have hterm : ∀ l ∈ Finset.univ, C X k l * u l X ≤ 0 := by
    intro l _
    rcases eq_or_ne l k with rfl | hl
    · rw [hzero X hX, mul_zero]
    · exact mul_nonpos_of_nonneg_of_nonpos (hcoop l hl) (hnonpos l)
  have := (Finset.sum_eq_zero_iff_of_nonpos hterm).1 (le_antisymm (Finset.sum_nonpos hterm) hsum)
  exact fun l => this l (Finset.mem_univ l)

end ReactionDiffusionLib.LamLou.Internal.Ch03Max
