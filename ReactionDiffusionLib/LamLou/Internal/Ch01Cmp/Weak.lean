/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.LamLou.Internal.Ch01Cmp.Core
public import ReactionDiffusionLib.LamLou.Ch01.IsParabolicSetting
public import ReactionDiffusionLib.LamLou.Ch01.IsParabolicObliqueSetting
public import ReactionDiffusionLib.LamLou.Ch01.IsParabolicGenSubsolution
public import ReactionDiffusionLib.LamLou.Ch01.IsParabolicGenSupersolution
public import ReactionDiffusionLib.LamLou.Ch01.IsParabolicGenBoundarySubsolution
import ReactionDiffusionLib.LamLou.Internal.Ch01Gen.Touching

/-!
# Weak maximum principles in the generalized sense (Lam–Lou, §1.1)

Consequences of the comparison core `le_of_data`:

* `le_const_of_genSub`: a generalized subsolution of `u_t + L u ≤ 0` that is `≤ M` on the
  parabolic boundary is `≤ M` in `Ω̄_T`, if `M = 0` or `c ≤ 0` and `M ≥ 0` (Lam–Lou,
  Theorem 1.1.3);
* `exists_le_max_of_genSub` (Theorem 1.1.3, part 2) and `exists_abs_le_of_genSub_genSuper`
  (Remark 1.1.4);
* `nonpos_of_genSub_oblique`: the oblique boundary version (Theorem 1.1.9, part 1).

Data constructors: `isIntSub_of_genSub`, `isIntSuper_const`, `isBdrySub_of_touch`,
`isBdrySuper_const`.
-/

public section

namespace ReactionDiffusionLib.LamLou.Internal.Ch01Cmp

open Filter Set Topology Metric TauCeti.PDE ReactionDiffusionLib.LamLou
open ReactionDiffusionLib.LamLou.Internal.Ch01Gen
open scoped RealInnerProductSpace

variable {N : ℕ}

set_option hygiene false in
local notation "E" => EuclideanSpace ℝ (Fin N)

/-! ### Constants -/

/-- `θ_t + L θ = −c M` for the constant `θ = M`. -/
theorem parabolicOp_const (a : E × ℝ → Matrix (Fin N) (Fin N) ℝ) (b : E × ℝ → E)
    (c : E × ℝ → ℝ) (M : ℝ) (X : E × ℝ) :
    parabolicOp a b c (fun _ => M) X = -(c X * M) := by
  rw [parabolicOp_apply']
  simp

/-- The spatial gradient of a constant vanishes. -/
theorem gradient_slice_const (M t : ℝ) (x : E) :
    gradient (fun y : E => (fun _ : E × ℝ => M) (y, t)) x = 0 := by
  simp [gradient]

/-- A constant `M` with `c M ≤ 0` at `X₀` is an interior supersolution datum for `f = 0`. -/
theorem isIntSuper_const {S : Set (E × ℝ)} {a : E × ℝ → Matrix (Fin N) (Fin N) ℝ}
    {b : E × ℝ → E} {c : E × ℝ → ℝ} {M : ℝ} {X₀ : E × ℝ} (hM : c X₀ * M ≤ 0) (bdd : Prop) :
    IsIntSuper S a b c (fun _ _ _ => 0) (fun _ => M) X₀ bdd 0 := by
  refine ⟨univ, mem_univ _, fun _ => M,
    isC21On_of_contDiffOn isOpen_univ contDiffOn_const, fun _ _ => le_rfl, rfl, ?_, ?_⟩
  · change (0 : ℝ) ≤ parabolicOp a b c (fun _ => M) X₀
    rw [parabolicOp_const]
    linarith
  · intro _
    simp [gradient]

/-- A generalized subsolution gives interior subsolution data. -/
theorem isIntSub_of_genSub {S : Set (E × ℝ)} {a : E × ℝ → Matrix (Fin N) (Fin N) ℝ}
    {b : E × ℝ → E} {c : E × ℝ → ℝ} {f : E × ℝ → ℝ → E → ℝ} {u : E × ℝ → ℝ}
    (hu : IsParabolicGenSubsolution S a b c f u) {X₀ : E × ℝ} (hX₀ : X₀ ∈ S) (R : ℝ) :
    IsIntSub S a b c f u X₀ False R := by
  obtain ⟨V, hX₀V, θ, hθ, hle, heq, hineq⟩ := hu X₀ hX₀
  exact ⟨V, hX₀V, θ, hθ, hle, heq, hineq, False.elim⟩

/-- A function touching `g(·, t₀)` from below at a boundary point, with
`v · Dθ + r θ ≤ 0`, gives boundary subsolution data. -/
theorem isBdrySub_of_touch {Ω : Set E} {T : ℝ} {u : E × ℝ → ℝ} {X₀ : E × ℝ}
    (hX₀ : X₀.2 ∈ Icc 0 T) {V : Set (E × ℝ)} {θ : E × ℝ → ℝ} (hθ : IsC21On V θ) (hX₀V : X₀ ∈ V)
    (hle : ∀ X ∈ V ∩ (closure Ω ×ˢ Icc 0 T), θ X ≤ u X) (heq : θ X₀ = u X₀) {v : E} {r : ℝ}
    (hB : fderiv ℝ (fun y => θ (y, X₀.2)) X₀.1 v + r * θ X₀ ≤ 0) :
    IsBdrySub Ω v r (fun x => u (x, X₀.2)) X₀.1 := by
  refine ⟨fun x => θ (x, X₀.2), fun _ => 0, fderiv ℝ (fun y => θ (y, X₀.2)) X₀.1, fun _ => 0,
    (IsC21On.differentiableAt_slice hθ hX₀V).hasFDerivAt, continuousOn_const,
    continuousOn_const, fun x _ => hasFDerivAt_const 0 x, ?_, ?_, ?_⟩
  · have hV : {y : E | (y, X₀.2) ∈ V} ∈ 𝓝 X₀.1 :=
      slice_mem_nhds (IsC21On.isOpen hθ) (by simpa using hX₀V)
    filter_upwards [nhdsWithin_le_nhds hV, self_mem_nhdsWithin] with x hxV hx
    simpa using hle (x, X₀.2) ⟨hxV, hx, hX₀⟩
  · simpa using heq
  · simpa using hB

/-- A constant `M` with `r M ≥ 0` gives boundary supersolution data. -/
theorem isBdrySuper_const {Ω : Set E} {v : E} {r M : ℝ} (hM : 0 ≤ r * M) (z : E) :
    IsBdrySuper Ω v r (fun _ => M) z := by
  refine ⟨fun _ => M, fun _ => 0, 0, fun _ => 0, hasFDerivAt_const M z, continuousOn_const,
    continuousOn_const, fun x _ => hasFDerivAt_const 0 x, ?_, ?_, ?_⟩
  · exact Eventually.of_forall fun x => by simp
  · simp
  · simpa using hM

/-! ### Weak maximum principle (Theorem 1.1.3) -/

/-- The parabolic boundary `Ω̄_T \ Ω_T` contains `Ω̄ × {0}` and `∂Ω × [0, T]`. -/
theorem mem_parabolicBoundary_of_zero {Ω : Set E} {T : ℝ} (hT : 0 ≤ T) {x : E}
    (hx : x ∈ closure Ω) : (x, (0 : ℝ)) ∈ (closure Ω ×ˢ Icc 0 T) \ (Ω ×ˢ Ioc 0 T) :=
  ⟨⟨hx, left_mem_Icc.2 hT⟩, fun h => lt_irrefl _ h.2.1⟩

theorem mem_parabolicBoundary_of_frontier {Ω : Set E} (hΩ : IsOpen Ω) {T : ℝ} {X : E × ℝ}
    (hx : X.1 ∈ frontier Ω) (ht : X.2 ∈ Icc 0 T) :
    X ∈ (closure Ω ×ˢ Icc 0 T) \ (Ω ×ˢ Ioc 0 T) :=
  ⟨⟨frontier_subset_closure hx, ht⟩, fun h => (hΩ.frontier_eq ▸ hx).2 h.1⟩

/-- Ellipticity in the form consumed by the core. -/
theorem ell_nonneg {S : Set (E × ℝ)} {a : E × ℝ → Matrix (Fin N) (Fin N) ℝ}
    (h : ∃ lam0 : ℝ, 0 < lam0 ∧ ∀ X ∈ S, ∀ ξ : E, lam0 * ‖ξ‖ ^ 2 ≤ ∑ i, ∑ j, a X i j * ξ i * ξ j) :
    ∀ X ∈ S, ∀ ξ : E, 0 ≤ ∑ i, ∑ j, a X i j * ξ i * ξ j := by
  obtain ⟨lam0, hlam0, hell⟩ := h
  intro X hX ξ
  exact le_trans (by positivity) (hell X hX ξ)

/-- **Weak maximum principle with a constant bound** (Lam–Lou, Theorem 1.1.3). Let `u ∈ C(Ω̄_T)`
satisfy `u_t + L u ≤ 0` in `Ω_T` in the generalized sense and `u ≤ M` on `PΩ_T`, where
`c M ≤ 0` in `Ω_T`. Then `u ≤ M` in `Ω̄_T`. -/
theorem le_const_of_genSub {Ω : Set E} {T : ℝ} {a : E × ℝ → Matrix (Fin N) (Fin N) ℝ}
    {b : E × ℝ → E} {c : E × ℝ → ℝ} (hset : IsParabolicSetting Ω T a b c) {u : E × ℝ → ℝ}
    (hu_cont : ContinuousOn u (closure Ω ×ˢ Icc 0 T))
    (hu : IsParabolicGenSubsolution (Ω ×ˢ Ioc 0 T) a b c (fun _ _ _ => 0) u) {M : ℝ}
    (hcM : ∀ X ∈ Ω ×ˢ Ioc 0 T, c X * M ≤ 0)
    (hPu : ∀ X ∈ ((closure Ω ×ˢ Icc 0 T) \ (Ω ×ˢ Ioc 0 T)), u X ≤ M) :
    ∀ X ∈ closure Ω ×ˢ Icc 0 T, u X ≤ M := by
  obtain ⟨hΩ, hT, ha, hb, hc, hell⟩ := hset
  have hΩo := (isSmoothConnectedDomain_iff.mp hΩ).1.isOpen
  refine le_of_data (w₂ := fun _ => M) hΩ hT.le ha hb hc (ell_nonneg hell) (f := fun _ _ _ => 0)
    continuousOn_const (fun _ => ⟨0, fun _ _ _ _ _ _ _ _ => by simp⟩) hu_cont continuousOn_const
    (fun x hx => hPu _ (mem_parabolicBoundary_of_zero hT.le (subset_closure hx)))
    (fun _ _ => ⟨0, fun X₀ hX₀ _ => ⟨False, True, Or.inr trivial,
      isIntSub_of_genSub hu hX₀ 0, isIntSuper_const (hcM X₀ hX₀) True⟩⟩)
    (fun X₀ hX₀ => Or.inl (hPu X₀ (mem_parabolicBoundary_of_frontier hΩo hX₀.1
      (Ioc_subset_Icc_self hX₀.2))))

/-- The parabolic boundary is compact. -/
theorem isCompact_parabolicBoundary {Ω : Set E} (hΩ : IsSmoothConnectedDomain Ω) (T : ℝ) :
    IsCompact ((closure Ω ×ˢ Icc 0 T) \ (Ω ×ˢ Ioc 0 T)) := by
  have hΩb := (isSmoothConnectedDomain_iff.mp hΩ).1
  have hK : IsCompact (closure Ω ×ˢ Icc 0 T) := hΩb.isBounded.isCompact_closure.prod isCompact_Icc
  have e : (closure Ω ×ˢ Icc 0 T) \ (Ω ×ˢ Ioc 0 T) =
      (closure Ω ×ˢ Icc 0 T) ∩ (Ω ×ˢ Ioi 0)ᶜ := by
    ext X
    simp only [Set.mem_sdiff, mem_inter_iff, mem_compl_iff, mem_prod, mem_Icc, mem_Ioi]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨h1, fun h => h2 ⟨h.1, h.2, h1.2.2⟩⟩
    · rintro ⟨h1, h2⟩
      exact ⟨h1, fun h => h2 ⟨h.1, h.2.1⟩⟩
  rw [e]
  exact hK.inter_right (isClosed_compl_iff.2 (hΩb.isOpen.prod isOpen_Ioi))

/-- **Lam–Lou, Theorem 1.1.3, part 2**, internal form: every value in `Ω̄_T` is at most
`u⁺(Y)` for some `Y ∈ PΩ_T`. -/
theorem exists_le_max_of_genSub {Ω : Set E} {T : ℝ} {a : E × ℝ → Matrix (Fin N) (Fin N) ℝ}
    {b : E × ℝ → E} {c : E × ℝ → ℝ} (hset : IsParabolicSetting Ω T a b c) {u : E × ℝ → ℝ}
    (hu_cont : ContinuousOn u (closure Ω ×ˢ Icc 0 T))
    (hu : IsParabolicGenSubsolution (Ω ×ˢ Ioc 0 T) a b c (fun _ _ _ => 0) u)
    (hc : ∀ X ∈ (Ω ×ˢ Ioc 0 T), c X ≤ 0) :
    ∀ X ∈ (closure Ω ×ˢ Icc 0 T), ∃ Y ∈ ((closure Ω ×ˢ Icc 0 T) \ (Ω ×ˢ Ioc 0 T)),
      u X ≤ max (u Y) 0 := by
  intro X hX
  have hP := isCompact_parabolicBoundary hset.1 T
  have hne : ((closure Ω ×ˢ Icc 0 T) \ (Ω ×ˢ Ioc 0 T)).Nonempty :=
    ⟨_, mem_parabolicBoundary_of_zero hset.2.1.le hX.1⟩
  have hc' : ContinuousOn (fun x => max (u x) 0) ((closure Ω ×ˢ Icc 0 T) \ (Ω ×ˢ Ioc 0 T)) :=
    continuous_max.comp_continuousOn ((hu_cont.mono sdiff_subset).prodMk continuousOn_const)
  obtain ⟨Y, hY, hYmax⟩ := hP.exists_isMaxOn hne hc'
  refine ⟨Y, hY, le_const_of_genSub hset hu_cont hu (M := max (u Y) 0)
    (fun Z hZ => mul_nonpos_of_nonpos_of_nonneg (hc Z hZ) (le_max_right _ _))
    (fun Z hZ => (le_max_left _ _).trans (hYmax hZ)) X hX⟩

/-- **Lam–Lou, Remark 1.1.4**, internal form. -/
theorem exists_abs_le_of_genSub_genSuper {Ω : Set E} {T : ℝ}
    {a : E × ℝ → Matrix (Fin N) (Fin N) ℝ} {b : E × ℝ → E} {c : E × ℝ → ℝ}
    (hset : IsParabolicSetting Ω T a b c) {u : E × ℝ → ℝ}
    (hu_cont : ContinuousOn u (closure Ω ×ˢ Icc 0 T))
    (hsub : IsParabolicGenSubsolution (Ω ×ˢ Ioc 0 T) a b c (fun _ _ _ => 0) u)
    (hsuper : IsParabolicGenSupersolution (Ω ×ˢ Ioc 0 T) a b c (fun _ _ _ => 0) u)
    (hc : ∀ X ∈ (Ω ×ˢ Ioc 0 T), c X ≤ 0) :
    ∀ X ∈ (closure Ω ×ˢ Icc 0 T), ∃ Y ∈ ((closure Ω ×ˢ Icc 0 T) \ (Ω ×ˢ Ioc 0 T)),
      |u X| ≤ |u Y| := by
  intro X hX
  have hneg : IsParabolicGenSubsolution (Ω ×ˢ Ioc 0 T) a b c (fun _ _ _ => 0)
      (fun X => -u X) := by
    have := isParabolicGenSupersolution_iff_neg.1 hsuper
    simpa using this
  rcases le_total 0 (u X) with h | h
  · obtain ⟨Y, hY, hle⟩ := exists_le_max_of_genSub hset hu_cont hsub hc X hX
    refine ⟨Y, hY, ?_⟩
    rw [abs_of_nonneg h]
    exact hle.trans (max_le (le_abs_self _) (abs_nonneg _))
  · obtain ⟨Y, hY, hle⟩ := exists_le_max_of_genSub hset hu_cont.neg hneg hc X hX
    refine ⟨Y, hY, ?_⟩
    rw [abs_of_nonpos h]
    exact hle.trans (max_le (neg_le_abs _) (abs_nonneg _))

/-! ### The oblique boundary case (Theorem 1.1.9, part 1) -/

/-- **Lam–Lou, Theorem 1.1.9, part 1**, internal form (conclusion on `Ω̄_T`). -/
theorem nonpos_of_genSub_oblique {Ω : Set E} {T : ℝ} {a : E × ℝ → Matrix (Fin N) (Fin N) ℝ}
    {b : E × ℝ → E} {c : E × ℝ → ℝ} {p : E × ℝ → E} {p0 : E × ℝ → ℝ}
    (hset : IsParabolicObliqueSetting Ω T a b c p p0) {u : E × ℝ → ℝ}
    (hu_cont : ContinuousOn u (closure Ω ×ˢ Icc 0 T))
    (hu : IsParabolicGenSubsolution (Ω ×ˢ Ioc 0 T) a b c (fun _ _ _ => 0) u)
    (hB : IsParabolicGenBoundarySubsolution (frontier Ω ×ˢ Ioc 0 T) (closure Ω ×ˢ Icc 0 T) p p0
      (fun _ => 0) u)
    (h0 : ∀ x ∈ Ω, u (x, 0) ≤ 0) :
    ∀ X ∈ closure Ω ×ˢ Icc 0 T, u X ≤ 0 := by
  obtain ⟨⟨hΩ, hT, ha, hb, hc, hell⟩, hp, hp0⟩ := hset
  refine le_of_data (w₂ := fun _ => 0) hΩ hT.le ha hb hc (ell_nonneg hell) (f := fun _ _ _ => 0)
    continuousOn_const (fun _ => ⟨0, fun _ _ _ _ _ _ _ _ => by simp⟩) hu_cont continuousOn_const
    h0 (fun _ _ => ⟨0, fun X₀ hX₀ _ => ⟨False, True, Or.inr trivial,
      isIntSub_of_genSub hu hX₀ 0, isIntSuper_const (by simp) True⟩⟩) ?_
  intro X₀ hX₀
  have hX₀' : X₀ ∈ frontier Ω ×ˢ Icc 0 T := ⟨hX₀.1, Ioc_subset_Icc_self hX₀.2⟩
  obtain ⟨V, hX₀V, θ, hθ, hle, heq, hineq⟩ := hB X₀ hX₀
  exact Or.inr ⟨p X₀, p0 X₀, hp X₀ hX₀', hp0 X₀ hX₀',
    (isBdrySub_of_touch (Ioc_subset_Icc_self hX₀.2) hθ hX₀V hle heq hineq).sub_super
      (isBdrySuper_const (M := 0) (by simp) _)⟩

end ReactionDiffusionLib.LamLou.Internal.Ch01Cmp

end
