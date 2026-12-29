/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.LamLou.Internal.GenMaxPrinciple.Dichotomy

/-!
# Lam–Lou, Lemma 1.3.9 and Corollary 1.3.10 (internal forms)

K.-Y. Lam and Y. Lou, *Introduction to Reaction-Diffusion Equations*, Springer 2022.

**Lemma 1.3.9** (p. 18). If `w ∈ C(Ω̄')`, `w > 0` in `Ω̄'`, is a generalized supersolution of
`L w ≥ 0` in `Ω'`, `B w ≥ 0` on `∂Ω' ∩ ∂Ω`, then every `u ∈ C(Ω̄)` with `L u ≤ 0` in `Ω'`,
`B u ≤ 0` on `∂Ω' ∩ ∂Ω` (generalized sense) and `u ≤ 0` on `∂Ω' ∩ Ω` satisfies `u ≡ 0` in `Ω'` or
`u < 0` in `Ω' ∪ ((∂Ω' ∩ ∂Ω) ∖ closure (∂Ω' ∩ Ω))` (our reading of the
part of `∂Ω' ∩ ∂Ω` where the strict conclusion is asserted).

**Corollary 1.3.10** (p. 19). With `Ω' = Ω`: `u < 0` in `Ω̄`, or `u ≡ 0` in `Ω̄`, or `u = k w` in
`Ω` for some `k > 0` and `w` is then a generalized subsolution (our reading of the third
alternative).

The proof is the book's: with `M = max_{Ω̄'} u / w`, the function `v = u - M w` (if `M ≥ 0`) is
a nonpositive generalized subsolution vanishing at a point of `Ω̄'`, and
`dichotomy_of_isSubTouchedAt` (strong maximum principle and Hopf lemma) applies.

The hypotheses are those of the frozen statements with the standing setting
`IsObliqueEllipticSetting` split into its components (`p₀ ≥ 0` is not used) and the generalized
sub- and supersolution properties of Definition 1.2.2 written out.

## Main statements

* `ReactionDiffusionLib.LamLou.Internal.exists_le_mul_of_isCompact`
* `ReactionDiffusionLib.LamLou.Internal.lemma139_main`
* `ReactionDiffusionLib.LamLou.Internal.cor1310_main`

## References

* K.-Y. Lam and Y. Lou, *Introduction to Reaction-Diffusion Equations*, Springer, 2022,
  Lemma 1.3.9 (p. 18) and Corollary 1.3.10 (p. 19) with their proofs.
-/

public section

namespace ReactionDiffusionLib.LamLou.Internal

open Filter Metric Set Topology TauCeti.PDE
open scoped RealInnerProductSpace

variable {n : ℕ}

/-- On a nonempty compact set, a continuous `u` and a positive continuous `w` satisfy
`u ≤ M w` with `M = u(x₀) / w(x₀)` the maximum of `u / w`, attained at `x₀`. -/
theorem exists_le_mul_of_isCompact {S : Set (EuclideanSpace ℝ (Fin n))} (hS : IsCompact S)
    (hne : S.Nonempty) {u w : EuclideanSpace ℝ (Fin n) → ℝ} (hu : ContinuousOn u S)
    (hw : ContinuousOn w S) (hpos : ∀ x ∈ S, 0 < w x) :
    ∃ x₀ ∈ S, ∀ x ∈ S, u x ≤ u x₀ / w x₀ * w x := by
  obtain ⟨x₀, hx₀, hmax⟩ := hS.exists_isMaxOn hne (hu.div hw fun x hx ↦ (hpos x hx).ne')
  refine ⟨x₀, hx₀, fun x hx ↦ ?_⟩
  have h := hmax hx
  simp only [mem_ofPred_eq, Pi.div_apply] at h
  rwa [div_le_iff₀ (hpos x hx)] at h

/-- A function continuous on `closure s` and vanishing on `s` vanishes on `closure s`. -/
theorem eq_zero_on_closure {s : Set (EuclideanSpace ℝ (Fin n))}
    {v : EuclideanSpace ℝ (Fin n) → ℝ} (hv : ContinuousOn v (closure s))
    (h0 : ∀ x ∈ s, v x = 0) : ∀ x ∈ closure s, v x = 0 := by
  have hC : IsClosed (closure s ∩ v ⁻¹' {0}) :=
    hv.preimage_isClosed_of_isClosed isClosed_closure isClosed_singleton
  have hsub : s ⊆ closure s ∩ v ⁻¹' {0} := fun z hz ↦ ⟨subset_closure hz, h0 z hz⟩
  intro x hx
  exact (closure_minimal hsub hC hx).2

/-- A function continuous on `closure t` and nonpositive on `s ⊆ t` is nonpositive on
`closure s`. -/
theorem nonpos_on_closure {s t : Set (EuclideanSpace ℝ (Fin n))}
    {v : EuclideanSpace ℝ (Fin n) → ℝ} (hv : ContinuousOn v (closure t)) (hst : s ⊆ t)
    (h0 : ∀ x ∈ s, v x ≤ 0) : ∀ x ∈ closure s, v x ≤ 0 := by
  have hC : IsClosed (closure t ∩ v ⁻¹' Iic 0) :=
    hv.preimage_isClosed_of_isClosed isClosed_closure isClosed_Iic
  have hsub : s ⊆ closure t ∩ v ⁻¹' Iic 0 := fun z hz ↦ ⟨subset_closure (hst hz), h0 z hz⟩
  intro x hx
  exact (closure_minimal hsub hC hx).2

/-- A proper nonempty open subset `Ω'` of a connected open set `Ω` has a boundary point in `Ω`. -/
theorem frontier_inter_nonempty {Ω Ω' : Set (EuclideanSpace ℝ (Fin n))} (hΩc : IsPreconnected Ω)
    (hΩ'o : IsOpen Ω') (hΩ'ne : Ω'.Nonempty) (hsub : Ω' ⊆ Ω) (hne : Ω' ≠ Ω) :
    (frontier Ω' ∩ Ω).Nonempty := by
  by_contra hemp
  rw [not_nonempty_iff_eq_empty] at hemp
  have hcov : Ω ⊆ Ω' ∪ (closure Ω')ᶜ := fun x hx ↦ by
    by_cases hcl : x ∈ closure Ω'
    · left
      by_contra hx'
      have : x ∈ frontier Ω' ∩ Ω := ⟨by rw [hΩ'o.frontier_eq]; exact ⟨hcl, hx'⟩, hx⟩
      rw [hemp] at this
      exact this
    · exact Or.inr hcl
  obtain ⟨x, hx⟩ := hΩ'ne
  have := hΩc.subset_left_of_subset_union hΩ'o isClosed_closure.isOpen_compl
    (disjoint_compl_right.mono_right (compl_subset_compl.2 subset_closure)) hcov
    ⟨x, hsub hx, hx⟩
  exact hne (subset_antisymm hsub this)

/-- **Internal form of Lam–Lou, Lemma 1.3.9** (p. 18), with the standing setting split into its
components and the generalized sub- and supersolution properties (Definition 1.2.2) written
out. -/
theorem lemma139_main {Ω Ω' : Set (EuclideanSpace ℝ (Fin n))}
    {a : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {b p : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {c p0 : EuclideanSpace ℝ (Fin n) → ℝ} (hΩ : IsSmoothConnectedDomain Ω)
    (ha : ContinuousOn a (closure Ω)) (hb : ContinuousOn b (closure Ω))
    (hc : ContinuousOn c (closure Ω))
    (hell : ∃ lam0 : ℝ, 0 < lam0 ∧ ∀ x ∈ Ω, ∀ ξ : EuclideanSpace ℝ (Fin n),
      lam0 * ‖ξ‖ ^ 2 ≤ ∑ i, ∑ j, a x i j * ξ i * ξ j)
    (hp : ∀ x ∈ frontier Ω, 0 < inner ℝ (p x) (-inwardUnitNormal Ω x))
    (hΩ'_open : IsOpen Ω') (hΩ'_conn : IsConnected Ω') (hΩ'_sub : Ω' ⊆ Ω) (hΩ'_ne : Ω' ≠ Ω)
    {w : EuclideanSpace ℝ (Fin n) → ℝ} (hw_cont : ContinuousOn w (closure Ω'))
    (hw_pos : ∀ x ∈ closure Ω', 0 < w x)
    (hw : ∀ x₀ ∈ Ω' ∪ (frontier Ω' ∩ frontier Ω),
      ∃ V : Set (EuclideanSpace ℝ (Fin n)), IsOpen V ∧ x₀ ∈ V ∧
        ∃ θ : EuclideanSpace ℝ (Fin n) → ℝ, ContDiffOn ℝ 2 θ V ∧
          (∀ x ∈ V ∩ closure Ω', w x ≤ θ x) ∧ θ x₀ = w x₀ ∧
          (x₀ ∈ Ω' → 0 * θ x₀ ≤ -nonDivergenceOp a b c θ x₀) ∧
          (x₀ ∈ frontier Ω' ∩ frontier Ω → 0 ≤ fderiv ℝ θ x₀ (p x₀) + p0 x₀ * θ x₀))
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu_cont : ContinuousOn u (closure Ω))
    (hu : ∀ x₀ ∈ Ω' ∪ (frontier Ω' ∩ frontier Ω),
      ∃ V : Set (EuclideanSpace ℝ (Fin n)), IsOpen V ∧ x₀ ∈ V ∧
        ∃ θ : EuclideanSpace ℝ (Fin n) → ℝ, ContDiffOn ℝ 2 θ V ∧
          (∀ x ∈ V ∩ closure Ω', θ x ≤ u x) ∧ θ x₀ = u x₀ ∧
          (x₀ ∈ Ω' → -nonDivergenceOp a b c θ x₀ ≤ 0 * θ x₀) ∧
          (x₀ ∈ frontier Ω' ∩ frontier Ω → fderiv ℝ θ x₀ (p x₀) + p0 x₀ * θ x₀ ≤ 0))
    (hu_bdry : ∀ x ∈ frontier Ω' ∩ Ω, u x ≤ 0) :
    (∀ x ∈ Ω', u x = 0) ∨
      ∀ x ∈ Ω' ∪ ((frontier Ω' ∩ frontier Ω) \ closure (frontier Ω' ∩ Ω)), u x < 0 := by
  have hΩb := hΩ.isSmoothBoundedDomain
  have hΩc := (isSmoothConnectedDomain_iff.1 hΩ).2
  obtain ⟨lam, hlam, hell'⟩ := hell
  obtain ⟨K, hK⟩ := exists_coeff_bound hΩb.isBounded ha hb hc
  have hK' : ∀ x ∈ Ω, (∀ i j, |a x i j| ≤ K) ∧ ‖b x‖ ≤ K ∧ |c x| ≤ K :=
    fun x hx ↦ hK x (subset_closure hx)
  have hcl' : closure Ω' ⊆ closure Ω := closure_mono hΩ'_sub
  obtain ⟨x₀, hx₀, hmax⟩ := exists_le_mul_of_isCompact
    (hΩb.isBounded.subset hΩ'_sub).isCompact_closure hΩ'_conn.nonempty.closure
    (hu_cont.mono hcl') hw_cont hw_pos
  set M := u x₀ / w x₀ with hMdef
  have hS : ∀ x ∈ Ω' ∪ ((frontier Ω' ∩ frontier Ω) \ closure (frontier Ω' ∩ Ω)),
      x ∈ closure Ω' := fun x hx ↦
    hx.elim (fun h ↦ subset_closure h) fun h ↦ frontier_subset_closure h.1.1
  rcases lt_or_ge M 0 with hM | hM
  · exact Or.inr fun x hx ↦ (hmax x (hS x hx)).trans_lt
      (mul_neg_of_neg_of_pos hM (hw_pos x (hS x hx)))
  set v : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ u x - M * w x with hv
  have hvle : ∀ x ∈ closure Ω', v x ≤ 0 := fun x hx ↦ by
    simp only [hv]; linarith [hmax x hx]
  have hv0 : v x₀ = 0 := by
    simp only [hv, hMdef, div_mul_cancel₀ _ (hw_pos x₀ hx₀).ne', sub_self]
  have hvc : ContinuousOn v (closure Ω') :=
    (hu_cont.mono hcl').sub (continuousOn_const.mul hw_cont)
  have htouch : ∀ x ∈ Ω', IsSubTouchedAt a b c v x := fun x hx ↦ by
    obtain ⟨V, hV, hxV, θ, hθ, hθle, hθeq, hθL, -⟩ := hu x (Or.inl hx)
    obtain ⟨V', hV', hxV', θ', hθ', hθ'ge, hθ'eq, hθ'L, -⟩ := hw x (Or.inl hx)
    exact isSubTouchedAt_sub_mul hΩ'_open hx hM hV hxV hθ hθle hθeq (hθL hx) hV' hxV' hθ'
      hθ'ge hθ'eq (hθ'L hx)
  have hbdry : ∀ x ∈ frontier Ω' ∩ frontier Ω, ∃ ϑ : EuclideanSpace ℝ (Fin n) → ℝ,
      DifferentiableAt ℝ ϑ x ∧ (∀ᶠ z in 𝓝 x, z ∈ closure Ω' → ϑ z ≤ v z) ∧ ϑ x = v x ∧
        fderiv ℝ ϑ x (p x) + p0 x * ϑ x ≤ 0 := fun x hx ↦ by
    obtain ⟨V, hV, hxV, θ, hθ, hθle, hθeq, -, hθB⟩ := hu x (Or.inr hx)
    obtain ⟨V', hV', hxV', θ', hθ', hθ'ge, hθ'eq, -, hθ'B⟩ := hw x (Or.inr hx)
    exact exists_boundary_touch_sub_mul hM hV hxV hθ hθle hθeq (hθB hx) hV' hxV' hθ' hθ'ge
      hθ'eq (hθ'B hx)
  obtain ⟨g, hgfr, hgΩ⟩ := frontier_inter_nonempty hΩc.isPreconnected hΩ'_open
    hΩ'_conn.nonempty hΩ'_sub hΩ'_ne
  rcases dichotomy_of_isSubTouchedAt hΩb hΩ'_open hΩ'_conn.isPreconnected hΩ'_sub hlam hell' hK'
    hp hvc hvle htouch hbdry with h0 | hneg
  · -- `v ≡ 0`: at a point of `∂Ω' ∩ Ω`, `u ≤ 0 < w` forces `M = 0`.
    have hvg : v g = 0 := eq_zero_on_closure hvc h0 g (frontier_subset_closure hgfr)
    have hug := hu_bdry g ⟨hgfr, hgΩ⟩
    have hwg := hw_pos g (frontier_subset_closure hgfr)
    have hM0 : M = 0 := by
      simp only [hv] at hvg
      nlinarith
    refine Or.inl fun x hx ↦ ?_
    have := h0 x hx
    simpa [hv, hM0] using this
  · -- `v < 0` there, so the zero `x₀` of `v` lies in `closure (∂Ω' ∩ Ω)`, where `u ≤ 0`.
    have hx₀Γ : x₀ ∈ closure (frontier Ω' ∩ Ω) := by
      by_contra hx₀Γ
      have hx₀Ω' : x₀ ∉ Ω' := fun h ↦ (hneg x₀ (Or.inl h)).ne hv0
      have hfr : x₀ ∈ frontier Ω' := by rw [hΩ'_open.frontier_eq]; exact ⟨hx₀, hx₀Ω'⟩
      by_cases hx₀Ω : x₀ ∈ Ω
      · exact hx₀Γ (subset_closure ⟨hfr, hx₀Ω⟩)
      · have hx₀fr : x₀ ∈ frontier Ω := by
          rw [hΩb.isOpen.frontier_eq]; exact ⟨hcl' hx₀, hx₀Ω⟩
        exact (hneg x₀ (Or.inr ⟨⟨hfr, hx₀fr⟩, hx₀Γ⟩)).ne hv0
    have hux₀ : u x₀ ≤ 0 := nonpos_on_closure hu_cont inter_subset_right
      (fun x hx ↦ hu_bdry x hx) x₀ hx₀Γ
    have hwx₀ := hw_pos x₀ hx₀
    have hM0 : M = 0 := by
      simp only [hv] at hv0
      nlinarith
    refine Or.inr fun x hx ↦ ?_
    have := hneg x hx
    simpa [hv, hM0] using this

/-- **Internal form of Lam–Lou, Corollary 1.3.10** (p. 19), with the standing setting split into
its components and the generalized sub- and supersolution properties (Definition 1.2.2, `D = Ω`)
written out. -/
theorem cor1310_main {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {a : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {b p : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {c p0 : EuclideanSpace ℝ (Fin n) → ℝ} (hΩ : IsSmoothConnectedDomain Ω)
    (ha : ContinuousOn a (closure Ω)) (hb : ContinuousOn b (closure Ω))
    (hc : ContinuousOn c (closure Ω))
    (hell : ∃ lam0 : ℝ, 0 < lam0 ∧ ∀ x ∈ Ω, ∀ ξ : EuclideanSpace ℝ (Fin n),
      lam0 * ‖ξ‖ ^ 2 ≤ ∑ i, ∑ j, a x i j * ξ i * ξ j)
    (hp : ∀ x ∈ frontier Ω, 0 < inner ℝ (p x) (-inwardUnitNormal Ω x))
    {w : EuclideanSpace ℝ (Fin n) → ℝ} (hw_cont : ContinuousOn w (closure Ω))
    (hw_pos : ∀ x ∈ closure Ω, 0 < w x)
    (hw : ∀ x₀ ∈ Ω ∪ (frontier Ω ∩ frontier Ω),
      ∃ V : Set (EuclideanSpace ℝ (Fin n)), IsOpen V ∧ x₀ ∈ V ∧
        ∃ θ : EuclideanSpace ℝ (Fin n) → ℝ, ContDiffOn ℝ 2 θ V ∧
          (∀ x ∈ V ∩ closure Ω, w x ≤ θ x) ∧ θ x₀ = w x₀ ∧
          (x₀ ∈ Ω → 0 * θ x₀ ≤ -nonDivergenceOp a b c θ x₀) ∧
          (x₀ ∈ frontier Ω ∩ frontier Ω → 0 ≤ fderiv ℝ θ x₀ (p x₀) + p0 x₀ * θ x₀))
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu_cont : ContinuousOn u (closure Ω))
    (hu : ∀ x₀ ∈ Ω ∪ (frontier Ω ∩ frontier Ω),
      ∃ V : Set (EuclideanSpace ℝ (Fin n)), IsOpen V ∧ x₀ ∈ V ∧
        ∃ θ : EuclideanSpace ℝ (Fin n) → ℝ, ContDiffOn ℝ 2 θ V ∧
          (∀ x ∈ V ∩ closure Ω, θ x ≤ u x) ∧ θ x₀ = u x₀ ∧
          (x₀ ∈ Ω → -nonDivergenceOp a b c θ x₀ ≤ 0 * θ x₀) ∧
          (x₀ ∈ frontier Ω ∩ frontier Ω → fderiv ℝ θ x₀ (p x₀) + p0 x₀ * θ x₀ ≤ 0)) :
    (∀ x ∈ closure Ω, u x < 0) ∨ (∀ x ∈ closure Ω, u x = 0) ∨
      ∃ k : ℝ, 0 < k ∧ (∀ x ∈ Ω, u x = k * w x) ∧
        ∀ x₀ ∈ Ω ∪ (frontier Ω ∩ frontier Ω),
          ∃ V : Set (EuclideanSpace ℝ (Fin n)), IsOpen V ∧ x₀ ∈ V ∧
            ∃ θ : EuclideanSpace ℝ (Fin n) → ℝ, ContDiffOn ℝ 2 θ V ∧
              (∀ x ∈ V ∩ closure Ω, θ x ≤ w x) ∧ θ x₀ = w x₀ ∧
              (x₀ ∈ Ω → -nonDivergenceOp a b c θ x₀ ≤ 0 * θ x₀) ∧
              (x₀ ∈ frontier Ω ∩ frontier Ω →
                fderiv ℝ θ x₀ (p x₀) + p0 x₀ * θ x₀ ≤ 0) := by
  have hΩb := hΩ.isSmoothBoundedDomain
  have hΩc := (isSmoothConnectedDomain_iff.1 hΩ).2
  have hΩo := hΩb.isOpen
  obtain ⟨lam, hlam, hell'⟩ := hell
  obtain ⟨K, hK⟩ := exists_coeff_bound hΩb.isBounded ha hb hc
  have hK' : ∀ x ∈ Ω, (∀ i j, |a x i j| ≤ K) ∧ ‖b x‖ ≤ K ∧ |c x| ≤ K :=
    fun x hx ↦ hK x (subset_closure hx)
  obtain ⟨x₀, hx₀, hmax⟩ := exists_le_mul_of_isCompact hΩb.isCompact_closure
    hΩc.nonempty.closure hu_cont hw_cont hw_pos
  set M := u x₀ / w x₀ with hMdef
  rcases lt_or_ge M 0 with hM | hM
  · exact Or.inl fun x hx ↦ (hmax x hx).trans_lt (mul_neg_of_neg_of_pos hM (hw_pos x hx))
  set v : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ u x - M * w x with hv
  have hvle : ∀ x ∈ closure Ω, v x ≤ 0 := fun x hx ↦ by
    simp only [hv]; linarith [hmax x hx]
  have hv0 : v x₀ = 0 := by
    simp only [hv, hMdef, div_mul_cancel₀ _ (hw_pos x₀ hx₀).ne', sub_self]
  have hvc : ContinuousOn v (closure Ω) := hu_cont.sub (continuousOn_const.mul hw_cont)
  have htouch : ∀ x ∈ Ω, IsSubTouchedAt a b c v x := fun x hx ↦ by
    obtain ⟨V, hV, hxV, θ, hθ, hθle, hθeq, hθL, -⟩ := hu x (Or.inl hx)
    obtain ⟨V', hV', hxV', θ', hθ', hθ'ge, hθ'eq, hθ'L, -⟩ := hw x (Or.inl hx)
    exact isSubTouchedAt_sub_mul hΩo hx hM hV hxV hθ hθle hθeq (hθL hx) hV' hxV' hθ'
      hθ'ge hθ'eq (hθ'L hx)
  have hbdry : ∀ x ∈ frontier Ω ∩ frontier Ω, ∃ ϑ : EuclideanSpace ℝ (Fin n) → ℝ,
      DifferentiableAt ℝ ϑ x ∧ (∀ᶠ z in 𝓝 x, z ∈ closure Ω → ϑ z ≤ v z) ∧ ϑ x = v x ∧
        fderiv ℝ ϑ x (p x) + p0 x * ϑ x ≤ 0 := fun x hx ↦ by
    obtain ⟨V, hV, hxV, θ, hθ, hθle, hθeq, -, hθB⟩ := hu x (Or.inr hx)
    obtain ⟨V', hV', hxV', θ', hθ', hθ'ge, hθ'eq, -, hθ'B⟩ := hw x (Or.inr hx)
    exact exists_boundary_touch_sub_mul hM hV hxV hθ hθle hθeq (hθB hx) hV' hxV' hθ' hθ'ge
      hθ'eq (hθ'B hx)
  rcases dichotomy_of_isSubTouchedAt hΩb hΩo hΩc.isPreconnected subset_rfl hlam hell' hK'
    hp hvc hvle htouch hbdry with h0 | hneg
  · have h0' := eq_zero_on_closure hvc h0
    have huw : ∀ x ∈ closure Ω, u x = M * w x := fun x hx ↦ by
      have := h0' x hx
      simp only [hv] at this
      linarith
    rcases hM.lt_or_eq with hMpos | hM0
    · refine Or.inr (Or.inr ⟨M, hMpos, fun x hx ↦ huw x (subset_closure hx), fun y hy ↦ ?_⟩)
      have hycl : y ∈ closure Ω :=
        hy.elim (fun h ↦ subset_closure h) fun h ↦ frontier_subset_closure h.1
      obtain ⟨V, hV, hyV, θ, hθ, hθle, hθeq, hθL, hθB⟩ := hu y hy
      have hθd : DifferentiableAt ℝ θ y :=
        (hθ.contDiffAt (hV.mem_nhds hyV)).differentiableAt two_ne_zero
      have hMinv : 0 < M⁻¹ := inv_pos.2 hMpos
      refine ⟨V, hV, hyV, M⁻¹ • θ, hθ.const_smul M⁻¹, fun x hx ↦ ?_, ?_, fun hyΩ ↦ ?_,
        fun hyfr ↦ ?_⟩
      · have h1 := mul_le_mul_of_nonneg_left (hθle x hx) hMinv.le
        rw [huw x hx.2, ← mul_assoc, inv_mul_cancel₀ hMpos.ne', one_mul] at h1
        simpa using h1
      · simp only [Pi.smul_apply, smul_eq_mul, hθeq, huw y hycl, ← mul_assoc,
          inv_mul_cancel₀ hMpos.ne', one_mul]
      · rw [nonDivergenceOp_smul]
        have := hθL hyΩ
        rw [zero_mul] at this ⊢
        nlinarith
      · rw [fderiv_const_smul hθd]
        simp only [_root_.smul_apply, Pi.smul_apply, smul_eq_mul]
        have := mul_le_mul_of_nonneg_left (hθB hyfr) hMinv.le
        linarith
    · refine Or.inr (Or.inl fun x hx ↦ ?_)
      rw [huw x hx, ← hM0, zero_mul]
  · exfalso
    have hx₀S : x₀ ∈ Ω ∪ ((frontier Ω ∩ frontier Ω) \ closure (frontier Ω ∩ Ω)) := by
      have hempty : frontier Ω ∩ Ω = ∅ := by rw [hΩo.frontier_eq]; exact sdiff_inter_self
      rw [closure_eq_interior_union_frontier, hΩo.interior_eq] at hx₀
      rcases hx₀ with h | h
      · exact Or.inl h
      · exact Or.inr ⟨⟨h, h⟩, by rw [hempty, closure_empty]; exact notMem_empty _⟩
    exact (hneg x₀ hx₀S).ne hv0

end ReactionDiffusionLib.LamLou.Internal

end
