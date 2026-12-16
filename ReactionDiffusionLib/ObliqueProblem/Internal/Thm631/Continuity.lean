/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.ObliqueProblem.Internal.Thm631.BoundaryOp
public import ReactionDiffusionLib.ObliqueProblem.Internal.Thm631.Estimate

/-!
# The method of continuity for the oblique derivative problem

Gilbarg–Trudinger, proof of Theorem 6.31 (pp. 129–130): with `𝔅₁ = C^{2,α}(Ω̄)` and
`𝔅₂ = C^α(Ω̄) × C^{1,α}(∂Ω)`, the map `𝔏 u = (L u, N u)` is bounded, and along the segment
`𝔏_t = (1 - t) 𝔏₀ + t 𝔏₁` (coefficients `(1 - t) d₀ + t d₁`) the estimate (6.81)
`‖u‖_{𝔅₁} ≤ C ‖𝔏_t u‖_{𝔅₂}` holds with `C` independent of `t`, provided the coefficients of both
ends satisfy common bounds and a `sup |u|` bound holds along the segment. If `𝔏₀` is onto, so is
`𝔏₁` (GT Theorem 5.2, PaperLib's `TauCeti.PDE.method_of_continuity`).

Here `𝔅₁` is `ObliqueC2AlphaSpace α _ 0 0` (no boundary condition), `C^{1,α}(∂Ω)` is the
quotient `C1AlphaSpace α Ω ⧸ boundaryZero α Ω`, and boundary data are encoded by extensions.

## Main statements

* `ReactionDiffusionLib.ObliqueProblem.Thm631.obliquePairL`: the map `𝔏 = (L, N)`.
* `ReactionDiffusionLib.ObliqueProblem.Thm631.surjective_of_segment`: the continuity step.
-/

public section

noncomputable section

namespace ReactionDiffusionLib.ObliqueProblem.Thm631

open Set Filter Topology TauCeti TauCeti.PDE
open scoped NNReal InnerProductSpace

variable {n : ℕ} {hn : 0 < n} {α : ℝ≥0} {Ω : Set (EuclideanSpace ℝ (Fin n))}

local notation "Eₙ" => EuclideanSpace ℝ (Fin n)

/-- The space `𝔅₁ = C^{2,α}(Ω̄)`. -/
abbrev B1 (hΩ : IsOpen Ω) (α : ℝ≥0) : Type :=
  ObliqueC2AlphaSpace α hΩ (fun _ ↦ (0 : ℝ)) (fun _ ↦ (0 : Eₙ))

/-- The space `𝔅₂ = C^α(Ω̄) × C^{1,α}(∂Ω)`. -/
abbrev B2 (Ω : Set Eₙ) (α : ℝ≥0) : Type :=
  HolderSpace α Ω ℝ × (C1AlphaSpace α Ω ⧸ boundaryZero α Ω)

/-- The quotient map onto boundary data, as a bounded linear map. -/
@[expose] def boundaryMkL : C1AlphaSpace α Ω →L[ℝ] C1AlphaSpace α Ω ⧸ boundaryZero α Ω :=
  (boundaryZero α Ω).mkQ.mkContinuous 1 fun φ ↦ by
    rw [one_mul]; exact Submodule.Quotient.norm_mk_le _ φ

theorem boundaryMkL_apply (φ : C1AlphaSpace α Ω) :
    boundaryMkL φ = Submodule.Quotient.mk φ := by
  rfl

/-- The coefficients of the oblique derivative problem with common `C^α` / `C^{1,α}` bounds `M`
(entrywise for `a`, in norm for `b`, `β`, `Dβ`, `Dγ`). -/
structure Coeffs (Ω : Set Eₙ) (α : ℝ≥0) (M : ℝ) where
  /-- `aⁱʲ`. -/
  a : Eₙ → Matrix (Fin n) (Fin n) ℝ
  /-- `bⁱ`. -/
  b : Eₙ → Eₙ
  /-- `c`. -/
  c : Eₙ → ℝ
  /-- `β`. -/
  β : Eₙ → Eₙ
  /-- `γ`. -/
  γ : Eₙ → ℝ
  ha : ∀ i j, (∀ x ∈ Ω, |a x i j| ≤ M) ∧ HolderOnWith M.toNNReal α (fun x ↦ a x i j) Ω
  hb : (∀ x ∈ Ω, ‖b x‖ ≤ M) ∧ HolderOnWith M.toNNReal α b Ω
  hc : (∀ x ∈ Ω, |c x| ≤ M) ∧ HolderOnWith M.toNNReal α c Ω
  hβc : ContinuousOn β (closure Ω)
  hβ : C1AlphaBoundOn α M β Ω
  hγc : ContinuousOn γ (closure Ω)
  hγ : C1AlphaBoundOn α M γ Ω

/-- The map `𝔏 u = (L u, [N u])` of GT's proof of Theorem 6.31. -/
def obliquePairL (hα : 0 < α) (hα1 : α < 1) (hΩ : IsC2AlphaDomain hn Ω α) {M : ℝ}
    (hM : 0 ≤ M) (d : Coeffs Ω α M) : B1 hΩ.isOpen α →L[ℝ] B2 Ω α :=
  (nonDivergenceOpL hα hα1 hΩ d.ha d.hb d.hc).prod
    (boundaryMkL.comp (boundaryOpL hα hα1 hΩ hM d.hγc d.hγ.1
      (fun x hx ↦ ⟨by rw [← Real.norm_eq_abs]; exact d.hγ.2.1 x hx, d.hγ.2.2.1 x hx⟩)
      d.hγ.2.2.2 d.hβc d.hβ.1 (fun x hx ↦ ⟨d.hβ.2.1 x hx, d.hβ.2.2.1 x hx⟩) d.hβ.2.2.2))

theorem obliquePairL_fst (hα : 0 < α) (hα1 : α < 1) (hΩ : IsC2AlphaDomain hn Ω α) {M : ℝ}
    (hM : 0 ≤ M) (d : Coeffs Ω α M) (u : B1 hΩ.isOpen α) (x : Ω) :
    (obliquePairL hα hα1 hΩ hM d u).1 x = nonDivergenceOp d.a d.b d.c u.toFun x :=
  nonDivergenceOpL_apply hα hα1 hΩ _ _ _ u x

theorem obliquePairL_snd (hα : 0 < α) (hα1 : α < 1) (hΩ : IsC2AlphaDomain hn Ω α) {M : ℝ}
    (hM : 0 ≤ M) (d : Coeffs Ω α M) (u : B1 hΩ.isOpen α) :
    ∃ ψ : C1AlphaSpace α Ω, (obliquePairL hα hα1 hΩ hM d u).2 = Submodule.Quotient.mk ψ ∧
      ∀ x ∈ closure Ω, ψ.toFun x = d.γ x * u.toFun x + u.gradExt x (d.β x) :=
  ⟨_, rfl, fun _ hx ↦ boundaryOpL_toFun hα hα1 hΩ hM _ _ _ _ _ _ _ _ u hx⟩

/-! ### Convex combinations of coefficients -/

section Segment

variable {X Y : Type*} [PseudoMetricSpace X] [SeminormedAddCommGroup Y] [NormedSpace ℝ Y]

theorem norm_lineMap_le {t M : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) {v w : Y} (hv : ‖v‖ ≤ M)
    (hw : ‖w‖ ≤ M) : ‖(1 - t) • v + t • w‖ ≤ M := by
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, Real.norm_of_nonneg (by linarith [ht.2]),
    Real.norm_of_nonneg ht.1]
  nlinarith [ht.1, ht.2]

theorem abs_lineMap_le {t M v w : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (hv : |v| ≤ M) (hw : |w| ≤ M) :
    |(1 - t) • v + t • w| ≤ M := by
  rw [← Real.norm_eq_abs] at hv hw ⊢
  exact norm_lineMap_le ht hv hw

theorem holderOnWith_lineMap {K : ℝ≥0} {r : ℝ≥0} {s : Set X} {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    {f g : X → Y} (hf : HolderOnWith K r f s) (hg : HolderOnWith K r g s) :
    HolderOnWith K r (fun x ↦ (1 - t) • f x + t • g x) s := by
  refine HolderOnWith.of_dist_le fun x hx y hy ↦ ?_
  rw [dist_eq_norm, show (1 - t) • f x + t • g x - ((1 - t) • f y + t • g y) =
    (1 - t) • (f x - f y) + t • (g x - g y) by simp only [smul_sub]; abel]
  have h1 := hf.dist_le hx hy
  have h2 := hg.dist_le hx hy
  rw [dist_eq_norm] at h1 h2
  exact norm_lineMap_le ht h1 h2

end Segment

/-- `C^{1,α}` bounds are preserved by convex combinations. -/
theorem c1AlphaBoundOn_lineMap {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {M : ℝ}
    (hΩ : IsOpen Ω) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) {f g : Eₙ → F}
    (hf : C1AlphaBoundOn α M f Ω) (hg : C1AlphaBoundOn α M g Ω) :
    C1AlphaBoundOn α M (fun x ↦ (1 - t) • f x + t • g x) Ω := by
  have hd : ∀ x ∈ Ω, fderiv ℝ (fun x ↦ (1 - t) • f x + t • g x) x =
      (1 - t) • fderiv ℝ f x + t • fderiv ℝ g x := fun x hx ↦ by
    have hfx := ((hf.1.contDiffAt (hΩ.mem_nhds hx)).differentiableAt one_ne_zero)
    have hgx := ((hg.1.contDiffAt (hΩ.mem_nhds hx)).differentiableAt one_ne_zero)
    exact ((hfx.hasFDerivAt.const_smul (1 - t)).add (hgx.hasFDerivAt.const_smul t)).fderiv
  refine ⟨(hf.1.const_smul (1 - t)).add (hg.1.const_smul t),
    fun x hx ↦ norm_lineMap_le ht (hf.2.1 x hx) (hg.2.1 x hx),
    fun x hx ↦ by rw [hd x hx]; exact norm_lineMap_le ht (hf.2.2.1 x hx) (hg.2.2.1 x hx), ?_⟩
  exact (holderOnWith_lineMap ht hf.2.2.2 hg.2.2.2).congr fun x hx ↦ (hd x hx).symm

/-- Convex combination of coefficient sets. -/
@[expose] def Coeffs.lineMap {M : ℝ} (hΩ : IsOpen Ω) (d₀ d₁ : Coeffs Ω α M) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) : Coeffs Ω α M where
  a x := (1 - t) • d₀.a x + t • d₁.a x
  b x := (1 - t) • d₀.b x + t • d₁.b x
  c x := (1 - t) • d₀.c x + t • d₁.c x
  β x := (1 - t) • d₀.β x + t • d₁.β x
  γ x := (1 - t) • d₀.γ x + t • d₁.γ x
  ha i j := by
    have he : ∀ x, ((1 - t) • d₀.a x + t • d₁.a x) i j =
        (1 - t) • d₀.a x i j + t • d₁.a x i j := fun x ↦ by
      simp only [Matrix.add_apply, Matrix.smul_apply]
    refine ⟨fun x hx ↦ ?_, (holderOnWith_lineMap ht (d₀.ha i j).2 (d₁.ha i j).2).congr
      fun x _ ↦ (he x).symm⟩
    rw [he x]
    exact abs_lineMap_le ht ((d₀.ha i j).1 x hx) ((d₁.ha i j).1 x hx)
  hb := ⟨fun x hx ↦ norm_lineMap_le ht (d₀.hb.1 x hx) (d₁.hb.1 x hx),
    holderOnWith_lineMap ht d₀.hb.2 d₁.hb.2⟩
  hc := ⟨fun x hx ↦ abs_lineMap_le ht (d₀.hc.1 x hx) (d₁.hc.1 x hx),
    holderOnWith_lineMap ht d₀.hc.2 d₁.hc.2⟩
  hβc := (d₀.hβc.const_smul (1 - t)).add (d₁.hβc.const_smul t)
  hβ := c1AlphaBoundOn_lineMap hΩ ht d₀.hβ d₁.hβ
  hγc := (d₀.hγc.const_smul (1 - t)).add (d₁.hγc.const_smul t)
  hγ := c1AlphaBoundOn_lineMap hΩ ht d₀.hγ d₁.hγ

theorem nonDivergenceOp_lineMap {M : ℝ} (hΩ : IsOpen Ω) (d₀ d₁ : Coeffs Ω α M) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) (u : Eₙ → ℝ) (x : Eₙ) :
    nonDivergenceOp (d₀.lineMap hΩ d₁ ht).a (d₀.lineMap hΩ d₁ ht).b (d₀.lineMap hΩ d₁ ht).c
        u x =
      (1 - t) * nonDivergenceOp d₀.a d₀.b d₀.c u x + t * nonDivergenceOp d₁.a d₁.b d₁.c u x := by
  simp only [nonDivergenceOp_apply, Coeffs.lineMap, Matrix.add_apply, Matrix.smul_apply,
    smul_eq_mul, map_add, map_smul]
  have hs : ∑ i, ∑ j, ((1 - t) * d₀.a x i j + t * d₁.a x i j) *
      fderiv ℝ (fderiv ℝ u) x (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) =
      (1 - t) * ∑ i, ∑ j, d₀.a x i j *
        fderiv ℝ (fderiv ℝ u) x (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) +
      t * ∑ i, ∑ j, d₁.a x i j *
        fderiv ℝ (fderiv ℝ u) x (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hs]
  ring

/-- **The continuity step.** Let `d₀, d₁` be coefficient sets with common bounds `M`, both
strictly elliptic with `λ` and both with `β · ν ≥ κ > 0` on `∂Ω`, and suppose
`sup |u| ≤ C₀ (sup |L_t u| + sup_{∂Ω} |N_t u|)` for every `u ∈ C^{2,α}(Ω̄)` and every
`t ∈ [0, 1]`, where `(L_t, N_t)` has coefficients `(1 - t) d₀ + t d₁`. If `𝔏₀` is onto, then
`𝔏₁` is onto. -/
theorem surjective_of_segment (h630 : Statement630) (hα : 0 < α) (hα1 : α < 1)
    (hΩ : IsC2AlphaDomain hn Ω α) {M lam κ C₀ : ℝ} (hM : 0 ≤ M) (hlam : 0 < lam)
    (hκ : 0 < κ) (hC₀ : 0 ≤ C₀) (d₀ d₁ : Coeffs Ω α M)
    (hell₀ : ∀ x ∈ Ω, ∀ ξ : Eₙ, lam * ‖ξ‖ ^ 2 ≤ ∑ i, ∑ j, d₀.a x i j * ξ i * ξ j)
    (hell₁ : ∀ x ∈ Ω, ∀ ξ : Eₙ, lam * ‖ξ‖ ^ 2 ≤ ∑ i, ∑ j, d₁.a x i j * ξ i * ξ j)
    (hobl₀ : ∀ z ∈ frontier Ω, κ ≤ ⟪d₀.β z, -inwardUnitNormal Ω z⟫_ℝ)
    (hobl₁ : ∀ z ∈ frontier Ω, κ ≤ ⟪d₁.β z, -inwardUnitNormal Ω z⟫_ℝ)
    (hsup : ∀ t (ht : t ∈ Icc (0 : ℝ) 1) (u : B1 hΩ.isOpen α) (F Φ : ℝ), 0 ≤ F → 0 ≤ Φ →
      (∀ x ∈ Ω, |nonDivergenceOp (d₀.lineMap hΩ.isOpen d₁ ht).a
        (d₀.lineMap hΩ.isOpen d₁ ht).b (d₀.lineMap hΩ.isOpen d₁ ht).c u.toFun x| ≤ F) →
      (∀ z ∈ frontier Ω, |(d₀.lineMap hΩ.isOpen d₁ ht).γ z * u.toFun z +
        u.gradExt z ((d₀.lineMap hΩ.isOpen d₁ ht).β z)| ≤ Φ) →
      ∀ x ∈ closure Ω, |u.toFun x| ≤ C₀ * (F + Φ))
    (hsurj : Function.Surjective (obliquePairL hα hα1 hΩ hM d₀)) :
    Function.Surjective (obliquePairL hα hα1 hΩ hM d₁) := by
  obtain ⟨C, hC, hest⟩ := exists_norm_le_of_thm_6_30 (γX := fun _ ↦ (0 : ℝ))
    (βX := fun _ ↦ (0 : Eₙ)) h630 hα hα1 hΩ hlam hM hκ hC₀
  refine method_of_continuity _ _ (C := 2 * C) (by positivity) (fun t ht u ↦ ?_) hsurj
  set d := d₀.lineMap hΩ.isOpen d₁ ht
  set w := ((1 - t) • obliquePairL hα hα1 hΩ hM d₀ + t • obliquePairL hα hα1 hΩ hM d₁) u
  obtain ⟨ψ₀, hψ₀, hψ₀b⟩ := obliquePairL_snd hα hα1 hΩ hM d₀ u
  obtain ⟨ψ₁, hψ₁, hψ₁b⟩ := obliquePairL_snd hα hα1 hΩ hM d₁ u
  have hw2 : w.2 = Submodule.Quotient.mk ((1 - t) • ψ₀ + t • ψ₁) := by
    simp only [w, _root_.add_apply, _root_.smul_apply, Prod.snd_add,
      Prod.smul_snd, hψ₀, hψ₁, Submodule.Quotient.mk_add, Submodule.Quotient.mk_smul]
  have hw1 : ∀ x : Ω, w.1 x = nonDivergenceOp d.a d.b d.c u.toFun x := fun x ↦ by
    simp only [w, _root_.add_apply, _root_.smul_apply, Prod.fst_add,
      Prod.smul_fst, HolderSpace.add_apply, HolderSpace.smul_apply, obliquePairL_fst,
      smul_eq_mul, d]
    rw [nonDivergenceOp_lineMap]
  have hψ : ∀ z ∈ frontier Ω, ((1 - t) • ψ₀ + t • ψ₁).toFun z =
      d.γ z * u.toFun z + u.gradExt z (d.β z) := fun z hz ↦ by
    have hz' := frontier_subset_closure hz
    rw [C1AlphaSpace.toFun_add, C1AlphaSpace.toFun_smul, C1AlphaSpace.toFun_smul,
      Pi.add_apply, Pi.smul_apply, Pi.smul_apply, hψ₀b z hz', hψ₁b z hz']
    simp only [d, Coeffs.lineMap, map_add, map_smul, smul_eq_mul]
    ring
  have hell : ∀ x ∈ Ω, ∀ ξ : Eₙ, lam * ‖ξ‖ ^ 2 ≤ ∑ i, ∑ j, d.a x i j * ξ i * ξ j :=
    fun x hx ξ ↦ by
      have h0 := hell₀ x hx ξ
      have h1 := hell₁ x hx ξ
      have hsplit : ∑ i, ∑ j, d.a x i j * ξ i * ξ j = (1 - t) * ∑ i, ∑ j, d₀.a x i j * ξ i * ξ j
          + t * ∑ i, ∑ j, d₁.a x i j * ξ i * ξ j := by
        simp only [d, Coeffs.lineMap, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
          Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
      rw [hsplit]
      nlinarith [ht.1, ht.2]
  have hobl : ∀ z ∈ frontier Ω, κ ≤ |⟪d.β z, -inwardUnitNormal Ω z⟫_ℝ| := fun z hz ↦ by
    have h0 := hobl₀ z hz
    have h1 := hobl₁ z hz
    have heq : ⟪d.β z, -inwardUnitNormal Ω z⟫_ℝ = (1 - t) * ⟪d₀.β z, -inwardUnitNormal Ω z⟫_ℝ
        + t * ⟪d₁.β z, -inwardUnitNormal Ω z⟫_ℝ := by
      simp only [d, Coeffs.lineMap, inner_add_left, real_inner_smul_left]
    rw [heq]
    refine le_trans ?_ (le_abs_self _)
    nlinarith [ht.1, ht.2]
  have h := hest u w.1 ((1 - t) • ψ₀ + t • ψ₁) hell d.ha d.hb d.hc d.hβc d.hβ d.hγc d.hγ hobl
    hw1 hψ (fun F Φ hF hΦ hg hb ↦ hsup t ht u F Φ hF hΦ
      (fun x hx ↦ by rw [← hw1 ⟨x, hx⟩]; exact hg ⟨x, hx⟩)
      (fun z hz ↦ by rw [← hψ z hz]; exact hb z hz))
  rw [← hw2] at h
  calc ‖u‖ ≤ C * (‖w.1‖ + ‖w.2‖) := h
    _ ≤ C * (2 * ‖w‖) := by
        gcongr
        rw [Prod.norm_def]
        linarith [le_max_left ‖w.1‖ ‖w.2‖, le_max_right ‖w.1‖ ‖w.2‖]
    _ = 2 * C * ‖w‖ := by ring

end ReactionDiffusionLib.ObliqueProblem.Thm631
