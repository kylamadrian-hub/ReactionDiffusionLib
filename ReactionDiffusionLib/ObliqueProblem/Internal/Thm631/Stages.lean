/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.ObliqueProblem.Internal.Thm631.Continuity
import ReactionDiffusionLib.ObliqueProblem.Internal.LargeShift.SupBound
import ReactionDiffusionLib.ObliqueProblem.Internal.MaximumPrinciple.GTForm
import ReactionDiffusionLib.ObliqueProblem.Internal.BoundaryNormal.SignExtension

/-!
# The two continuity paths in the proof of Theorem 6.31

GT's single path (6.79) from `(Δ, ∂_ν + 1)` to `(L, N)` is replaced by two segments, since the
base problem available here is `Δu - μu = f`, `β₀ · Du = φ` (hypothesis `BaseProblem`, with
`γ = 0`), for which GT's barrier (which needs `γ > 0`) does not give a uniform `sup |u|` bound.

1. From `(Δ - μ, β₀ · D)` to `(L - μ, N)`: the `sup |u|` bound for a large shift
   (`ReactionDiffusionLib.ObliqueProblem.LargeShift.exists_abs_le_of_abs_inner`) holds along the
   segment once `μ ≥ μ₀`, with no sign condition on `γ`.
2. From `(L - μ, N)` to `(L, N)`: GT's bound (p. 129,
   `ReactionDiffusionLib.ObliqueProblem.exists_abs_le_of_gamma_pos_of_isC2AlphaDomain`) holds
   along the segment since `c - (1 - t) μ ≤ 0` and `γ ≥ γ₀ > 0`, `β · ν > 0`.

Each step is `ReactionDiffusionLib.ObliqueProblem.Thm631.surjective_of_segment`.

## Main statements

* `ReactionDiffusionLib.ObliqueProblem.Thm631.exists_surjective_shift`.
* `ReactionDiffusionLib.ObliqueProblem.Thm631.surjective_unshift`.
-/

public section

noncomputable section

namespace ReactionDiffusionLib.ObliqueProblem.Thm631

open Set Filter Topology Metric TauCeti TauCeti.PDE
open scoped NNReal InnerProductSpace

variable {n : ℕ} {hn : 0 < n} {α : ℝ≥0} {Ω : Set (EuclideanSpace ℝ (Fin n))}

local notation "Eₙ" => EuclideanSpace ℝ (Fin n)

/-- `nonDivergenceOp` at `x` depends only on the germ of `u` at `x`. -/
theorem nonDivergenceOp_congr {a : Eₙ → Matrix (Fin n) (Fin n) ℝ} {b : Eₙ → Eₙ} {c : Eₙ → ℝ}
    {u v : Eₙ → ℝ} {x : Eₙ} (h : u =ᶠ[𝓝 x] v) :
    nonDivergenceOp a b c u x = nonDivergenceOp a b c v x := by
  rw [nonDivergenceOp_apply, nonDivergenceOp_apply, h.fderiv_eq, h.eq_of_nhds,
    h.fderiv.fderiv_eq]

theorem holderOnWith_const {X Y : Type*} [PseudoEMetricSpace X] [PseudoEMetricSpace Y]
    {K r : ℝ≥0} {s : Set X} (y : Y) : HolderOnWith K r (fun _ ↦ y) s :=
  fun _ _ _ _ ↦ by simp

private lemma sum_one_mul (ξ : Eₙ) :
    ∑ i, ∑ j, (1 : Matrix (Fin n) (Fin n) ℝ) i j * ξ i * ξ j = ‖ξ‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_eq_single i (fun j _ hji ↦ by simp [hji.symm])
    (by simp), Real.norm_eq_abs, sq_abs]
  simp [sq]

private lemma sum_lineMap {M : ℝ} (hΩ : IsOpen Ω) (d₀ d₁ : Coeffs Ω α M) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) (x ξ : Eₙ) :
    ∑ i, ∑ j, (d₀.lineMap hΩ d₁ ht).a x i j * ξ i * ξ j =
      (1 - t) * ∑ i, ∑ j, d₀.a x i j * ξ i * ξ j + t * ∑ i, ∑ j, d₁.a x i j * ξ i * ξ j := by
  simp only [Coeffs.lineMap, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
    Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

private lemma inner_lineMap {M : ℝ} (hΩ : IsOpen Ω) (d₀ d₁ : Coeffs Ω α M) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) (z w : Eₙ) :
    ⟪(d₀.lineMap hΩ d₁ ht).β z, w⟫_ℝ = (1 - t) * ⟪d₀.β z, w⟫_ℝ + t * ⟪d₁.β z, w⟫_ℝ := by
  simp only [Coeffs.lineMap, inner_add_left, real_inner_smul_left]

/-- **Step 1: from the base problem to `(L - μ, N)`.** Under `BaseProblem`, given bounds `K`,
`λ`, `κ`, there are `μ₀` and `M₀` such that for `μ ≥ μ₀` and `M ≥ M₀ + μ`, every coefficient
set `d` with bounds `M`, ellipticity `λ`, `β · ν ≥ κ` on `∂Ω` and `|aⁱʲ|, ‖b‖, c + μ, |γ| ≤ K`
gives an onto map `𝔏 = (L_d, N_d)`. -/
theorem exists_surjective_shift (h630 : Statement630) (hbase : BaseProblem) (hα : 0 < α)
    (hα1 : α < 1) (hΩ : IsC2AlphaDomain hn Ω α) {K lam κ : ℝ} (hK : 0 ≤ K) (hlam : 0 < lam)
    (hκ : 0 < κ) :
    ∃ μ₀ M₀ : ℝ, 0 ≤ μ₀ ∧ ∀ μ : ℝ, μ₀ ≤ μ → ∀ {M : ℝ} (hM : 0 ≤ M) (d : Coeffs Ω α M),
      M₀ + μ ≤ M →
      (∀ x ∈ Ω, ∀ ξ : Eₙ, lam * ‖ξ‖ ^ 2 ≤ ∑ i, ∑ j, d.a x i j * ξ i * ξ j) →
      (∀ x ∈ Ω, ∀ i j, |d.a x i j| ≤ K) → (∀ x ∈ Ω, ‖d.b x‖ ≤ K) →
      (∀ x ∈ Ω, d.c x + μ ≤ K) → (∀ z ∈ frontier Ω, |d.γ z| ≤ K) →
      (∀ z ∈ frontier Ω, κ ≤ ⟪d.β z, -inwardUnitNormal Ω z⟫_ℝ) →
      Function.Surjective (obliquePairL hα hα1 hΩ hM d) := by
  obtain ⟨β₀, hβ₀c, hβ₀1, ⟨K₀, hK₀b, hK₀h⟩, hβ₀ν, μB, hsolve⟩ := hbase hn hα hα1 hΩ
  have hβ₀f : ContinuousOn β₀ (frontier Ω) := hβ₀c.mono frontier_subset_closure
  obtain ⟨κ₀, hκ₀, hκ₀le⟩ := exists_pos_le_abs_inner_inwardUnitNormal hΩ hβ₀f
    fun z hz ↦ (hβ₀ν z hz).ne'
  set κ' := min κ κ₀
  have hκ' : 0 < κ' := lt_min hκ hκ₀
  set MS := max 1 K
  obtain ⟨μS, CS, hCS, hsupS⟩ := LargeShift.exists_abs_le_of_abs_inner hΩ
    (zero_le_one.trans (le_max_left 1 K) : 0 ≤ MS) hκ'
  refine ⟨max (max μS μB) 0, 1 + K₀, le_max_right _ _, fun μ hμ M hM d hMμ hell ha hb hc hγ
    hobl ↦ ?_⟩
  have hμ0 : 0 ≤ μ := (le_max_right _ _).trans hμ
  have hμS : μS ≤ μ := ((le_max_left _ _).trans (le_max_left _ _)).trans hμ
  have hμB : μB ≤ μ := ((le_max_right _ _).trans (le_max_left _ _)).trans hμ
  have hK₀ : (0 : ℝ) ≤ K₀ := K₀.2
  -- the base coefficients `(Δ - μ, β₀ · D)`
  let dB : Coeffs Ω α M :=
    { a := fun _ ↦ 1, b := fun _ ↦ 0, c := fun _ ↦ -μ, β := β₀, γ := fun _ ↦ 0
      ha := fun i j ↦ ⟨fun x _ ↦ by
          by_cases hij : i = j <;> simp [Matrix.one_apply, hij] <;> linarith,
        holderOnWith_const _⟩
      hb := ⟨fun x _ ↦ by simpa using hM, holderOnWith_const _⟩
      hc := ⟨fun x _ ↦ by rw [abs_neg, abs_of_nonneg hμ0]; linarith, holderOnWith_const _⟩
      hβc := hβ₀c
      hβ := ⟨hβ₀1, fun x hx ↦ (hK₀b x hx).1.trans (by linarith),
        fun x hx ↦ (hK₀b x hx).2.trans (by linarith),
        hK₀h.mono_const (by rw [← Real.toNNReal_coe (r := K₀)]; exact
          Real.toNNReal_le_toNNReal (by linarith))⟩
      hγc := continuousOn_const
      hγ := ⟨contDiffOn_const, fun x _ ↦ by simpa using hM, fun x _ ↦ by simpa using hM,
        fun x _ y _ ↦ by simp⟩ }
  -- the base map is onto
  have hsurjB : Function.Surjective (obliquePairL hα hα1 hΩ hM dB) := by
    rintro ⟨g, q⟩
    obtain ⟨ψ, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    have hgΩ : ∀ x (hx : x ∈ Ω), extendZero Ω g x = g ⟨x, hx⟩ := fun x hx ↦
      extendZero_of_mem _ hx
    obtain ⟨u, Du, hu, hu2, hDu, hDuEq, ⟨Mu, hMu⟩, ⟨Ku, hKu⟩, hLu, hNu⟩ :=
      hsolve μ hμB (f := extendZero Ω g) (φ := ψ.toFun)
        ⟨‖g‖₊, fun x hx ↦ by rw [hgΩ x hx, ← Real.norm_eq_abs]; exact g.norm_apply_le _,
          fun x hx y hy ↦ by rw [hgΩ x hx, hgΩ y hy]; exact g.holderWith_nnnorm ⟨x, hx⟩ ⟨y, hy⟩⟩
        ⟨ψ.toFun, ‖ψ‖₊, fun _ _ ↦ rfl, ψ.continuousOn_toFun, ψ.contDiffOn_one hΩ.isOpen,
          fun x hx ↦ ⟨ψ.abs_le_norm (subset_closure hx), ψ.norm_fderiv_le_norm hx⟩,
          ψ.holderOnWith_fderiv⟩
    have hb0 : ∀ x ∈ closure Ω, |u x| ≤ Mu := fun x hx ↦ by
      simpa [Real.norm_eq_abs] using
        norm_le_on_closure hu (fun y hy ↦ by rw [Real.norm_eq_abs]; exact (hMu y hy).1) x hx
    have hb1 : ∀ x ∈ closure Ω, ‖Du x‖ ≤ Mu :=
      norm_le_on_closure hDu fun y hy ↦ by rw [hDuEq hy]; exact (hMu y hy).2.1
    let uX : B1 hΩ.isOpen α := ObliqueC2AlphaSpace.mk' hα hu hu2 hDu hDuEq hb0 hb1
      (fun x hx ↦ (hMu x hx).2.2) hKu (fun z _ ↦ by simp)
    have huX : ∀ x ∈ closure Ω, uX.toFun x = u x := fun x hx ↦
      ObliqueC2AlphaSpace.mk'_toFun _ _ _ _ _ _ _ _ _ _ hx
    refine ⟨uX, Prod.ext (HolderSpace.ext fun x ↦ ?_) ?_⟩
    · rw [obliquePairL_fst]
      have hev : uX.toFun =ᶠ[𝓝 x.1] u := Filter.eventually_of_mem
        (hΩ.isOpen.mem_nhds x.2) fun y hy ↦ huX y (subset_closure hy)
      rw [nonDivergenceOp_congr hev]
      exact (hLu x.1 x.2).trans (hgΩ x.1 x.2)
    · obtain ⟨ψB, hψB, hψBb⟩ := obliquePairL_snd hα hα1 hΩ hM dB uX
      rw [hψB, mk_eq_mk_iff]
      intro z hz
      have hz' := frontier_subset_closure hz
      rw [hψBb z hz', ObliqueC2AlphaSpace.mk'_gradExt _ _ _ _ _ _ _ _ _ _ hz', ← hNu z hz]
      simp [dB]
  -- the segment from the base to `d`
  refine surjective_of_segment h630 hα hα1 hΩ hM (lt_min hlam one_pos) hκ' hCS.le dB d
    (fun x _ ξ ↦ by
      rw [sum_one_mul]; nlinarith [min_le_right lam 1, sq_nonneg ‖ξ‖])
    (fun x hx ξ ↦ (mul_le_mul_of_nonneg_right (min_le_left lam 1) (sq_nonneg _)).trans
      (hell x hx ξ))
    (fun z hz ↦ (min_le_right _ _).trans ((hκ₀le z hz).trans (abs_of_pos (hβ₀ν z hz)).le))
    (fun z hz ↦ (min_le_left _ _).trans (hobl z hz)) ?_ hsurjB
  intro t ht u F Φ hF hΦ hLu hNu
  set e := dB.lineMap hΩ.isOpen d ht
  have hMS0 : (0 : ℝ) ≤ MS := zero_le_one.trans (le_max_left 1 K)
  refine hsupS (a := e.a) (b := e.b) (c := fun y ↦ e.c y + μ) (β := e.β) (γ := e.γ) hμS
    (fun x hx ξ ↦ ?_) (fun x hx i j ↦ ?_) (fun x hx ↦ ?_) (fun x hx ↦ ?_) (fun z hz ↦ ?_)
    (fun z hz ↦ ?_) u.continuousOn_toFun u.contDiffOn_two u.continuousOn_gradExt
    u.eqOn_gradExt_fderiv hF hΦ (fun x hx ↦ by simpa using hLu x hx) hNu
  · rw [sum_lineMap, sum_one_mul]
    have h1 := hell x hx ξ
    have h2 : 0 ≤ lam * ‖ξ‖ ^ 2 := by positivity
    have h3 : 0 ≤ (1 - t) * ‖ξ‖ ^ 2 := mul_nonneg (by linarith [ht.2]) (sq_nonneg _)
    have h4 : 0 ≤ t * ∑ i, ∑ j, d.a x i j * ξ i * ξ j := mul_nonneg ht.1 (h2.trans h1)
    linarith
  · simp only [e, Coeffs.lineMap, Matrix.add_apply, Matrix.smul_apply]
    refine abs_lineMap_le ht ?_ ((ha x hx i j).trans (le_max_right _ _))
    have hMS1 : (1 : ℝ) ≤ MS := le_max_left _ _
    by_cases hij : i = j <;> simp [dB, Matrix.one_apply, hij] <;> linarith
  · exact norm_lineMap_le ht (by simp [dB, hMS0]) ((hb x hx).trans (le_max_right _ _))
  · simp only [e, Coeffs.lineMap, smul_eq_mul, dB]
    have := hc x hx
    nlinarith [ht.1, ht.2, le_max_right 1 K]
  · exact abs_lineMap_le ht (by simp [dB, hMS0]) ((hγ z hz).trans (le_max_right _ _))
  · rw [inner_lineMap]
    have h0 : κ' ≤ ⟪dB.β z, -inwardUnitNormal Ω z⟫_ℝ :=
      (min_le_right _ _).trans ((hκ₀le z hz).trans (abs_of_pos (hβ₀ν z hz)).le)
    have h1 : κ' ≤ ⟪d.β z, -inwardUnitNormal Ω z⟫_ℝ := (min_le_left _ _).trans (hobl z hz)
    refine le_trans ?_ (le_abs_self _)
    nlinarith [ht.1, ht.2]

/-- **Step 2: from `(L - μ, N)` to `(L, N)`.** Let `d₀, d₁` have the same `a, β, γ` and
`c₀ = c₁ - μ` with `μ ≥ 0`, `c₁ ≤ 0`; let `L` be strictly elliptic with `λ`, `β · ν ≥ κ > 0` and
`γ ≥ γ₀ > 0` on `∂Ω`. If `𝔏₀` is onto, then `𝔏₁` is onto. -/
theorem surjective_unshift (h630 : Statement630) (hα : 0 < α) (hα1 : α < 1)
    (hΩ : IsC2AlphaDomain hn Ω α) {M lam κ γ₀ μ : ℝ} (hM : 0 ≤ M) (hlam : 0 < lam)
    (hκ : 0 < κ) (hγ₀ : 0 < γ₀) (hμ : 0 ≤ μ) (d₀ d₁ : Coeffs Ω α M) (ha : d₀.a = d₁.a)
    (hβ : d₀.β = d₁.β) (hγ : d₀.γ = d₁.γ) (hc : ∀ x, d₀.c x = d₁.c x - μ)
    (hc0 : ∀ x ∈ Ω, d₁.c x ≤ 0)
    (hell : ∀ x ∈ Ω, ∀ ξ : Eₙ, lam * ‖ξ‖ ^ 2 ≤ ∑ i, ∑ j, d₁.a x i j * ξ i * ξ j)
    (hobl : ∀ z ∈ frontier Ω, κ ≤ ⟪d₁.β z, -inwardUnitNormal Ω z⟫_ℝ)
    (hγpos : ∀ z ∈ frontier Ω, γ₀ ≤ d₁.γ z)
    (hsurj : Function.Surjective (obliquePairL hα hα1 hΩ hM d₀)) :
    Function.Surjective (obliquePairL hα hα1 hΩ hM d₁) := by
  obtain ⟨R, hR⟩ := hΩ.isBounded.subset_closedBall 0
  obtain ⟨C, hC, hmp⟩ := exists_abs_le_of_gamma_pos_of_isC2AlphaDomain hn (α := α) hlam hM hM
    hγ₀ (R := R)
  refine surjective_of_segment h630 hα hα1 hΩ hM hlam hκ hC.le d₀ d₁ (ha ▸ hell) hell
    (hβ ▸ hobl) hobl ?_ hsurj
  intro t ht u F Φ hF hΦ hLu hNu
  set e := d₀.lineMap hΩ.isOpen d₁ ht
  have heβ : ∀ z, e.β z = d₁.β z := fun z ↦ by
    simp only [e, Coeffs.lineMap, hβ]; module
  have heγ : ∀ z, e.γ z = d₁.γ z := fun z ↦ by
    simp only [e, Coeffs.lineMap, hγ, smul_eq_mul]; ring
  refine hmp hΩ (fun x hx ↦ by simpa using hR hx) (fun x hx ξ ↦ ?_) e.hb.1 (fun x hx ↦ ?_)
    (fun z hz ↦ ?_) (fun z hz ↦ by rw [heγ]; exact hγpos z hz)
    (fun z hz ↦ by rw [heβ]; exact hκ.trans_le (hobl z hz)) u.continuousOn_toFun
    u.contDiffOn_two u.continuousOn_gradExt u.eqOn_gradExt_fderiv hF hΦ hLu hNu
  · rw [sum_lineMap, ha]
    have := hell x hx ξ
    nlinarith [ht.1, ht.2]
  · simp only [e, Coeffs.lineMap, hc, smul_eq_mul]
    have := hc0 x hx
    nlinarith [ht.1, ht.2]
  · exact norm_le_on_closure e.hβc e.hβ.2.1 z (frontier_subset_closure hz)

end ReactionDiffusionLib.ObliqueProblem.Thm631
