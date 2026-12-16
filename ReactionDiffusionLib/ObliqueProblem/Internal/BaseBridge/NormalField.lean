/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import PaperLib.Analysis.EllipticPDE.RegularDomains
public import PaperLib.Analysis.ParabolicEllipticSchauder.DefiningBoundary
import ReactionDiffusionLib.ObliqueProblem.Internal.DomainBridge.DefiningFunction
import ReactionDiffusionLib.ObliqueProblem.Internal.MaximumPrinciple.InteriorBall
import TauCeti.Analysis.Holder.Localization
import TauCeti.Analysis.Holder.Product
import TauCeti.Analysis.Holder.JetBounds
import TauCeti.Topology.MetricSpace.Holder
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# A `C^{1,α}` extension of the outward unit normal

Let `Ω ⊆ ℝⁿ` be a `C^{2,α}` domain (`TauCeti.PDE.IsC2AlphaDomain`, `0 < α ≤ 1`). There is a
`C¹` vector field `β₀ : ℝⁿ → ℝⁿ`, bounded with bounded and globally `α`-Hölder derivative, with
`β₀ = -inwardUnitNormal Ω` on `∂Ω`.

Construction. Take uniform `C^{2,α}` defining functions `ρ_z` on balls `B(z, r₀)`, `z ∈ ∂Ω`
(`exists_hasCkHolderDefiningBoundary_of_isC2AlphaDomain`), and finitely many points `z` with
`∂Ω ⊆ ⋃ B(z, r₁/2)`, where `r₁ ≤ r₀/2` is so small that `‖∇ρ_z‖ ≥ 1/2` on `B(z, r₁)`. With bump
functions `ψ_z` (`= 1` on `B(z, r₁/2)`, supported in `B(z, r₁)`), `P = ∑ ψ_z ∇ρ_z` is a global
`C^{1,α}` field (TauCeti's `CkHolderSpace.cutoff`), and on `∂Ω`, `P = G ν` with
`G = ∑ ψ_z ‖∇ρ_z‖ ≥ 1/2`, `ν` the inward unit normal. Then `β₀ = -θ(|P|²) P`, with `θ` smooth,
compactly supported and `θ(t) = t^{-1/2}` on `[1/4, sup |P|²]`.

## Main statements

* `ReactionDiffusionLib.ObliqueProblem.BaseBridge.holderWith_smul_of_lipschitzWith`.
* `ReactionDiffusionLib.ObliqueProblem.BaseBridge.exists_ckHolder_comp`.
* `ReactionDiffusionLib.ObliqueProblem.BaseBridge.exists_ckHolder_eq_neg_inwardUnitNormal`.
* `ReactionDiffusionLib.ObliqueProblem.BaseBridge.exists_c1Alpha_eq_neg_inwardUnitNormal`.
-/

public section

noncomputable section

namespace ReactionDiffusionLib.ObliqueProblem.BaseBridge

open Set Filter Topology Metric TauCeti TauCeti.PDE
open scoped NNReal ContDiff InnerProductSpace

section General

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F]

omit [NormedSpace ℝ E] in
/-- **Hölder product.** A bounded Lipschitz scalar times a bounded `α`-Hölder field is
`α`-Hölder. -/
theorem holderWith_smul_of_lipschitzWith {a : E → ℝ} {A : E → F} {N L B H α : ℝ≥0}
    (hα : α ≤ 1) (ha : ∀ x, |a x| ≤ N) (haL : LipschitzWith L a) (hA : ∀ x, ‖A x‖ ≤ B)
    (hAH : HolderWith H α A) :
    HolderWith (N * H + L * B + 2 * N * B) α (fun x ↦ a x • A x) := by
  refine holderOnWith_univ.1 (HolderOnWith.of_dist_le fun x _ y _ ↦ ?_)
  have hd : 0 ≤ dist x y := dist_nonneg
  have hda : 0 ≤ dist x y ^ (α : ℝ) := Real.rpow_nonneg hd _
  have hN : (0 : ℝ) ≤ N := N.2
  have hL : (0 : ℝ) ≤ L := L.2
  have hB : (0 : ℝ) ≤ B := B.2
  have hH : (0 : ℝ) ≤ H := H.2
  have hsplit : a x • A x - a y • A y = a x • (A x - A y) + (a x - a y) • A y := by
    rw [smul_sub, sub_smul]; abel
  rw [dist_eq_norm]
  push_cast
  rcases le_total (dist x y) 1 with h1 | h1
  · have hdd := Real.self_le_rpow_of_le_one hd h1 (by exact_mod_cast hα)
    have h2 : ‖A x - A y‖ ≤ H * dist x y ^ (α : ℝ) := by
      rw [← dist_eq_norm]; exact hAH.dist_le x y
    have h3 : |a x - a y| ≤ L * dist x y := by
      rw [← Real.dist_eq]; exact haL.dist_le_mul x y
    rw [hsplit]
    calc ‖a x • (A x - A y) + (a x - a y) • A y‖
        ≤ |a x| * ‖A x - A y‖ + |a x - a y| * ‖A y‖ := by
          refine (norm_add_le _ _).trans ?_
          rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
      _ ≤ N * (H * dist x y ^ (α : ℝ)) + L * dist x y * B := by
          gcongr
          · exact ha x
          · exact hA y
      _ ≤ (N * H + L * B + 2 * N * B) * dist x y ^ (α : ℝ) := by
          have : L * dist x y * B ≤ L * B * dist x y ^ (α : ℝ) := by
            rw [mul_right_comm]; exact mul_le_mul_of_nonneg_left hdd (by positivity)
          nlinarith [mul_nonneg (mul_nonneg hN hB) hda]
  · have h1' : 1 ≤ dist x y ^ (α : ℝ) := Real.one_le_rpow h1 α.2
    calc ‖a x • A x - a y • A y‖ ≤ |a x| * ‖A x‖ + |a y| * ‖A y‖ := by
          refine (norm_sub_le _ _).trans ?_
          rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
      _ ≤ N * B + N * B := by
          gcongr
          · exact ha x
          · exact hA x
          · exact ha y
          · exact hA y
      _ ≤ (N * H + L * B + 2 * N * B) * dist x y ^ (α : ℝ) := by
          nlinarith [mul_nonneg hN hH, mul_nonneg hL hB, mul_nonneg hN hB]

/-- The first derivative field `iteratedFDeriv ℝ 1 f` and `fderiv ℝ f` have the same Hölder
constants. -/
theorem holderWith_iteratedFDeriv_one_iff {f : E → F} {H α : ℝ≥0} :
    HolderWith H α (iteratedFDeriv ℝ 1 f) ↔ HolderWith H α (fderiv ℝ f) := by
  rw [← holderOnWith_univ, ← holderOnWith_univ,
    ← holderOnWith_iteratedFDeriv_zero_iff (f := fderiv ℝ f)]
  exact holderOnWith_iteratedFDeriv_succ_iff (j := 0)

/-- The facts used from an element of `CkHolderSpace 1 α E F`: it is `C¹`, bounded with bounded
and `α`-Hölder derivative. -/
theorem CkHolderSpace.c1Alpha_bounds {α : ℝ≥0} (hα : α ≤ 1) (b : CkHolderSpace 1 α E F) :
    ContDiff ℝ 1 b ∧ (∀ x, ‖b x‖ ≤ ((3 * ‖b‖₊ : ℝ≥0) : ℝ) ∧
      ‖fderiv ℝ b x‖ ≤ ((3 * ‖b‖₊ : ℝ≥0) : ℝ)) ∧
      HolderWith (3 * ‖b‖₊) α (fderiv ℝ b) := by
  refine ⟨b.contDiff, fun x ↦ ⟨?_, ?_⟩,
    holderWith_iteratedFDeriv_one_iff.1 (b.holderWith_iteratedFDeriv_of_le hα le_rfl)⟩
  · push_cast
    linarith [b.norm_apply_le x, norm_nonneg b]
  · push_cast
    rw [← norm_iteratedFDeriv_one]
    linarith [b.norm_iteratedFDeriv_apply_le (i := 1) le_rfl x, norm_nonneg b]

/-- A smooth compactly supported map has uniformly bounded derivatives up to any order. -/
theorem exists_bound_iteratedFDeriv {χ : E → F} (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ)
    (k : ℕ) : ∃ N : ℝ≥0, ∀ i ≤ k, ∀ x, ‖iteratedFDeriv ℝ i χ x‖ ≤ N := by
  induction k with
  | zero =>
    obtain ⟨C, hC⟩ :=
      (hχ.continuous_iteratedFDeriv (m := 0) (by simp)).bounded_above_of_compact_support
        (hc.iteratedFDeriv 0)
    refine ⟨C.toNNReal, fun i hi x ↦ ?_⟩
    obtain rfl : i = 0 := by omega
    exact (hC x).trans (Real.le_coe_toNNReal C)
  | succ k ih =>
    obtain ⟨N, hN⟩ := ih
    obtain ⟨C, hC⟩ :=
      (hχ.continuous_iteratedFDeriv (m := k + 1) (by simp)).bounded_above_of_compact_support
        (hc.iteratedFDeriv (k + 1))
    refine ⟨max N C.toNNReal, fun i hi x ↦ ?_⟩
    rcases Nat.lt_or_ge i (k + 1) with h | h
    · exact (hN i (by omega) x).trans (by exact_mod_cast le_max_left _ _)
    · obtain rfl : i = k + 1 := by omega
      exact (hC x).trans ((Real.le_coe_toNNReal C).trans (by exact_mod_cast le_max_right _ _))

/-- **Composition.** For `q ∈ C^{1,α}` and `θ ∈ C²` with compact support, `θ ∘ q ∈ C^{1,α}`. -/
theorem exists_ckHolder_comp {α : ℝ≥0} (hα : α ≤ 1) (q : CkHolderSpace 1 α E ℝ) {θ : ℝ → ℝ}
    (hθ : ContDiff ℝ 2 θ) (hθc : HasCompactSupport θ) :
    ∃ h : CkHolderSpace 1 α E ℝ, ⇑h = θ ∘ q := by
  have hθ' : ContDiff ℝ (1 + 1) θ := hθ
  obtain ⟨hθd, -, hθ1⟩ := contDiff_succ_iff_deriv.1 hθ'
  obtain ⟨C0, hC0⟩ := hθ.continuous.bounded_above_of_compact_support hθc
  obtain ⟨C1, hC1⟩ := hθ1.continuous.bounded_above_of_compact_support hθc.deriv
  obtain ⟨C2, hC2⟩ := (hθ1.continuous_deriv le_rfl).bounded_above_of_compact_support
    hθc.deriv.deriv
  have hLip : LipschitzWith C2.toNNReal (deriv θ) :=
    lipschitzWith_of_nnNorm_deriv_le (hθ1.differentiable one_ne_zero) fun t ↦ by
      rw [← NNReal.coe_le_coe, coe_nnNorm]
      exact (hC2 t).trans (Real.le_coe_toNNReal C2)
  have hq1 : ContDiff ℝ 1 q := q.contDiff
  have hfd : ∀ x, fderiv ℝ (θ ∘ q) x = deriv θ (q x) • fderiv ℝ q x := fun x ↦
    ((hθd (q x)).hasDerivAt.comp_hasFDerivAt x
      ((hq1.differentiable one_ne_zero x).hasFDerivAt)).fderiv
  have hqd : ∀ x, ‖fderiv ℝ q x‖ ≤ ‖q‖ := fun x ↦ by
    rw [← norm_iteratedFDeriv_one]
    exact q.norm_iteratedFDeriv_apply_le le_rfl x
  have hqH : HolderWith (3 * ‖q‖₊) α (fderiv ℝ q) :=
    holderWith_iteratedFDeriv_one_iff.1 (q.holderWith_iteratedFDeriv_of_le hα le_rfl)
  have hprod := holderWith_smul_of_lipschitzWith (N := C1.toNNReal) (B := ‖q‖₊) hα
    (fun x ↦ (Real.norm_eq_abs _ ▸ hC1 (q x)).trans (Real.le_coe_toNNReal C1))
    (hLip.comp q.lipschitzWith) (fun x ↦ hqd x) hqH
  have heq : (fun x ↦ (deriv θ ∘ ⇑q) x • fderiv ℝ q x) = fderiv ℝ (θ ∘ q) :=
    funext fun x ↦ (hfd x).symm
  rw [heq] at hprod
  refine ⟨CkHolderSpace.ofContDiff (θ ∘ q) ((hθ.of_le (by norm_num)).comp hq1)
    (fun i hi ↦ ?_) ⟨_, holderWith_iteratedFDeriv_one_iff.2 hprod⟩, ?_⟩
  · interval_cases i
    · exact ⟨C0, fun x ↦ by rw [norm_iteratedFDeriv_zero]; exact hC0 (q x)⟩
    · refine ⟨C1 * ‖q‖, fun x ↦ ?_⟩
      rw [norm_iteratedFDeriv_one, hfd, norm_smul]
      exact mul_le_mul (hC1 (q x)) (hqd x) (norm_nonneg _) ((norm_nonneg _).trans (hC1 (q x)))
  · exact CkHolderSpace.coe_ofContDiff _ _ _ _

/-- The coercion of a finite sum in `CkHolderSpace`. -/
theorem CkHolderSpace.coe_finset_sum {k : ℕ} {α : ℝ≥0} {ι : Type*} (s : Finset ι)
    (g : ι → CkHolderSpace k α E F) : ⇑(∑ i ∈ s, g i) = ∑ i ∈ s, ⇑(g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [CkHolderSpace.coe_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, CkHolderSpace.coe_add, ih]

end General

variable {n : ℕ}

local notation "Eₙ" => EuclideanSpace ℝ (Fin n)

/-- **Local `C^{1,α}` piece.** A cut-off derivative `ψ Dρ` of a function `ρ ∈ C²(ℝⁿ)` with
`‖D^m ρ‖ ≤ M` (`m ≤ 2`) and `D²ρ` `(M, α)`-Hölder on `B(z, r₀)` is in `C^{1,α}(ℝⁿ)`, when `ψ` is
smooth with compact support in `B(z, r₀)`. -/
theorem exists_ckHolder_cutoff_fderiv {α : ℝ≥0} (hα : α ≤ 1) {ρ : Eₙ → ℝ} (hρ : ContDiff ℝ 2 ρ)
    {z : Eₙ} {r₀ M : ℝ}
    (hb : ∀ m : ℕ, m ≤ 2 → ∀ x ∈ ball z r₀, ‖iteratedFDeriv ℝ m ρ x‖ ≤ M)
    (hH : ∀ x ∈ ball z r₀, ∀ y ∈ ball z r₀,
      ‖iteratedFDeriv ℝ 2 ρ x - iteratedFDeriv ℝ 2 ρ y‖ ≤ M * ‖x - y‖ ^ (α : ℝ))
    {ψ : Eₙ → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hψc : HasCompactSupport ψ)
    (hψs : tsupport ψ ⊆ ball z r₀) :
    ∃ g : CkHolderSpace 1 α Eₙ (Eₙ →L[ℝ] ℝ), ⇑g = fun x ↦ ψ x • fderiv ℝ ρ x := by
  obtain ⟨N, hN⟩ := exists_bound_iteratedFDeriv hψ hψc 2
  have hf : ContDiffOn ℝ (1 : ℕ) (fderiv ℝ ρ) (ball z r₀) :=
    (hρ.fderiv_right (m := 1) (by norm_num)).contDiffOn
  have hfb : ∀ i ≤ 1, ∀ x ∈ ball z r₀, ‖iteratedFDeriv ℝ i (fderiv ℝ ρ) x‖ ≤ M.toNNReal :=
    fun i hi x hx ↦ by
      rw [norm_iteratedFDeriv_fderiv]
      exact (hb (i + 1) (by omega) x hx).trans (Real.le_coe_toNNReal M)
  have hfH : HolderOnWith M.toNNReal α (iteratedFDeriv ℝ 1 (fderiv ℝ ρ)) (ball z r₀) := by
    rw [← holderOnWith_iteratedFDeriv_succ_iff]
    refine HolderOnWith.of_dist_le fun x hx y hy ↦ ?_
    rw [dist_eq_norm, dist_eq_norm]
    refine (hH x hx y hy).trans ?_
    exact mul_le_mul_of_nonneg_right (Real.le_coe_toNNReal M) (Real.rpow_nonneg (norm_nonneg _) _)
  exact ⟨CkHolderSpace.cutoff (k := 1) hf (hψ.of_le (by simp)) isOpen_ball (convex_ball z r₀)
    hψs hα hfb (fun i hi x ↦ hN i (by omega) x) hfH, CkHolderSpace.coe_cutoff _ _ _ _ _ _ _ _ _⟩

/-- Lower bound for the gradient of a defining function near its centre. -/
theorem half_le_norm_fderiv {ρ : Eₙ → ℝ} (hρ : ContDiff ℝ 2 ρ) {z : Eₙ} {r₀ M : ℝ}
    (hb : ∀ m : ℕ, m ≤ 2 → ∀ x ∈ ball z r₀, ‖iteratedFDeriv ℝ m ρ x‖ ≤ M)
    (hg : 1 ≤ ‖gradient ρ z‖) {y : Eₙ} (hy : y ∈ ball z r₀) (hyM : M * dist y z ≤ 1 / 2) :
    1 / 2 ≤ ‖fderiv ℝ ρ y‖ := by
  have hgz : ‖gradient ρ z‖ = ‖fderiv ℝ ρ z‖ := LinearIsometryEquiv.norm_map _ _
  have hd : Differentiable ℝ (fderiv ℝ ρ) :=
    (hρ.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero
  have hmv : ‖fderiv ℝ ρ y - fderiv ℝ ρ z‖ ≤ M * ‖y - z‖ :=
    (convex_ball z r₀).norm_image_sub_le_of_norm_fderiv_le (fun x _ ↦ hd x)
      (fun x hx ↦ by
        rw [← norm_iteratedFDeriv_one, norm_iteratedFDeriv_fderiv]
        exact hb 2 le_rfl x hx) (mem_ball_self (pos_of_mem_ball hy)) hy
  rw [← dist_eq_norm y z] at hmv
  have := norm_sub_norm_le (fderiv ℝ ρ z) (fderiv ℝ ρ y)
  rw [norm_sub_rev] at this
  linarith

/-- **The normal field before normalisation.** On a `C^{2,α}` domain (`0 < α ≤ 1`) there are
`P ∈ C^{1,α}(ℝⁿ; (ℝⁿ)*)` and `G : ℝⁿ → ℝ` with `G ≥ 1/2` and `P(z) = G(z) ⟪ν(z), ·⟫` on `∂Ω`,
`ν = inwardUnitNormal Ω`. -/
theorem exists_ckHolder_eq_smul_inwardUnitNormal {hn : 0 < n} {Ω : Set Eₙ} {α : ℝ≥0}
    (hα0 : 0 < α) (hα1 : α ≤ 1) (hΩ : IsC2AlphaDomain hn Ω α) :
    ∃ (P : CkHolderSpace 1 α Eₙ (Eₙ →L[ℝ] ℝ)) (G : Eₙ → ℝ), ∀ z ∈ frontier Ω,
      1 / 2 ≤ G z ∧ (InnerProductSpace.toDual ℝ Eₙ).symm (P z) = G z • inwardUnitNormal Ω z := by
  obtain ⟨r₀, M, hdef⟩ := exists_hasCkHolderDefiningBoundary_of_isC2AlphaDomain hΩ hα1
  have hdef' := hdef
  obtain ⟨-, -, -, hr₀, hM, -, hloc⟩ := hasCkHolderDefiningBoundary_iff.1 hdef'
  choose! ρ hρ hρz hρg hρb hρH hρΩ hρfr using hloc
  set r₁ : ℝ := min (r₀ / 2) (1 / (2 * M)) with hr₁
  have hr₁0 : 0 < r₁ := lt_min (by linarith) (by positivity)
  have hr₁r₀ : r₁ < r₀ := (min_le_left _ _).trans_lt (by linarith)
  have hr₁M : M * r₁ ≤ 1 / 2 := by
    have h := min_le_right (r₀ / 2) (1 / (2 * M))
    calc M * r₁ ≤ M * (1 / (2 * M)) := mul_le_mul_of_nonneg_left h hM.le
      _ = 1 / 2 := by field_simp
  have hK : IsCompact (frontier Ω) :=
    hΩ.isCompact_closure.of_isClosed_subset isClosed_frontier frontier_subset_closure
  obtain ⟨t, ht, hcover⟩ := hK.elim_nhds_subcover (fun x ↦ ball x (r₁ / 2))
    fun x _ ↦ ball_mem_nhds x (by positivity)
  let ψ : ∀ z : Eₙ, ContDiffBump z := fun z ↦ ⟨r₁ / 2, r₁, by positivity, by linarith⟩
  have hψs : ∀ z, tsupport (ψ z) ⊆ ball z r₀ := fun z ↦ by
    rw [(ψ z).tsupport_eq]
    exact closedBall_subset_ball hr₁r₀
  have hpiece : ∀ z ∈ frontier Ω, ∃ g : CkHolderSpace 1 α Eₙ (Eₙ →L[ℝ] ℝ),
      ⇑g = fun x ↦ ψ z x • fderiv ℝ (ρ z) x := fun z hz ↦
    exists_ckHolder_cutoff_fderiv hα1 (hρ z hz) (hρb z hz)
      (fun x hx y hy ↦ hρH z hz (by exact_mod_cast hα0) x hx y hy) (ψ z).contDiff
      (ψ z).hasCompactSupport (hψs z)
  choose! g hg using hpiece
  set L := (InnerProductSpace.toDual ℝ Eₙ).symm
  refine ⟨∑ z ∈ t, g z, fun y ↦ ∑ z ∈ t, ψ z y * ‖gradient (ρ z) y‖, fun y hy ↦ ⟨?_, ?_⟩⟩
  · obtain ⟨z₀, hz₀t, hyz₀⟩ : ∃ z₀ ∈ t, y ∈ ball z₀ (r₁ / 2) := by
      simpa using hcover hy
    have hz₀ := ht z₀ hz₀t
    have h1 : ψ z₀ y = 1 := (ψ z₀).one_of_mem_closedBall (ball_subset_closedBall hyz₀)
    have h2 : 1 / 2 ≤ ‖gradient (ρ z₀) y‖ := by
      rw [show ‖gradient (ρ z₀) y‖ = ‖fderiv ℝ (ρ z₀) y‖ from LinearIsometryEquiv.norm_map _ _]
      refine half_le_norm_fderiv (hρ z₀ hz₀) (hρb z₀ hz₀) (hρg z₀ hz₀)
        (ball_subset_ball (by linarith) hyz₀) ?_
      have : dist y z₀ ≤ r₁ := by have := mem_ball.1 hyz₀; linarith
      nlinarith
    calc (1 : ℝ) / 2 ≤ ψ z₀ y * ‖gradient (ρ z₀) y‖ := by rw [h1, one_mul]; exact h2
      _ ≤ ∑ z ∈ t, ψ z y * ‖gradient (ρ z) y‖ :=
        Finset.single_le_sum (f := fun z ↦ ψ z y * ‖gradient (ρ z) y‖)
          (fun z _ ↦ mul_nonneg (ψ z).nonneg (norm_nonneg _)) hz₀t
  · rw [CkHolderSpace.coe_finset_sum, Finset.sum_apply, map_sum, Finset.sum_smul]
    refine Finset.sum_congr rfl fun z hzt ↦ ?_
    have hz := ht z hzt
    rw [hg z hz, map_smul, mul_smul]
    by_cases hψ0 : ψ z y = 0
    · simp [hψ0]
    have hyb : y ∈ ball z r₁ := by
      rw [← (ψ z).support_eq]; exact hψ0
    congr 1
    -- the gradient of `ρ z` at `y` is a positive multiple of the inward normal
    have hyr₀ : y ∈ ball z r₀ := ball_subset_ball hr₁r₀.le hyb
    have hgy : 1 / 2 ≤ ‖fderiv ℝ (ρ z) y‖ := by
      refine half_le_norm_fderiv (hρ z hz) (hρb z hz) (hρg z hz) hyr₀ ?_
      have : dist y z ≤ r₁ := (mem_ball.1 hyb).le
      nlinarith
    have hgy0 : gradient (ρ z) y ≠ 0 := by
      intro h0
      have : ‖gradient (ρ z) y‖ = ‖fderiv ℝ (ρ z) y‖ := LinearIsometryEquiv.norm_map _ _
      rw [h0, norm_zero] at this
      linarith
    have hyfr : y ∈ frontier Ω ∩ ball z r₀ := ⟨hy, hyr₀⟩
    rw [hρfr z hz] at hyfr
    have hrpos : 0 < r₀ - dist y z := sub_pos.2 (mem_ball.1 hyr₀)
    have hsub : ball y (r₀ - dist y z) ⊆ ball z r₀ := ball_subset_ball' (by linarith)
    have hsub' : ∀ {A : Set Eₙ} {p : Eₙ → Prop}, A ∩ ball z r₀ = {x ∈ ball z r₀ | p x} →
        A ∩ ball y (r₀ - dist y z) = {x ∈ ball y (r₀ - dist y z) | p x} := fun {A p} h ↦ by
      ext x
      constructor
      · rintro ⟨hxA, hxb⟩
        have hm : x ∈ A ∩ ball z r₀ := ⟨hxA, hsub hxb⟩
        rw [h] at hm
        exact ⟨hxb, hm.2⟩
      · rintro ⟨hxb, hpx⟩
        have hm : x ∈ {x ∈ ball z r₀ | p x} := ⟨hsub hxb, hpx⟩
        rw [← h] at hm
        exact ⟨hm.1, hxb⟩
    have hν := inwardUnitNormal_eq_of_localDefining hrpos
      ((hρ z hz).of_le (by norm_num)).contDiffOn hyfr.2 hgy0 (hsub' (hρΩ z hz))
      (hsub' (hρfr z hz))
    rw [hν, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.2 hgy0), one_smul]
    rfl

/-- A smooth compactly supported `θ : ℝ → ℝ` with `θ(t) = t^{-1/2}` on `[1/4, Q]`. -/
theorem exists_inv_sqrt_bump {Q : ℝ} (hQ : 1 / 4 < Q) :
    ∃ θ : ℝ → ℝ, ContDiff ℝ 2 θ ∧ HasCompactSupport θ ∧
      ∀ t, 1 / 4 ≤ t → t ≤ Q → θ t = (√t)⁻¹ := by
  let ψ : ContDiffBump ((Q + 1 / 4) / 2) := ⟨(Q - 1 / 4) / 2, (Q - 1 / 4) / 2 + 1 / 8,
    by linarith, by linarith⟩
  refine ⟨fun t ↦ ψ t * (√t)⁻¹, ?_, ψ.hasCompactSupport.mul_right, fun t h1 h2 ↦ ?_⟩
  · refine contDiff_iff_contDiffAt.2 fun t ↦ ?_
    rcases lt_or_ge 0 t with ht | ht
    · exact (ψ.contDiff.contDiffAt).mul
        ((Real.contDiffAt_sqrt ht.ne').inv (Real.sqrt_pos.2 ht).ne')
    · refine contDiffAt_const (c := (0 : ℝ)).congr_of_eventuallyEq ?_
      filter_upwards [Iio_mem_nhds (show t < 1 / 8 by linarith)] with s hs
      have : ψ s = 0 := by
        rw [← Function.notMem_support, ψ.support_eq, mem_ball, Real.dist_eq]
        simp only [mem_Iio] at hs
        rw [not_lt, abs_sub_comm, abs_of_pos (by linarith)]
        change (Q - 1 / 4) / 2 + 1 / 8 ≤ (Q + 1 / 4) / 2 - s
        linarith
      simp [this]
  · have : ψ t = 1 := by
      refine ψ.one_of_mem_closedBall ?_
      rw [mem_closedBall, Real.dist_eq, abs_le]
      change -((Q - 1 / 4) / 2) ≤ t - (Q + 1 / 4) / 2 ∧ t - (Q + 1 / 4) / 2 ≤ (Q - 1 / 4) / 2
      constructor <;> linarith
    simp [this]

/-- **`C^{1,α}` extension of the outward unit normal** (as an element of `CkHolderSpace`). -/
theorem exists_ckHolder_eq_neg_inwardUnitNormal {hn : 0 < n} {Ω : Set Eₙ} {α : ℝ≥0}
    (hα0 : 0 < α) (hα1 : α ≤ 1) (hΩ : IsC2AlphaDomain hn Ω α) :
    ∃ b : CkHolderSpace 1 α Eₙ Eₙ, ∀ z ∈ frontier Ω, b z = -inwardUnitNormal Ω z := by
  obtain ⟨P, G, hPG⟩ := exists_ckHolder_eq_smul_inwardUnitNormal hα0 hα1 hΩ
  set L : (Eₙ →L[ℝ] ℝ) →L[ℝ] Eₙ :=
    (InnerProductSpace.toDual ℝ Eₙ).symm.toLinearIsometry.toContinuousLinearMap with hL
  have hLapp : ∀ ℓ, L ℓ = (InnerProductSpace.toDual ℝ Eₙ).symm ℓ := fun _ ↦ rfl
  -- `q = |P|²`
  set Bq : (Eₙ →L[ℝ] ℝ) →L[ℝ] (Eₙ →L[ℝ] ℝ) →L[ℝ] ℝ :=
    (ContinuousLinearMap.compL ℝ (Eₙ →L[ℝ] ℝ) Eₙ ℝ).flip L with hBq
  have hBq : ∀ ℓ m, Bq ℓ m = ℓ (L m) := fun _ _ ↦ rfl
  set q := Bq.compCkHolder₂ hα1 P P
  have hq : ∀ x, q x = P x (L (P x)) := fun x ↦ by
    simp [q, ContinuousLinearMap.compCkHolder₂_apply, hBq]
  obtain ⟨θ, hθ, hθc, hθeq⟩ := exists_inv_sqrt_bump (Q := ‖q‖ + 1) (by linarith [norm_nonneg q])
  obtain ⟨h, hh⟩ := exists_ckHolder_comp hα1 q hθ hθc
  set Bb : ℝ →L[ℝ] (Eₙ →L[ℝ] ℝ) →L[ℝ] Eₙ :=
    -(((ContinuousLinearMap.compL ℝ (Eₙ →L[ℝ] ℝ) Eₙ Eₙ).flip L) ∘L
      ContinuousLinearMap.lsmul ℝ ℝ) with hBb
  have hBb : ∀ c ℓ, Bb c ℓ = -(c • L ℓ) := fun _ _ ↦ rfl
  refine ⟨Bb.compCkHolder₂ hα1 h P, fun z hz ↦ ?_⟩
  obtain ⟨hG, hPz⟩ := hPG z hz
  rw [← hLapp] at hPz
  have hν1 : ‖inwardUnitNormal Ω z‖ = 1 := (exists_ball_subset_of_isC2AlphaDomain hΩ hz).1
  have hqz : q z = G z ^ 2 := by
    rw [hq, ← InnerProductSpace.toDual_symm_apply, ← hLapp, hPz, real_inner_smul_left,
      real_inner_smul_right, real_inner_self_eq_norm_sq, hν1]
    ring
  have hG0 : 0 < G z := by linarith
  have hθz : h z = (G z)⁻¹ := by
    rw [hh, Function.comp_apply, hqz, hθeq _ (by nlinarith) (by
      rw [← hqz]; linarith [le_abs_self (q z), (Real.norm_eq_abs (q z)) ▸ q.norm_apply_le z]),
      Real.sqrt_sq hG0.le]
  rw [ContinuousLinearMap.compCkHolder₂_apply, hBb, hθz, hPz, smul_smul,
    inv_mul_cancel₀ hG0.ne', one_smul]

/-- **`C^{1,α}` extension of the outward unit normal.** On a `C^{2,α}` domain (`0 < α ≤ 1`)
there is a `C¹` field `β₀ : ℝⁿ → ℝⁿ` with `‖β₀‖, ‖Dβ₀‖ ≤ K`, `Dβ₀` `(K, α)`-Hölder on `ℝⁿ`, and
`β₀ = -inwardUnitNormal Ω` on `∂Ω`. -/
theorem exists_c1Alpha_eq_neg_inwardUnitNormal {hn : 0 < n} {Ω : Set Eₙ} {α : ℝ≥0}
    (hα0 : 0 < α) (hα1 : α ≤ 1) (hΩ : IsC2AlphaDomain hn Ω α) :
    ∃ β₀ : Eₙ → Eₙ, ContDiff ℝ 1 β₀ ∧ (∃ K : ℝ≥0, (∀ x, ‖β₀ x‖ ≤ K ∧ ‖fderiv ℝ β₀ x‖ ≤ K) ∧
      HolderWith K α (fderiv ℝ β₀)) ∧ ∀ z ∈ frontier Ω, β₀ z = -inwardUnitNormal Ω z := by
  obtain ⟨b, hb⟩ := exists_ckHolder_eq_neg_inwardUnitNormal hα0 hα1 hΩ
  obtain ⟨h1, h2, h3⟩ := CkHolderSpace.c1Alpha_bounds hα1 b
  exact ⟨b, h1, ⟨_, fun x ↦ h2 x, h3⟩, hb⟩

end ReactionDiffusionLib.ObliqueProblem.BaseBridge
