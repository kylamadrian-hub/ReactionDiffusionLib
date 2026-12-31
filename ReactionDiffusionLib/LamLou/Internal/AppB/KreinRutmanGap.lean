/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.LamLou.Internal.AppB.KreinRutmanStrong
import TauCeti.Analysis.Normed.Operator.Compact.Spectrum

/-!
# Krein–Rutman theorem, strong form: the spectral gap

For a compact operator `T` on a real Banach space with a solid cone `K` (Lam–Lou,
Definition B.2.1(3)) that is strongly monotone, `T(K \ {0}) ⊂ Int K`, Lam–Lou, Theorem B.3.2(2)
and Theorem 1.3.4(2) state: "There exists an `ε > 0` such that `|λ| < r(T) − ε` for all
eigenvalues `λ ∈ ℂ \ {r(T)}`." Complex eigenvalues are those of the complexification: `λ = a + ib`
is an eigenvalue iff `Tx = ax − by`, `Ty = bx + ay` for some `(x, y) ≠ (0, 0)`.

The proof follows the book (p. 267–268): an eigenvalue `λ ≠ r(T)` with `|λ| = r(T)` is excluded
by an extremal argument on the "circle" `{Re(c (x + iy)) : |c| = 1}`, and compactness of `T`
leaves only finitely many eigenvalues with `|λ| ≥ r(T)/2`. In the extremal argument we use the
strictly positive dual eigenvector of PaperLib's `ContinuousLinearMap.kreinRutman_stronglyPositive`
(it vanishes on `x` and `y`, so the extremal elements are nonzero); finiteness is Tau Ceti's
`IsCompactOperator.finite_eigenvalues_norm_ge` applied to the complexification `T.complexify`.

## Main results

* `ReactionDiffusionLib.LamLou.not_peripheral_eigenpair`
* `ReactionDiffusionLib.LamLou.kreinRutman_strong_gap`
* `ReactionDiffusionLib.LamLou.kreinRutman_strong_gap_one_real` (non-vacuity)

## References

* K.-Y. Lam and Y. Lou, *Introduction to Reaction-Diffusion Equations*, Springer 2022,
  Theorems 1.3.4 and B.3.2 (proof on pp. 267–268).
* H. Amann, *Fixed point equations and nonlinear eigenvalue problems in ordered Banach spaces*,
  SIAM Rev. 18 (1976), Theorem 3.2.
-/

public section

namespace ReactionDiffusionLib.LamLou

open Set Metric Filter Topology

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- For a real eigenpair `(x, y)` of `T` with complex eigenvalue `z`, the real parts
`Re(c (x + iy)) = c.re • x - c.im • y` are mapped to `Re(c z (x + iy))`. -/
theorem eigenpair_apply_re_mul {T : X →L[ℝ] X} {z : ℂ} {x y : X}
    (hx : T x = z.re • x - z.im • y) (hy : T y = z.im • x + z.re • y) (c : ℂ) :
    T (c.re • x - c.im • y) = (c * z).re • x - (c * z).im • y := by
  rw [map_sub, map_smul, map_smul, hx, hy, Complex.mul_re, Complex.mul_im]
  module

/-- **Peripheral exclusion.** Let `K` be a solid cone, `T` strongly monotone
(`T(K \ {0}) ⊂ Int K`), `T u = r u` with `r > 0`, `u ∈ Int K`, and `φ` a functional, strictly
positive on `K \ {0}`, with `φ ∘ T = r φ`. Then no complex eigenvalue `z ≠ r` with `|z| = r` has an
eigenpair `(x, y) ≠ (0, 0)`, `Tx = (Re z) x − (Im z) y`, `Ty = (Im z) x + (Re z) y`. -/
theorem not_peripheral_eigenpair {K : Set X} (hK : IsSolidCone K) {T : X →L[ℝ] X}
    (hTK : T '' (K \ {0}) ⊆ interior K) {r : ℝ} (hr : 0 < r) {u : X} (hu : u ∈ interior K)
    (hTu : T u = r • u) {φ : StrongDual ℝ X} (hφK : ∀ w ∈ K, w ≠ 0 → 0 < φ w)
    (hφT : ∀ w, φ (T w) = r * φ w) {z : ℂ} {x y : X} (hxy : x ≠ 0 ∨ y ≠ 0)
    (hx : T x = z.re • x - z.im • y) (hy : T y = z.im • x + z.re • y) (hz : z ≠ (r : ℂ))
    (hnz : ‖z‖ = r) : False := by
  have hX : Nontrivial X := by
    rcases hxy with h | h
    · exact ⟨⟨x, 0, h⟩⟩
    · exact ⟨⟨y, 0, h⟩⟩
  set P : ℂ → X := fun c => c.re • x - c.im • y with hPdef
  have hPT : ∀ c, T (P c) = P (c * z) := eigenpair_apply_re_mul hx hy
  have hPcont : Continuous P := by
    simp only [hPdef]
    fun_prop
  have hPr : ∀ (s : ℝ) (c : ℂ), P ((s : ℂ) * c) = s • P c := by
    intro s c
    simp only [hPdef, Complex.re_ofReal_mul, Complex.im_ofReal_mul]
    module
  -- the dual eigenvector vanishes on `x` and `y`
  have hφnn : ∀ w ∈ K, 0 ≤ φ w := by
    intro w hw
    by_cases hw0 : w = 0
    · simp [hw0]
    · exact (hφK w hw hw0).le
  have hzr : (z.re - r) ^ 2 + z.im ^ 2 ≠ 0 := by
    intro h0
    have h1 : z.re = r := by nlinarith [sq_nonneg (z.re - r), sq_nonneg z.im]
    have h2 : z.im = 0 := by nlinarith [sq_nonneg (z.re - r), sq_nonneg z.im]
    exact hz (Complex.ext (by simp [h1]) (by simp [h2]))
  have e1 : z.re * φ x - z.im * φ y = r * φ x := by
    have := hφT x
    rw [hx, map_sub, map_smul, map_smul, smul_eq_mul, smul_eq_mul] at this
    exact this
  have e2 : z.im * φ x + z.re * φ y = r * φ y := by
    have := hφT y
    rw [hy, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul] at this
    exact this
  have hφx : φ x = 0 := by
    have : ((z.re - r) ^ 2 + z.im ^ 2) * φ x = 0 := by
      linear_combination (z.re - r) * e1 + z.im * e2
    exact (mul_eq_zero.1 this).resolve_left hzr
  have hφy : φ y = 0 := by
    have : ((z.re - r) ^ 2 + z.im ^ 2) * φ y = 0 := by
      linear_combination (-z.im) * e1 + (z.re - r) * e2
    exact (mul_eq_zero.1 this).resolve_left hzr
  have hφP : ∀ c, φ (P c) = 0 := by
    intro c
    simp [hPdef, hφx, hφy]
  have hu0 : u ≠ 0 := by
    rintro rfl
    exact hK.isSolidCone.1.zero_notMem_interior hu
  have hφu : 0 < φ u := hφK u (interior_subset hu) hu0
  have hφS : ∀ (t : ℝ) (c : ℂ), φ (t • u - P c) = t * φ u := by
    intro t c
    rw [map_sub, map_smul, hφP, smul_eq_mul, sub_zero]
  have hKc : IsClosed K := hK.1.1.1
  have hKsmul : ∀ (t : ℝ), 0 ≤ t → ∀ w ∈ K, t • w ∈ K :=
    fun t ht w hw => hK.1.2.1 t ht (smul_mem_smul_set hw)
  -- the set of admissible levels
  set S : Set ℝ := {t | ∀ c ∈ sphere (0 : ℂ) 1, t • u - P c ∈ K} with hSdef
  have hSclosed : IsClosed S := by
    simp only [hSdef, ofPred_forall]
    exact isClosed_iInter fun c => isClosed_iInter fun _ =>
      hKc.preimage (by fun_prop)
  have hSlow : ∀ t ∈ S, 0 ≤ t := by
    intro t ht
    have h1 := hφnn _ (ht 1 (by simp))
    rw [hφS] at h1
    exact nonneg_of_mul_nonneg_left h1 hφu
  have hSne : S.Nonempty := by
    obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.mp isOpen_interior u hu
    set M : ℝ := ‖x‖ + ‖y‖ with hM
    have hM0 : 0 ≤ M := by positivity
    have hPb : ∀ c ∈ sphere (0 : ℂ) 1, ‖P c‖ ≤ M := by
      intro c hc
      have hc1 : ‖c‖ = 1 := by simpa using hc
      have hre : |c.re| ≤ 1 := hc1 ▸ Complex.abs_re_le_norm c
      have him : |c.im| ≤ 1 := hc1 ▸ Complex.abs_im_le_norm c
      calc ‖P c‖ ≤ ‖c.re • x‖ + ‖c.im • y‖ := norm_sub_le _ _
        _ = |c.re| * ‖x‖ + |c.im| * ‖y‖ := by rw [norm_smul, norm_smul, Real.norm_eq_abs,
            Real.norm_eq_abs]
        _ ≤ 1 * ‖x‖ + 1 * ‖y‖ := by gcongr
        _ = M := by ring
    set t : ℝ := (M + 1) / ρ with ht
    have htpos : 0 < t := by positivity
    refine ⟨t, fun c hc => ?_⟩
    have hmem : u - t⁻¹ • P c ∈ K := by
      refine interior_subset (hball ?_)
      rw [mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul, Real.norm_eq_abs,
        abs_of_pos (inv_pos.2 htpos)]
      calc t⁻¹ * ‖P c‖ ≤ t⁻¹ * M := by gcongr; exact hPb c hc
        _ < ρ := by
          rw [ht, inv_div, div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
          nlinarith
    have := hKsmul t htpos.le _ hmem
    rwa [smul_sub, smul_smul, mul_inv_cancel₀ htpos.ne', one_smul] at this
  have hSbdd : BddBelow S := ⟨0, hSlow⟩
  set t₀ := sInf S with ht₀
  have ht₀S : t₀ ∈ S := hSclosed.csInf_mem hSne hSbdd
  rcases (hSlow t₀ ht₀S).eq_or_lt with h0 | hpos
  · -- `t₀ = 0`: then `-P c ∈ K` with `φ (-P c) = 0`, so `P c = 0` on the unit circle
    have hP0 : ∀ c ∈ sphere (0 : ℂ) 1, P c = 0 := by
      intro c hc
      have hmem := ht₀S c hc
      rw [← h0, zero_smul, zero_sub] at hmem
      by_contra hne
      have := hφK _ hmem (neg_ne_zero.2 hne)
      rw [map_neg, hφP, neg_zero] at this
      exact lt_irrefl 0 this
    have hx0 : x = 0 := by simpa [hPdef] using hP0 1 (by simp)
    have hy0 : y = 0 := by simpa [hPdef] using hP0 Complex.I (by simp)
    rcases hxy with h | h
    · exact h hx0
    · exact h hy0
  · -- `t₀ > 0`: strong monotonicity pushes the whole circle into `Int K`
    have hz0 : z ≠ 0 := by
      intro h
      rw [h, norm_zero] at hnz
      exact hr.ne hnz
    have hint : ∀ c ∈ sphere (0 : ℂ) 1, t₀ • u - P c ∈ interior K := by
      intro c hc
      set d : ℂ := c * (r : ℂ) / z with hd
      have hdz : d * z = (r : ℂ) * c := by
        rw [hd]
        field_simp
      have hdS : d ∈ sphere (0 : ℂ) 1 := by
        have hc1 : ‖c‖ = 1 := by simpa using hc
        rw [mem_sphere_zero_iff_norm, hd, norm_div, norm_mul, hc1, hnz, Complex.norm_real,
          Real.norm_eq_abs, abs_of_pos hr, one_mul, div_self hr.ne']
      have hmem : t₀ • u - P d ∈ K \ {0} := by
        refine ⟨ht₀S d hdS, fun h => ?_⟩
        have h' := congrArg φ (h : t₀ • u - P d = 0)
        rw [hφS, map_zero] at h'
        exact (mul_pos hpos hφu).ne' h'
      have himg := hTK ⟨_, hmem, rfl⟩
      have hT' : T (t₀ • u - P d) = r • (t₀ • u - P c) := by
        rw [map_sub, map_smul, hTu, hPT, hdz, hPr]
        module
      rw [hT'] at himg
      have := hK.isSolidCone.smul_mem_interior (inv_pos.2 hr) himg
      rwa [smul_smul, inv_mul_cancel₀ hr.ne', one_smul] at this
    have hcpt : IsCompact ((fun c => t₀ • u - P c) '' sphere (0 : ℂ) 1) :=
      (isCompact_sphere 0 1).image (by fun_prop)
    obtain ⟨ε, hε, hthick⟩ := hcpt.exists_thickening_subset_open isOpen_interior
      (by rintro _ ⟨c, hc, rfl⟩; exact hint c hc)
    set δ : ℝ := ε / (2 * (‖u‖ + 1)) with hδ
    have hδpos : 0 < δ := by positivity
    have hδS : t₀ - δ ∈ S := by
      intro c hc
      refine interior_subset (hthick ?_)
      rw [mem_thickening_iff]
      refine ⟨t₀ • u - P c, ⟨c, hc, rfl⟩, ?_⟩
      rw [dist_eq_norm, sub_smul, sub_sub_sub_cancel_right, sub_sub_cancel_left, norm_neg,
        norm_smul, Real.norm_eq_abs, abs_of_pos hδpos, hδ]
      rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
      nlinarith [norm_nonneg u]
    have := csInf_le hSbdd hδS
    rw [← ht₀] at this
    linarith

/-- A real eigenpair `(x, y) ≠ (0, 0)` for the complex number `z` gives the eigenvalue `z` of the
complexification `T.complexify`. -/
theorem hasEigenvalue_complexify_of_eigenpair {T : X →L[ℝ] X} {z : ℂ} {x y : X}
    (hxy : x ≠ 0 ∨ y ≠ 0) (hx : T x = z.re • x - z.im • y) (hy : T y = z.im • x + z.re • y) :
    Module.End.HasEigenvalue (T.complexify : Module.End ℂ (TauCeti.Complexification X)) z ∧
      T.complexify ⟨x, y⟩ = z • (⟨x, y⟩ : TauCeti.Complexification X) ∧
      (⟨x, y⟩ : TauCeti.Complexification X) ≠ 0 := by
  have hw : (⟨x, y⟩ : TauCeti.Complexification X) ≠ 0 := by
    intro h
    have h1 := congrArg TauCeti.Complexification.re h
    have h2 := congrArg TauCeti.Complexification.im h
    simp only [TauCeti.Complexification.zero_re, TauCeti.Complexification.zero_im] at h1 h2
    rcases hxy with h | h
    · exact h h1
    · exact h h2
  have hTw : T.complexify ⟨x, y⟩ = z • (⟨x, y⟩ : TauCeti.Complexification X) := by
    ext
    · rw [ContinuousLinearMap.complexify_apply_re, TauCeti.Complexification.smul_re]
      exact hx
    · rw [ContinuousLinearMap.complexify_apply_im, TauCeti.Complexification.smul_im]
      exact hy
  refine ⟨Module.End.hasEigenvalue_of_hasEigenvector ⟨?_, hw⟩, hTw, hw⟩
  rw [Module.End.mem_eigenspace_iff]
  exact hTw

/-- **Krein–Rutman, strong form, assertion 2** (Lam–Lou, Theorem B.3.2(2) = Theorem 1.3.4(2)):
there is `ε > 0` with `|λ| < r(T) − ε` for every complex eigenvalue `λ ≠ r(T)` of a compact,
strongly monotone operator on a real Banach space with a solid cone (on any `X`; for `X = {0}`
there are no eigenvalues). -/
theorem kreinRutman_strong_gap [CompleteSpace X] {K : Set X} (hK : IsSolidCone K)
    {T : X →L[ℝ] X} (hT : IsCompactOperator T) (hTK : T '' (K \ {0}) ⊆ interior K) :
    ∃ ε > 0, ∀ z : ℂ,
      (∃ x y : X, (x ≠ 0 ∨ y ≠ 0) ∧
        T x = z.re • x - z.im • y ∧ T y = z.im • x + z.re • y) →
      z ≠ (gelfandRadius T : ℂ) → ‖z‖ < gelfandRadius T - ε := by
  rcases subsingleton_or_nontrivial X with hX | hX
  · refine ⟨1, one_pos, ?_⟩
    rintro z ⟨x, y, hxy, -⟩
    rcases hxy with h | h
    · exact absurd (Subsingleton.elim x 0) h
    · exact absurd (Subsingleton.elim y 0) h
  obtain ⟨hr, ⟨u, hu, hTu, -⟩, ⟨φ, -, hφpos, hφT⟩, -⟩ :=
    ContinuousLinearMap.kreinRutman_stronglyPositive hK.isSolidCone hT
      (isStronglyPositiveOp_of_image_subset hTK)
  set r := gelfandRadius T with hrdef
  have hφT' : ∀ w, φ (T w) = r * φ w := by
    intro w
    have h := congrArg (fun f : StrongDual ℝ X => f w) hφT
    simpa [ContinuousLinearMap.precomp_apply] using h
  -- every complex eigenvalue `μ ≠ r` of the complexification has `‖μ‖ < r`
  have hlt : ∀ μ : ℂ,
      Module.End.HasEigenvalue (T.complexify : Module.End ℂ (TauCeti.Complexification X)) μ →
      μ ≠ (r : ℂ) → ‖μ‖ < r := by
    intro μ hμ hμr
    obtain ⟨w, hw⟩ := hμ.exists_hasEigenvector
    have hTw : T.complexify w = μ • w := hw.apply_eq_smul
    have hle : ‖μ‖ ≤ r :=
      ContinuousLinearMap.norm_le_gelfandRadius_of_eigenvalue_complexify hw.2 hTw
    refine lt_of_le_of_ne hle fun heq => ?_
    have hw0 : w.re ≠ 0 ∨ w.im ≠ 0 := by
      by_contra h
      push Not at h
      exact hw.2 (TauCeti.Complexification.ext (by simp [h.1]) (by simp [h.2]))
    have hx : T w.re = μ.re • w.re - μ.im • w.im := by
      rw [← ContinuousLinearMap.complexify_apply_re, hTw, TauCeti.Complexification.smul_re]
    have hy : T w.im = μ.im • w.re + μ.re • w.im := by
      rw [← ContinuousLinearMap.complexify_apply_im, hTw, TauCeti.Complexification.smul_im]
    exact not_peripheral_eigenpair hK hTK hr hu hTu hφpos hφT' hw0 hx hy hμr heq
  -- finitely many eigenvalues with `‖μ‖ ≥ r / 2`
  set G : Set ℂ := {μ | (Module.End.HasEigenvalue
      (T.complexify : Module.End ℂ (TauCeti.Complexification X)) μ ∧ r / 2 ≤ ‖μ‖) ∧
      μ ≠ (r : ℂ)} with hGdef
  have hG : G.Finite :=
    (hT.complexify.finite_eigenvalues_norm_ge (half_pos hr)).subset fun μ hμ => hμ.1
  have hev : ∀ᶠ ε in 𝓝[>] (0 : ℝ), (0 < ε ∧ ε < r / 2) ∧ ∀ μ ∈ G, ε < r - ‖μ‖ := by
    refine Filter.Eventually.and (Filter.Eventually.and self_mem_nhdsWithin ?_) ?_
    · exact (eventually_lt_nhds (half_pos hr)).filter_mono nhdsWithin_le_nhds
    · refine hG.eventually_all.2 fun μ hμ => ?_
      exact (eventually_lt_nhds (sub_pos.2 (hlt μ hμ.1.1 hμ.2))).filter_mono
        nhdsWithin_le_nhds
  obtain ⟨ε, ⟨hε0, hεr⟩, hεG⟩ := hev.exists
  refine ⟨ε, hε0, fun z ⟨x, y, hxy, hx, hy⟩ hz => ?_⟩
  by_cases hzr : r / 2 ≤ ‖z‖
  · have hzG : z ∈ G := ⟨⟨(hasEigenvalue_complexify_of_eigenpair hxy hx hy).1, hzr⟩, hz⟩
    linarith [hεG z hzG]
  · linarith

/-- Non-vacuity: the hypotheses of `kreinRutman_strong_gap` hold for the identity of `ℝ` with the
solid cone `[0, ∞)`, which gives a gap `ε > 0`. -/
theorem kreinRutman_strong_gap_one_real :
    ∃ ε > 0, ∀ z : ℂ,
      (∃ x y : ℝ, (x ≠ 0 ∨ y ≠ 0) ∧ (1 : ℝ →L[ℝ] ℝ) x = z.re • x - z.im • y ∧
        (1 : ℝ →L[ℝ] ℝ) y = z.im • x + z.re • y) →
      z ≠ (gelfandRadius (1 : ℝ →L[ℝ] ℝ) : ℂ) → ‖z‖ < gelfandRadius (1 : ℝ →L[ℝ] ℝ) - ε := by
  have hK : IsSolidCone (Ici (0 : ℝ)) :=
    ⟨isTotalCone_Ici_zero.1, by rw [interior_Ici]; exact ⟨1, mem_Ioi.2 one_pos⟩⟩
  have hT : IsCompactOperator (1 : ℝ →L[ℝ] ℝ) :=
    (isCompactOperator_id_iff_locallyCompactSpace.2 inferInstance :
      IsCompactOperator (id : ℝ → ℝ))
  have hTK : (1 : ℝ →L[ℝ] ℝ) '' (Ici 0 \ {0}) ⊆ interior (Ici 0) := by
    rintro _ ⟨x, ⟨hx, hx0⟩, rfl⟩
    rw [interior_Ici]
    exact lt_of_le_of_ne (mem_Ici.1 hx) (Ne.symm hx0)
  exact kreinRutman_strong_gap hK hT hTK

end ReactionDiffusionLib.LamLou
