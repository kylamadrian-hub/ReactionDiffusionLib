/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.GilbargTrudinger.Ch09_StrongSolutions.Condition947
public import ReactionDiffusionLib.GilbargTrudinger.Ch09_StrongSolutions.HasW2pWeakDerivs
public import ReactionDiffusionLib.GilbargTrudinger.Ch09_StrongSolutions.StrongOp
public import Mathlib.Topology.Connected.Basic
import ReactionDiffusionLib.GilbargTrudinger.Ch09_StrongSolutions.Thm9_22
import ReactionDiffusionLib.GilbargTrudinger.Internal.GT98.Cor924Setup
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.Algebra.Order.Chebyshev

/-!
# Interior strong positivity of nonnegative strong supersolutions

The first step of the proof of Lam–Lou, Lemma 1.3.5: "By the interior Harnack's inequality for
nonnegative strong supersolutions [16, Theorem 9.22] … It follows that the set
`A = {x ∈ Ω : w(x) = 0}` is open in `Ω`. Since `w ∈ C(Ω̄)`, we see that `A` is also closed.
Hence `A = Ω` or `A` is empty."

Here `L = aⁱʲDᵢⱼ + bⁱDᵢ + c` in the sign convention of Gilbarg–Trudinger (`strongOp`), so a
supersolution satisfies `Lw ≤ 0`. The book's operator `𝓛 = -aⁱʲDᵢⱼ - bⁱDᵢ - c` (Lam–Lou, (1.1))
is `bookOp`, and `𝓛w ≥ 0` is `Lw ≤ 0` (`bookOp_eq_neg_strongOp`).

The weak Harnack inequality (Gilbarg–Trudinger, Theorem 9.22, sealed as
`ReactionDiffusionLib.GilbargTrudinger.gt_thm_9_22`) is applied with `f = 0` on a ball
`B_{2R}(x₀)` on which `w ∈ W^{2,n}`; at a zero `x₀` of the continuous `w ≥ 0` it forces
`∫_{B_R(x₀)} w^p = 0`.

## Main statements

* `ReactionDiffusionLib.LamLou.StrongMax.eq_zero_on_ball_of_strongOp_nonpos`: the zero set of
  `w` is open.
* `ReactionDiffusionLib.LamLou.StrongMax.eqOn_zero_or_pos_of_strongOp_nonpos`: on a connected
  open set, `w ≡ 0` or `w > 0`.
* `ReactionDiffusionLib.LamLou.StrongMax.condition947_of_bounds`: uniform ellipticity and bounded
  coefficients give the standing setting (9.47).
* `ReactionDiffusionLib.LamLou.StrongMax.eqOn_zero_or_pos_of_bookOp_nonneg`: the book-facing
  form, for `w ∈ W^{2,p}(Ω)`, `p ≥ n`, `𝓛w ≥ 0`.

## References

* K.-Y. Lam and Y. Lou, *Introduction to Reaction-Diffusion Equations*, Springer, 2022,
  Lemma 1.3.5 and its proof.
* D. Gilbarg and N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*,
  2nd ed., Springer, Theorem 9.22.
-/

public section

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal

namespace ReactionDiffusionLib.LamLou.StrongMax

open ReactionDiffusionLib.GilbargTrudinger

variable {n : ℕ}

/-- The operator of Lam–Lou, (1.1): `𝓛u = -aⁱʲDᵢⱼu - bⁱDᵢu - cu`, evaluated at `x` with the
(weak) derivatives `Dᵢu = Du i`, `Dᵢⱼu = D2u i j`. -/
@[expose] def bookOp (a : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (c u : EuclideanSpace ℝ (Fin n) → ℝ) (Du : Fin n → EuclideanSpace ℝ (Fin n) → ℝ)
    (D2u : Fin n → Fin n → EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  -∑ i, ∑ j, a x i j * D2u i j x - ∑ i, b x i * Du i x - c x * u x

/-- Sign bridge: the book's `𝓛` is minus Gilbarg–Trudinger's `L`. -/
theorem bookOp_eq_neg_strongOp (a : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (c u : EuclideanSpace ℝ (Fin n) → ℝ) (Du : Fin n → EuclideanSpace ℝ (Fin n) → ℝ)
    (D2u : Fin n → Fin n → EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    bookOp a b c u Du D2u x = -strongOp a b c u Du D2u x := by
  simp only [bookOp, strongOp]; ring

/-- `𝓛w ≥ 0` (book) is `Lw ≤ 0` (Gilbarg–Trudinger). -/
theorem nonneg_bookOp_iff (a : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (c u : EuclideanSpace ℝ (Fin n) → ℝ) (Du : Fin n → EuclideanSpace ℝ (Fin n) → ℝ)
    (D2u : Fin n → Fin n → EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    0 ≤ bookOp a b c u Du D2u x ↔ strongOp a b c u Du D2u x ≤ 0 := by
  rw [bookOp_eq_neg_strongOp, neg_nonneg]

/-- **The zero set of a nonnegative strong supersolution is open.** Let `Ω` be open, (9.47) hold
in `Ω`, `u` be continuous and nonnegative in `Ω`, locally of class `W^{2,n}` with weak derivatives
`Du`, `D2u`, and `Lu ≤ 0` almost everywhere in `Ω`. If `u(x₀) = 0`, then `u` vanishes on a ball
around `x₀`. -/
theorem eq_zero_on_ball_of_strongOp_nonpos (hn : 0 < n) {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {a : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {b : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {c u : EuclideanSpace ℝ (Fin n) → ℝ} {Du : Fin n → EuclideanSpace ℝ (Fin n) → ℝ}
    {D2u : Fin n → Fin n → EuclideanSpace ℝ (Fin n) → ℝ} {lam γ ν : ℝ}
    (hΩ : IsOpen Ω) (hcond : Condition947 Ω a b c lam γ ν)
    (hloc : ∀ x ∈ Ω, ∃ r > 0, ball x r ⊆ Ω ∧ HasW2pWeakDerivs (ball x r) n u Du D2u)
    (hL : ∀ᵐ x ∂(volume.restrict Ω), strongOp a b c u Du D2u x ≤ 0)
    (hcont : ContinuousOn u Ω) (hnonneg : ∀ x ∈ Ω, 0 ≤ u x)
    {x₀ : EuclideanSpace ℝ (Fin n)} (hx₀ : x₀ ∈ Ω) (hu₀ : u x₀ = 0) :
    ∃ r > 0, ball x₀ r ⊆ Ω ∧ ∀ z ∈ ball x₀ r, u z = 0 := by
  obtain ⟨r, hr, hball, hW⟩ := hloc x₀ hx₀
  set R := r / 2 with hRdef
  have hR : 0 < R := by positivity
  have h2R : ball x₀ (2 * R) = ball x₀ r := by rw [hRdef]; congr 1; ring
  obtain ⟨p, C, hp, hC, H⟩ := gt_thm_9_22 hn γ (ν * R ^ 2)
  have hRr : ball x₀ R ⊆ ball x₀ r := ball_subset_ball (by rw [hRdef]; linarith)
  have hmain := H (Ω := ball x₀ r) (f := 0) (y := x₀) (R := R) isOpen_ball
    (Internal.GT98.Condition947.mono hcond hball) hW
    (ae_restrict_of_ae_restrict_of_subset hball hL) MemLp.zero
    h2R.le (ae_restrict_of_forall_mem measurableSet_ball fun z hz ↦
      hnonneg z (hball (h2R ▸ hz))) le_rfl
  simp only [eLpNorm_zero, mul_zero, add_zero] at hmain
  set I : ℝ≥0∞ := ∫⁻ z in ball x₀ R, ENNReal.ofReal (u z) ^ p
  set LHS : ℝ≥0∞ := ((volume (ball x₀ R))⁻¹ * I) ^ p⁻¹
  have hucont : ContinuousAt u x₀ := hcont.continuousAt (hΩ.mem_nhds hx₀)
  -- Step 1: the left-hand side vanishes, by continuity at the zero `x₀`.
  have hLHS : LHS = 0 := by
    by_contra hne
    have hpos : (0 : ℝ≥0∞) < LHS := pos_iff_ne_zero.2 hne
    have hg : ContinuousAt (fun x ↦ ENNReal.ofReal (C * u x)) x₀ :=
      ENNReal.continuous_ofReal.continuousAt.comp (continuousAt_const.mul hucont)
    have hev : ∀ᶠ x in 𝓝 x₀, ENNReal.ofReal (C * u x) < LHS :=
      hg.eventually_lt continuousAt_const (by simpa [hu₀] using hpos)
    obtain ⟨ε, hε, hεsub⟩ := Metric.mem_nhds_iff.1 hev
    have hmeas : (volume.restrict (ball x₀ R)) (ball x₀ (min ε R)) ≠ 0 := by
      rw [Measure.restrict_apply measurableSet_ball,
        inter_eq_left.2 (ball_subset_ball (min_le_right _ _))]
      exact (measure_ball_pos volume x₀ (lt_min hε hR)).ne'
    obtain ⟨x', hx', hle⟩ :=
      Measure.exists_mem_of_measure_ne_zero_of_ae hmeas (ae_restrict_of_ae hmain)
    have hlt := hεsub (ball_subset_ball (min_le_left _ _) hx')
    rw [← ENNReal.ofReal_mul hC.le] at hle
    exact (hle.trans_lt hlt).false
  -- Step 2: hence `∫_{B_R} u^p = 0`, so `u = 0` a.e. in `B_R`, hence everywhere in `B_R`.
  have hI : I = 0 := by
    have h1 : (volume (ball x₀ R))⁻¹ * I = 0 := by
      rcases (ENNReal.rpow_eq_zero_iff).1 hLHS with h | h
      · exact h.1
      · exact absurd h.2 (not_lt.2 (inv_pos.2 hp).le)
    rcases mul_eq_zero.1 h1 with h | h
    · exact absurd (ENNReal.inv_eq_zero.1 h) measure_ball_lt_top.ne
    · exact h
  have hcB : ContinuousOn u (ball x₀ R) := hcont.mono (hRr.trans hball)
  have hmeasI : AEMeasurable (fun z ↦ ENNReal.ofReal (u z) ^ p) (volume.restrict (ball x₀ R)) :=
    ((ENNReal.continuous_ofReal.comp_continuousOn hcB).aemeasurable
      measurableSet_ball).pow_const p
  have hae : u =ᵐ[volume.restrict (ball x₀ R)] 0 := by
    have h0 := (lintegral_eq_zero_iff' hmeasI).1 hI
    filter_upwards [h0, ae_restrict_mem measurableSet_ball] with z hz hzB
    have hz' : ENNReal.ofReal (u z) = 0 := by
      rcases (ENNReal.rpow_eq_zero_iff).1 hz with h | h
      · exact h.1
      · exact absurd h.2 (not_lt.2 hp.le)
    exact le_antisymm (ENNReal.ofReal_eq_zero.1 hz') (hnonneg z (hRr.trans hball hzB))
  exact ⟨R, hR, hRr.trans hball, fun z hz ↦
    Measure.eqOn_open_of_ae_eq hae isOpen_ball hcB continuousOn_const hz⟩

/-- **Interior strong positivity** (the dichotomy in the proof of Lam–Lou, Lemma 1.3.5). Under
the hypotheses of `eq_zero_on_ball_of_strongOp_nonpos`, on a connected open `Ω` either `u ≡ 0` or
`u > 0` in `Ω`. -/
theorem eqOn_zero_or_pos_of_strongOp_nonpos (hn : 0 < n) {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {a : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {b : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {c u : EuclideanSpace ℝ (Fin n) → ℝ} {Du : Fin n → EuclideanSpace ℝ (Fin n) → ℝ}
    {D2u : Fin n → Fin n → EuclideanSpace ℝ (Fin n) → ℝ} {lam γ ν : ℝ}
    (hΩ : IsOpen Ω) (hconn : IsPreconnected Ω) (hcond : Condition947 Ω a b c lam γ ν)
    (hloc : ∀ x ∈ Ω, ∃ r > 0, ball x r ⊆ Ω ∧ HasW2pWeakDerivs (ball x r) n u Du D2u)
    (hL : ∀ᵐ x ∂(volume.restrict Ω), strongOp a b c u Du D2u x ≤ 0)
    (hcont : ContinuousOn u Ω) (hnonneg : ∀ x ∈ Ω, 0 ≤ u x) :
    (∀ x ∈ Ω, u x = 0) ∨ ∀ x ∈ Ω, 0 < u x := by
  set U := interior (Ω ∩ u ⁻¹' {0})
  set V := Ω ∩ u ⁻¹' Ioi 0
  have hU : IsOpen U := isOpen_interior
  have hV : IsOpen V := hcont.isOpen_inter_preimage hΩ isOpen_Ioi
  have hUV : Disjoint U V := by
    refine Set.disjoint_left.2 fun x hxU hxV ↦ ?_
    have h0 : u x = 0 := (interior_subset hxU).2
    exact (lt_irrefl (0 : ℝ)) (h0 ▸ hxV.2)
  have hcover : Ω ⊆ U ∪ V := by
    intro x hx
    rcases (hnonneg x hx).eq_or_lt with h | h
    · left
      obtain ⟨r, hr, hball, hz⟩ := eq_zero_on_ball_of_strongOp_nonpos hn hΩ hcond hloc hL hcont
        hnonneg hx h.symm
      exact mem_interior_iff_mem_nhds.2 (Filter.mem_of_superset (ball_mem_nhds x hr)
        fun z hzB ↦ ⟨hball hzB, hz z hzB⟩)
    · exact Or.inr ⟨hx, h⟩
  rcases hconn.subset_or_subset hU hV hUV hcover with h | h
  · exact Or.inl fun x hx ↦ (interior_subset (h hx)).2
  · exact Or.inr fun x hx ↦ (h hx).2

/-- Entrywise bounds `|aⁱʲ| ≤ K` give `aⁱʲξᵢξⱼ ≤ nK|ξ|²`. -/
theorem sum_mul_le_card_mul_norm_sq {A : Matrix (Fin n) (Fin n) ℝ} {K : ℝ}
    (hA : ∀ i j, |A i j| ≤ K) (ξ : EuclideanSpace ℝ (Fin n)) :
    ∑ i, ∑ j, A i j * ξ i * ξ j ≤ n * K * ‖ξ‖ ^ 2 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  have hK : 0 ≤ K := (abs_nonneg _).trans (hA ⟨0, hn⟩ ⟨0, hn⟩)
  calc ∑ i, ∑ j, A i j * ξ i * ξ j ≤ ∑ i, ∑ j, K * (|ξ i| * |ξ j|) := by
        refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
        calc A i j * ξ i * ξ j ≤ |A i j * ξ i * ξ j| := le_abs_self _
          _ = |A i j| * (|ξ i| * |ξ j|) := by rw [abs_mul, abs_mul]; ring
          _ ≤ K * (|ξ i| * |ξ j|) := by gcongr; exact hA i j
    _ = K * (∑ i, |ξ i|) ^ 2 := by
        rw [sq, Finset.sum_mul_sum, Finset.mul_sum]
        simp only [Finset.mul_sum]
    _ ≤ K * (n * ∑ i, |ξ i| ^ 2) := by
        gcongr
        simpa using sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun i ↦ |ξ i|)
    _ = n * K * ‖ξ‖ ^ 2 := by
        rw [EuclideanSpace.real_norm_sq_eq]
        simp only [sq_abs]
        ring

/-- **Uniform ellipticity and bounded coefficients give (9.47).** If `lam > 0`,
`lam |ξ|² ≤ aⁱʲξᵢξⱼ` and `|aⁱʲ|, |b|, |c| ≤ K` in `Ω`, then `Condition947` holds with
`γ = nK/lam` and `ν = max ((K/lam)²) (K/lam)`. -/
theorem condition947_of_bounds {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {a : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {b : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {c : EuclideanSpace ℝ (Fin n) → ℝ} {lam K : ℝ} (hlam : 0 < lam)
    (hell : ∀ x ∈ Ω, ∀ ξ : EuclideanSpace ℝ (Fin n),
      lam * ‖ξ‖ ^ 2 ≤ ∑ i, ∑ j, a x i j * ξ i * ξ j)
    (hK : ∀ x ∈ Ω, (∀ i j, |a x i j| ≤ K) ∧ ‖b x‖ ≤ K ∧ |c x| ≤ K) :
    Condition947 Ω a b c lam (n * K / lam) (max ((K / lam) ^ 2) (K / lam)) := by
  refine ⟨hlam, hell, ⟨K, hK⟩, fun x hx ↦ ⟨lam, n * K, hlam, fun ξ ↦
    ⟨hell x hx ξ, sum_mul_le_card_mul_norm_sq (hK x hx).1 ξ⟩, le_rfl, ?_, ?_⟩⟩
  · refine le_max_of_le_left ?_
    gcongr
    exact (hK x hx).2.1
  · exact le_max_of_le_right (by gcongr; exact (hK x hx).2.2)

/-- On a set of finite measure, `W^{2,p}` with `q ≤ p` gives `W^{2,q}` (`1 ≤ q`). -/
theorem hasW2pWeakDerivs_of_le {Ω : Set (EuclideanSpace ℝ (Fin n))} {p q : ℝ≥0∞}
    {u : EuclideanSpace ℝ (Fin n) → ℝ} {Du : Fin n → EuclideanSpace ℝ (Fin n) → ℝ}
    {D2u : Fin n → Fin n → EuclideanSpace ℝ (Fin n) → ℝ} (h : HasW2pWeakDerivs Ω p u Du D2u)
    (hΩ : volume Ω ≠ ∞) (hq : 1 ≤ q) (hqp : q ≤ p) : HasW2pWeakDerivs Ω q u Du D2u := by
  have : IsFiniteMeasure (volume.restrict Ω) := isFiniteMeasure_restrict.2 hΩ
  obtain ⟨-, hu, hDu, hD2u, h1, h2⟩ := h
  exact ⟨hq, hu.mono_exponent hqp, fun i ↦ (hDu i).mono_exponent hqp,
    fun i j ↦ (hD2u i j).mono_exponent hqp, h1, h2⟩

/-- **Interior strong positivity, book form** (Lam–Lou, proof of Lemma 1.3.5, first step). Let
`Ω` be a connected open set, `w ∈ W^{2,p}(Ω)` with `p ≥ n ≥ 1`, continuous and nonnegative in
`Ω`, with `𝓛w ≥ 0` almost everywhere in `Ω`, where `𝓛 = -aⁱʲDᵢⱼ - bⁱDᵢ - c` is uniformly
elliptic with bounded coefficients. Then `w ≡ 0` or `w > 0` in `Ω`. -/
theorem eqOn_zero_or_pos_of_bookOp_nonneg (hn : 0 < n) {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {a : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {b : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {c w : EuclideanSpace ℝ (Fin n) → ℝ} {Dw : Fin n → EuclideanSpace ℝ (Fin n) → ℝ}
    {D2w : Fin n → Fin n → EuclideanSpace ℝ (Fin n) → ℝ} {lam K : ℝ} {p : ℝ≥0∞}
    (hΩ : IsOpen Ω) (hconn : IsPreconnected Ω) (hlam : 0 < lam)
    (hell : ∀ x ∈ Ω, ∀ ξ : EuclideanSpace ℝ (Fin n),
      lam * ‖ξ‖ ^ 2 ≤ ∑ i, ∑ j, a x i j * ξ i * ξ j)
    (hK : ∀ x ∈ Ω, (∀ i j, |a x i j| ≤ K) ∧ ‖b x‖ ≤ K ∧ |c x| ≤ K)
    (hW : HasW2pWeakDerivs Ω p w Dw D2w) (hnp : (n : ℝ≥0∞) ≤ p)
    (hL : ∀ᵐ x ∂(volume.restrict Ω), 0 ≤ bookOp a b c w Dw D2w x)
    (hcont : ContinuousOn w Ω) (hnonneg : ∀ x ∈ Ω, 0 ≤ w x) :
    (∀ x ∈ Ω, w x = 0) ∨ ∀ x ∈ Ω, 0 < w x := by
  refine eqOn_zero_or_pos_of_strongOp_nonpos hn hΩ hconn (condition947_of_bounds hlam hell hK)
    (fun x hx ↦ ?_) (hL.mono fun x hx ↦ (nonneg_bookOp_iff _ _ _ _ _ _ x).1 hx) hcont hnonneg
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hΩ x hx
  refine ⟨r, hr, hball, hasW2pWeakDerivs_of_le (Internal.GT98.HasW2pWeakDerivs.mono' hW hball)
    measure_ball_lt_top.ne (by exact_mod_cast hn) hnp⟩

end ReactionDiffusionLib.LamLou.StrongMax

end
