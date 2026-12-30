/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.Papers.CalvezLam.Internal.ValueBasic
public import Mathlib.Analysis.BoundedVariation
import Mathlib.Algebra.BigOperators.Module

/-!
# Pointwise variation: tools for Lemma 6 (Step #3), Lemma 8 and (3.10)–(3.12)

Calvez–Lam (arXiv:1809.05317v1), pp. 9, 11–13. The paper uses the chain rule for functions of
bounded variation and integrates by parts against the derivative measure `∂φ/∂s`. Here the same
estimates are obtained for the pointwise variation `eVariationOn`:

* `eVariationOn_prodMk_le`: the variation of `s ↦ (f(s), g(s))` is at most the sum of the
  variations; with Mathlib's `LipschitzOnWith.comp_eVariationOn_le` this gives
  "`[F ∘ (I, γ, p)]_BV ≤ [F]_Lip ([I]_BV + [γ]_BV + [p]_BV)`" (p. 9);
* `eVariationOn_Ioo_le_of_lipschitzOnWith`: "`[p]_BV(0,t) ≤ C t`" for Lipschitz `p`;
* `tendsto_eVariationOn_Ioo_zero`: (3.7), "`lim_{t→0⁺} [I]_BV(0,t) = 0`";
* `exists_abs_integral_mul_sub_le`: for `φ` of bounded variation on `(0, t)` and bounded `μ` with
  `M(s) = ∫₀ˢ μ`, the quantity `∫₀ᵗ φ μ` differs from `φ(c) M(t)` by at most
  `[φ]_BV(0,t) · sup |M| + ε`, for some `c ∈ (0, t)` (the integration by parts of p. 12, by
  Riemann sums and Abel summation).
-/

public section

namespace CalvezLam.Internal

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal

/-! ### Variation of pairs, of Lipschitz functions, and near the left endpoint -/

/-- The variation of `s ↦ (f(s), g(s))` is at most the sum of the variations. -/
theorem eVariationOn_prodMk_le {α E F : Type*} [LinearOrder α] [PseudoEMetricSpace E]
    [PseudoEMetricSpace F] (f : α → E) (g : α → F) (s : Set α) :
    eVariationOn (fun a ↦ (f a, g a)) s ≤ eVariationOn f s + eVariationOn g s := by
  refine iSup_le fun p ↦ ?_
  calc ∑ i ∈ Finset.range p.1,
        edist (f (p.2.1 (i + 1)), g (p.2.1 (i + 1))) (f (p.2.1 i), g (p.2.1 i))
      ≤ ∑ i ∈ Finset.range p.1, (edist (f (p.2.1 (i + 1))) (f (p.2.1 i)) +
          edist (g (p.2.1 (i + 1))) (g (p.2.1 i))) :=
        Finset.sum_le_sum fun i _ ↦ by
          rw [Prod.edist_eq]
          exact max_le le_self_add le_add_self
    _ = ∑ i ∈ Finset.range p.1, edist (f (p.2.1 (i + 1))) (f (p.2.1 i)) +
          ∑ i ∈ Finset.range p.1, edist (g (p.2.1 (i + 1))) (g (p.2.1 i)) :=
        Finset.sum_add_distrib
    _ ≤ eVariationOn f s + eVariationOn g s :=
        add_le_add (eVariationOn.sum_le p.2.2.1 p.2.2.2) (eVariationOn.sum_le p.2.2.1 p.2.2.2)

/-- A `K`-Lipschitz function on `(a, b)` has variation at most `K (b − a)` there. -/
theorem eVariationOn_Ioo_le_of_lipschitzOnWith {E : Type*} [PseudoEMetricSpace E] {f : ℝ → E}
    {K : ℝ≥0} {a b : ℝ} (hf : LipschitzOnWith K f (Ioo a b)) :
    eVariationOn f (Ioo a b) ≤ K * ENNReal.ofReal (b - a) := by
  have h := hf.comp_eVariationOn_le (g := id) (s := Ioo a b) (mapsTo_id _)
  have h2 : eVariationOn id (Ioo a b) ≤ ENNReal.ofReal (b - a) := by
    rw [← eVariationOn_id_Icc]
    exact eVariationOn.mono id Ioo_subset_Icc_self
  exact h.trans (by gcongr)

/-- (3.7): the variation on `(0, t)` of a function of bounded variation on `(0, T)` tends to `0`
as `t → 0⁺`. -/
theorem tendsto_eVariationOn_Ioo_zero {E : Type*} [PseudoEMetricSpace E] {f : ℝ → E} {T : ℝ}
    (hT : 0 < T) (hf : BoundedVariationOn f (Ioo 0 T)) :
    Tendsto (fun t ↦ eVariationOn f (Ioo 0 t)) (𝓝[>] 0) (𝓝 0) := by
  have h := hf.tendsto_eVariationOn_Ioc_zero 0
  rw [nhdsWithin_Ioo_eq_nhdsGT hT] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h
    (Eventually.of_forall fun _ ↦ bot_le) ?_
  filter_upwards [Ioo_mem_nhdsGT hT] with t ht
  exact eVariationOn.mono f fun s hs ↦ ⟨⟨hs.1, hs.2.trans ht.2⟩, hs.1, hs.2.le⟩

/-- The variations on consecutive open intervals add up to at most the variation on their
union. -/
theorem sum_eVariationOn_Ioo_le {E : Type*} [PseudoEMetricSpace E] (f : ℝ → E) {a : ℕ → ℝ}
    (ha : Monotone a) (n : ℕ) :
    ∑ i ∈ Finset.range n, eVariationOn f (Ioo (a i) (a (i + 1))) ≤
      eVariationOn f (Ioo (a 0) (a n)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ]
    refine (add_le_add ih le_rfl).trans ((eVariationOn.add_le_union f fun x hx y hy ↦
      (hx.2.trans hy.1).le).trans (eVariationOn.mono f ?_))
    rintro x (hx | hx)
    · exact ⟨hx.1, hx.2.trans_le (ha n.le_succ)⟩
    · exact ⟨(ha (Nat.zero_le n)).trans_lt hx.1, hx.2⟩

/-! ### Integration by parts against a function of bounded variation -/

/-- A function of bounded variation on `(0, t)` times an integrable function is integrable. -/
theorem intervalIntegrable_mul_of_boundedVariationOn {φ μ : ℝ → ℝ} {t : ℝ} (ht : 0 ≤ t)
    (hφ : BoundedVariationOn φ (Ioo 0 t)) (hμ : IntervalIntegrable μ volume 0 t) :
    IntervalIntegrable (fun s ↦ φ s * μ s) volume 0 t := by
  obtain ⟨J, -, hJ⟩ := exists_mem_Ioo_of_boundedVariationOn hφ
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le ht] at hμ ⊢
  refine Integrable.bdd_mul (c := J) hμ (aemeasurable_of_boundedVariationOn hφ).aestronglyMeasurable
    ((ae_restrict_iff' measurableSet_Ioo).mpr (Eventually.of_forall fun s hs ↦ ?_))
  rw [Real.norm_eq_abs]
  exact (abs_lt.mpr (hJ s hs)).le

/-- **Riemann–Stieltjes form of the integration by parts.** For a partition
`0 = a₀ < ⋯ < aₙ = t` of mesh at most `δ` with tags `ξᵢ ∈ (aᵢ, aᵢ₊₁)`,
`|∫₀ᵗ φ μ − φ(ξₙ₋₁) ∫₀ᵗ μ| ≤ [φ]_BV(0,t) (sup |M| + B δ)`, where `M(s) = ∫₀ˢ μ` and `|μ| ≤ B`. -/
theorem abs_integral_mul_sub_le_of_partition {φ μ : ℝ → ℝ} {t B S δ : ℝ} {n : ℕ} {a ξ : ℕ → ℝ}
    (hφ : BoundedVariationOn φ (Ioo 0 t)) (hμ : IntervalIntegrable μ volume 0 t)
    (hB : ∀ s ∈ Ioo 0 t, |μ s| ≤ B) (hS : ∀ s ∈ Icc 0 t, |∫ r in (0 : ℝ)..s, μ r| ≤ S)
    (hn : 0 < n) (ha : StrictMono a) (ha0 : a 0 = 0) (han : a n = t)
    (hξ : ∀ i < n, ξ i ∈ Ioo (a i) (a (i + 1))) (hδ : ∀ i < n, a (i + 1) - a i ≤ δ) :
    |(∫ s in (0 : ℝ)..t, φ s * μ s) - φ (ξ (n - 1)) * ∫ s in (0 : ℝ)..t, μ s| ≤
      (eVariationOn φ (Ioo 0 t)).toReal * S + (eVariationOn φ (Ioo 0 t)).toReal * B * δ := by
  set V := (eVariationOn φ (Ioo 0 t)).toReal with hV
  have ht : 0 ≤ t := by rw [← ha0, ← han]; exact ha.monotone (Nat.zero_le n)
  have hamem : ∀ i ≤ n, a i ∈ Icc 0 t := fun i hi ↦
    ⟨by rw [← ha0]; exact ha.monotone (Nat.zero_le i), by rw [← han]; exact ha.monotone hi⟩
  have hξmem : ∀ i < n, ξ i ∈ Ioo 0 t := fun i hi ↦
    ⟨(hamem i hi.le).1.trans_lt (hξ i hi).1, (hξ i hi).2.trans_le (hamem (i + 1) hi).2⟩
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB _ (hξmem 0 hn))
  have hS0 : 0 ≤ S := (abs_nonneg _).trans (hS 0 ⟨le_rfl, ht⟩)
  have hsub : ∀ i < n, Ioo (a i) (a (i + 1)) ⊆ Ioo 0 t := fun i hi s hs ↦
    ⟨(hamem i hi.le).1.trans_lt hs.1, hs.2.trans_le (hamem (i + 1) hi).2⟩
  have hφμ := intervalIntegrable_mul_of_boundedVariationOn ht hφ hμ
  have hmono : ∀ {f : ℝ → ℝ}, IntervalIntegrable f volume 0 t → ∀ i < n,
      IntervalIntegrable f volume (a i) (a (i + 1)) := fun hf i hi ↦
    hf.mono_set (uIcc_subset_uIcc (by rw [uIcc_of_le ht]; exact hamem i hi.le)
      (by rw [uIcc_of_le ht]; exact hamem (i + 1) hi))
  have hμ0 : ∀ i ≤ n, IntervalIntegrable μ volume 0 (a i) := fun i hi ↦
    hμ.mono_set (uIcc_subset_uIcc left_mem_uIcc (by rw [uIcc_of_le ht]; exact hamem i hi))
  set M : ℝ → ℝ := fun s ↦ ∫ r in (0 : ℝ)..s, μ r with hM
  set v : ℕ → ℝ := fun i ↦ (eVariationOn φ (Ioo (a i) (a (i + 1)))).toReal with hv
  set D : ℝ := ∑ i ∈ Finset.range n, φ (ξ i) * (M (a (i + 1)) - M (a i)) with hD
  -- the Riemann–Stieltjes sum approximates the integral
  have hpiece : ∀ i < n, |(∫ s in a i..a (i + 1), φ s * μ s) -
      φ (ξ i) * (M (a (i + 1)) - M (a i))| ≤ v i * B * δ := fun i hi ↦ by
    have e1 : M (a (i + 1)) - M (a i) = ∫ s in a i..a (i + 1), μ s :=
      intervalIntegral.integral_interval_sub_left (hμ0 (i + 1) hi) (hμ0 i hi.le)
    have e2 : (∫ s in a i..a (i + 1), φ s * μ s) - φ (ξ i) * (M (a (i + 1)) - M (a i)) =
        ∫ s in a i..a (i + 1), (φ s - φ (ξ i)) * μ s := by
      rw [e1, ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_sub
        (hmono hφμ i hi) ((hmono hμ i hi).const_mul _)]
      exact intervalIntegral.integral_congr fun s _ ↦ by ring
    have hle : a i ≤ a (i + 1) := ha.monotone i.le_succ
    have h := intervalIntegral.norm_integral_le_of_norm_le_const_ae (a := a i) (b := a (i + 1))
      (C := v i * B) (f := fun s ↦ (φ s - φ (ξ i)) * μ s) (by
        filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (a (i + 1)))] with s hs hmem
        rw [uIoc_of_le hle] at hmem
        have hs' : s ∈ Ioo (a i) (a (i + 1)) := ⟨hmem.1, lt_of_le_of_ne hmem.2 hs⟩
        rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
        have h1 := (hφ.mono (hsub i hi)).dist_le hs' (hξ i hi)
        rw [Real.dist_eq] at h1
        exact mul_le_mul h1 (hB s (hsub i hi hs')) (abs_nonneg _) ENNReal.toReal_nonneg)
    rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hle)] at h
    rw [e2]
    exact h.trans (mul_le_mul_of_nonneg_left (hδ i hi) (mul_nonneg ENNReal.toReal_nonneg hB0))
  have hvsum : ∑ i ∈ Finset.range n, v i ≤ V := by
    rw [hv, hV, ← ENNReal.toReal_sum fun i hi ↦
      hφ.mono (hsub i (Finset.mem_range.mp hi))]
    refine ENNReal.toReal_mono hφ ?_
    have h := sum_eVariationOn_Ioo_le φ ha.monotone n
    rwa [ha0, han] at h
  have hstep1 : |(∫ s in (0 : ℝ)..t, φ s * μ s) - D| ≤ V * B * δ := by
    have e : (∫ s in (0 : ℝ)..t, φ s * μ s) - D = ∑ i ∈ Finset.range n,
        ((∫ s in a i..a (i + 1), φ s * μ s) - φ (ξ i) * (M (a (i + 1)) - M (a i))) := by
      rw [Finset.sum_sub_distrib, intervalIntegral.sum_integral_adjacent_intervals
        (fun i hi ↦ hmono hφμ i hi), ha0, han]
    rw [e]
    calc |∑ i ∈ Finset.range n,
          ((∫ s in a i..a (i + 1), φ s * μ s) - φ (ξ i) * (M (a (i + 1)) - M (a i)))|
        ≤ ∑ i ∈ Finset.range n, v i * B * δ :=
          (Finset.abs_sum_le_sum_abs _ _).trans
            (Finset.sum_le_sum fun i hi ↦ hpiece i (Finset.mem_range.mp hi))
      _ = (∑ i ∈ Finset.range n, v i) * (B * δ) := by
          rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun i _ ↦ by ring
      _ ≤ V * (B * δ) := mul_le_mul_of_nonneg_right hvsum (mul_nonneg hB0
          ((sub_nonneg.mpr (ha.monotone (Nat.le_succ 0))).trans (hδ 0 hn)))
      _ = V * B * δ := by ring
  -- Abel summation
  have hM0 : M (a 0) = 0 := by rw [hM, ha0]; exact intervalIntegral.integral_same
  have hξmono : MonotoneOn ξ (Iic (n - 1)) := fun i hi j hj hij ↦ by
    rcases hij.eq_or_lt with rfl | hlt
    · exact le_rfl
    · have hi' : i < n := by have := mem_Iic.mp hi; omega
      have hj' : j < n := by have := mem_Iic.mp hj; omega
      exact ((hξ i hi').2.le.trans (ha.monotone hlt)).trans (hξ j hj').1.le
  have hjumps : ∑ i ∈ Finset.range (n - 1), |φ (ξ (i + 1)) - φ (ξ i)| ≤ V := by
    have h := eVariationOn.sum_le_of_monotoneOn_Iic (f := φ) (s := Ioo 0 t) hξmono
      fun i hi ↦ hξmem i (by omega)
    rw [hV, ← ENNReal.ofReal_le_iff_le_toReal hφ, ENNReal.ofReal_sum_of_nonneg
      fun i _ ↦ abs_nonneg _]
    refine le_of_eq_of_le (Finset.sum_congr rfl fun i _ ↦ ?_) h
    rw [edist_dist, Real.dist_eq]
  have hstep2 : |D - φ (ξ (n - 1)) * M t| ≤ V * S := by
    have e : D = φ (ξ (n - 1)) * M t -
        ∑ i ∈ Finset.range (n - 1), (φ (ξ (i + 1)) - φ (ξ i)) * M (a (i + 1)) := by
      have h := Finset.sum_range_by_parts (fun i ↦ φ (ξ i))
        (fun i ↦ M (a (i + 1)) - M (a i)) n
      simp only [smul_eq_mul, Finset.sum_range_sub (fun i ↦ M (a i)), hM0, sub_zero] at h
      rw [hD, h, han]
    rw [e, sub_sub_cancel_left, abs_neg]
    calc |∑ i ∈ Finset.range (n - 1), (φ (ξ (i + 1)) - φ (ξ i)) * M (a (i + 1))|
        ≤ ∑ i ∈ Finset.range (n - 1), |φ (ξ (i + 1)) - φ (ξ i)| * S :=
          (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i hi ↦ by
            rw [abs_mul]
            exact mul_le_mul_of_nonneg_left
              (hS _ (hamem (i + 1) (by have := Finset.mem_range.mp hi; omega))) (abs_nonneg _))
      _ = (∑ i ∈ Finset.range (n - 1), |φ (ξ (i + 1)) - φ (ξ i)|) * S := by
          rw [Finset.sum_mul]
      _ ≤ V * S := mul_le_mul_of_nonneg_right hjumps hS0
  have h3 := abs_sub_le (∫ s in (0 : ℝ)..t, φ s * μ s) D (φ (ξ (n - 1)) * M t)
  linarith

/-- **Integration by parts against a function of bounded variation** (p. 12). For `φ` of bounded
variation on `(0, t)`, `μ` bounded and integrable, `|∫₀ˢ μ| ≤ S` on `[0, t]`, and `ε > 0`, there
is `c ∈ (0, t)` with `|∫₀ᵗ φ μ − φ(c) ∫₀ᵗ μ| ≤ [φ]_BV(0,t) S + ε`. -/
theorem exists_abs_integral_mul_sub_le {φ μ : ℝ → ℝ} {t B S ε : ℝ} (ht : 0 < t)
    (hφ : BoundedVariationOn φ (Ioo 0 t)) (hμ : IntervalIntegrable μ volume 0 t)
    (hB : ∀ s ∈ Ioo 0 t, |μ s| ≤ B) (hS : ∀ s ∈ Icc 0 t, |∫ r in (0 : ℝ)..s, μ r| ≤ S)
    (hε : 0 < ε) :
    ∃ c ∈ Ioo 0 t, |(∫ s in (0 : ℝ)..t, φ s * μ s) - φ c * ∫ s in (0 : ℝ)..t, μ s| ≤
      (eVariationOn φ (Ioo 0 t)).toReal * S + ε := by
  set V := (eVariationOn φ (Ioo 0 t)).toReal with hV
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB (t / 2) ⟨by positivity, by linarith⟩)
  have hV0 : 0 ≤ V := ENNReal.toReal_nonneg
  set n : ℕ := ⌈V * B * t / ε⌉₊ + 1 with hn
  have hnpos : (0 : ℝ) < n := by rw [hn]; positivity
  have hnle : V * B * t / ε ≤ n := by
    rw [hn]
    push_cast
    linarith [Nat.le_ceil (V * B * t / ε)]
  have ha : StrictMono fun i : ℕ ↦ t * i / n := fun i j hij ↦ by
    have : (i : ℝ) < j := by exact_mod_cast hij
    change t * (i : ℝ) / n < t * j / n
    gcongr
  have hξ : ∀ i < n, t * (2 * i + 1) / (2 * n) ∈
      Ioo ((fun i : ℕ ↦ t * i / n) i) ((fun i : ℕ ↦ t * i / n) (i + 1)) := fun i _ ↦ by
    constructor
    · change t * i / n < t * (2 * i + 1) / (2 * n)
      rw [div_lt_div_iff₀ hnpos (by positivity)]
      nlinarith [mul_pos ht hnpos]
    · change t * (2 * i + 1) / (2 * n) < t * ((i + 1 : ℕ) : ℝ) / n
      rw [div_lt_div_iff₀ (by positivity) hnpos]
      push_cast
      nlinarith [mul_pos ht hnpos]
  have h := abs_integral_mul_sub_le_of_partition (δ := t / n) (n := n)
    (a := fun i : ℕ ↦ t * i / n) (ξ := fun i : ℕ ↦ t * (2 * i + 1) / (2 * n)) hφ hμ hB hS
    (by rw [hn]; exact Nat.succ_pos _) ha (by simp) (by field_simp) hξ
    (fun i _ ↦ by
      push_cast
      apply le_of_eq
      field_simp
      ring)
  have hmem : (n - 1 : ℕ) < n := by rw [hn]; omega
  refine ⟨t * (2 * ((n - 1 : ℕ) : ℝ) + 1) / (2 * n), ?_, h.trans ?_⟩
  · have h1 := hξ (n - 1) hmem
    refine ⟨lt_of_le_of_lt (by positivity) h1.1, h1.2.trans_le ?_⟩
    change t * (((n - 1 : ℕ) + 1 : ℕ) : ℝ) / n ≤ t
    rw [Nat.sub_add_cancel (by rw [hn]; omega)]
    exact le_of_eq (by field_simp)
  · have h2 : V * B * (t / n) ≤ ε := by
      rw [div_le_iff₀ hε] at hnle
      rw [← mul_div_assoc, div_le_iff₀ hnpos]
      linarith
    linarith

end CalvezLam.Internal
