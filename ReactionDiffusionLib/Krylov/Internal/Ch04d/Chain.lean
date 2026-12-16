/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.Krylov.Internal.Ch04d.Uniq
public import ReactionDiffusionLib.Krylov.Ch02_Parabolic.MemW12p

/-!
# Krylov, Theorem 4.3.12(i): a finite chain of exponents

Krylov, GSM 96, proof of Theorem 4.3.12 (p. 112): "one can find a decreasing sequence
`q_i ∈ [q, p]`, `i = 0, ..., m`, where `m` is finite and depends only on `q^{-1} − p^{-1}` and
`d`, such that `q_0 = p`, `q_m = q`, and `1/q_{i+1} < 1/q_i + 1/(d+1)`. Since
`|f|^{q_i} ≤ |f|^q + |f|^p`, we have that `f ∈ 𝓛_{q_i}(ℝ^{d+1}_T)` for all `i`."

* `chain`: an abstract version of this induction, for exponents between `p` and `q` in either
  order, with `1/q_i` equally spaced;
* `step_par`: one step, `u ∈ W^{1,2}_s`, `Lu + u_t − λu = f ∈ L_{s'}` and
  `(d + 1)|1/s − 1/s'| < 1` give `u ∈ W^{1,2}_{s'}` — take the solution `v ∈ W^{1,2}_{s'}` of
  Theorem 4.3.8(i) and apply `ae_eq_of_heat_eq` with `r = min(s, s')`;
* `part_i`: Theorem 4.3.12(i).
-/

@[expose] public section

namespace ReactionDiffusionLib.Krylov.Ch04d

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

variable {d : ℕ}

/-! ### The chain of exponents -/

theorem inv_toReal_mem {p : ℝ≥0∞} (hp : 1 < p) (hpt : p ≠ ∞) :
    0 < 1 / p.toReal ∧ 1 / p.toReal < 1 := by
  have h1 : 1 < p.toReal := by
    simpa using (ENNReal.toReal_lt_toReal ENNReal.one_ne_top hpt).2 hp
  exact ⟨by positivity, by rw [div_lt_one (by linarith)]; exact h1⟩

theorem ofReal_inv_props {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    1 < ENNReal.ofReal (1 / x) ∧ ENNReal.ofReal (1 / x) ≠ ∞ ∧
      1 / (ENNReal.ofReal (1 / x)).toReal = x := by
  refine ⟨ENNReal.one_lt_ofReal.2 ((one_lt_div hx0).2 hx1), ENNReal.ofReal_ne_top, ?_⟩
  rw [ENNReal.toReal_ofReal (by positivity), one_div_one_div]

theorem ofReal_inv_inv {p : ℝ≥0∞} (hpt : p ≠ ∞) :
    ENNReal.ofReal (1 / (1 / p.toReal)) = p := by
  rw [one_div_one_div, ENNReal.ofReal_toReal hpt]

/-- If `1/s` lies between `1/p` and `1/q`, then `s` lies between `p` and `q`. -/
theorem between_of_inv {p q : ℝ≥0∞} (hp : 1 < p) (hpt : p ≠ ∞) (hq : 1 < q) (hqt : q ≠ ∞)
    {x : ℝ} (h1 : min (1 / p.toReal) (1 / q.toReal) ≤ x)
    (h2 : x ≤ max (1 / p.toReal) (1 / q.toReal)) :
    (p ≤ ENNReal.ofReal (1 / x) ∧ ENNReal.ofReal (1 / x) ≤ q) ∨
      (q ≤ ENNReal.ofReal (1 / x) ∧ ENNReal.ofReal (1 / x) ≤ p) := by
  have hpa := inv_toReal_mem hp hpt
  have hqa := inv_toReal_mem hq hqt
  have mono : ∀ {y z : ℝ}, 0 < y → y ≤ z → ENNReal.ofReal (1 / z) ≤ ENNReal.ofReal (1 / y) :=
    fun hy hyz => ENNReal.ofReal_le_ofReal (one_div_le_one_div_of_le hy hyz)
  rcases le_total (1 / p.toReal) (1 / q.toReal) with h | h
  · rw [min_eq_left h] at h1
    rw [max_eq_right h] at h2
    right
    exact ⟨(ofReal_inv_inv hqt).symm.le.trans (mono (hpa.1.trans_le h1) h2),
      (mono hpa.1 h1).trans (ofReal_inv_inv hpt).le⟩
  · rw [min_eq_right h] at h1
    rw [max_eq_left h] at h2
    left
    exact ⟨(ofReal_inv_inv hpt).symm.le.trans (mono (hqa.1.trans_le h1) h2),
      (mono hqa.1 h1).trans (ofReal_inv_inv hqt).le⟩

/-- **A finite chain of exponents** from `p` to `q` with steps `|1/s − 1/s'| < δ`. -/
theorem chain {P : ℝ≥0∞ → Prop} {p q : ℝ≥0∞} (hp : 1 < p) (hpt : p ≠ ∞) (hq : 1 < q)
    (hqt : q ≠ ∞) {δ : ℝ} (hδ : 0 < δ)
    (step : ∀ s s' : ℝ≥0∞, 1 < s → s ≠ ∞ → 1 < s' → s' ≠ ∞ →
      ((p ≤ s' ∧ s' ≤ q) ∨ (q ≤ s' ∧ s' ≤ p)) → |1 / s.toReal - 1 / s'.toReal| < δ →
        P s → P s')
    (h0 : P p) : P q := by
  set a := 1 / p.toReal
  set b := 1 / q.toReal
  have ha := inv_toReal_mem hp hpt
  have hb := inv_toReal_mem hq hqt
  obtain ⟨m, hm⟩ := exists_nat_gt (|b - a| / δ)
  have hm0 : (0 : ℝ) < m := lt_of_le_of_lt (div_nonneg (abs_nonneg _) hδ.le) hm
  set x : ℕ → ℝ := fun k => a + (b - a) * (k / m)
  have hx : ∀ k ≤ m, min a b ≤ x k ∧ x k ≤ max a b := fun k hk => by
    have t0 : 0 ≤ (k : ℝ) / m := by positivity
    have t1 : (k : ℝ) / m ≤ 1 := (div_le_one hm0).2 (by exact_mod_cast hk)
    rcases le_total a b with h | h
    · rw [min_eq_left h, max_eq_right h]
      constructor <;> nlinarith
    · rw [min_eq_right h, max_eq_left h]
      constructor <;> nlinarith
  have hx01 : ∀ k ≤ m, 0 < x k ∧ x k < 1 := fun k hk =>
    ⟨(lt_min ha.1 hb.1).trans_le (hx k hk).1, (hx k hk).2.trans_lt (max_lt ha.2 hb.2)⟩
  have hdiff : ∀ k, |x k - x (k + 1)| < δ := fun k => by
    have e : x k - x (k + 1) = -((b - a) / m) := by
      simp only [x]
      push_cast
      field_simp
      ring
    rw [e, abs_neg, abs_div, abs_of_pos hm0, div_lt_iff₀ hm0]
    rwa [div_lt_iff₀ hδ, mul_comm] at hm
  have key : ∀ k ≤ m, P (ENNReal.ofReal (1 / x k)) := by
    intro k
    induction k with
    | zero =>
      intro _
      have e : x 0 = a := by simp [x]
      rw [e, ofReal_inv_inv hpt]
      exact h0
    | succ k ih =>
      intro hk
      have hk' : k ≤ m := Nat.le_of_succ_le hk
      obtain ⟨s1, s2, s3⟩ := ofReal_inv_props (hx01 k hk').1 (hx01 k hk').2
      obtain ⟨t1, t2, t3⟩ := ofReal_inv_props (hx01 (k + 1) hk).1 (hx01 (k + 1) hk).2
      refine step _ _ s1 s2 t1 t2 (between_of_inv hp hpt hq hqt (hx (k + 1) hk).1
        (hx (k + 1) hk).2) ?_ (ih hk')
      rw [s3, t3]
      exact hdiff k
  have e : x m = b := by
    simp only [x]
    rw [div_self hm0.ne']
    ring
  have := key m le_rfl
  rwa [e, ofReal_inv_inv hqt] at this

/-! ### Part (i) -/

variable {κ : ℝ}

theorem memLp_modelOp_restrict (hκ : 0 < κ) {a : ℝ → Matrix (Fin d) (Fin d) ℝ}
    (ha : IsCh4Coeff κ a) {T : WithBot ℝ} {p : ℝ≥0∞}
    {F : Fin d → Fin d → ℝ × (Fin d → ℝ) → ℂ}
    (hF : ∀ i j, MemLp (F i j) p (volume.restrict (halfSpace d T))) :
    MemLp (fun z => modelOp a F z) p (volume.restrict (halfSpace d T)) := by
  unfold modelOp
  refine memLp_finsetSum _ fun i _ => memLp_finsetSum _ fun j _ => ?_
  refine (hF i j).of_le_mul (c := κ⁻¹) ((aestronglyMeasurable_coeff ha T i j).mul
    (hF i j).aestronglyMeasurable) (Eventually.of_forall fun z => ?_)
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (ha.abs_entry_le hκ _ i j) (norm_nonneg _)

/-- One step of the chain. -/
theorem step_par (hκ : 0 < κ ∧ κ < 1) {a : ℝ → Matrix (Fin d) (Fin d) ℝ} (ha : IsCh4Coeff κ a)
    {lam : ℝ} (hlam : 0 < lam) {T : WithBot ℝ} {f : ℝ × (Fin d → ℝ) → ℂ} {s s' : ℝ≥0∞}
    (hs : 1 < s) (hst : s ≠ ∞) (hs' : 1 < s') (hs't : s' ≠ ∞)
    (hδ : ((d : ℝ) + 1) * |1 / s.toReal - 1 / s'.toReal| < 1)
    (hf : MemLp f s' (volume.restrict (halfSpace d T))) {u : ℝ × (Fin d → ℝ) → ℂ}
    (h : ∃ ut ux uxx, IsW12pSobolev s (halfSpace d T) u ut ux uxx ∧
      (fun z => modelOp a uxx z + ut z - (lam : ℂ) * u z) =ᵐ[volume.restrict (halfSpace d T)]
        f) :
    ∃ ut ux uxx, IsW12pSobolev s' (halfSpace d T) u ut ux uxx ∧
      (fun z => modelOp a uxx z + ut z - (lam : ℂ) * u z) =ᵐ[volume.restrict (halfSpace d T)]
        f := by
  obtain ⟨ut, ux, uxx, hu, huf⟩ := h
  obtain ⟨N, hN⟩ := Ch04b.krylov_thm_4_3_8_i d hκ hs' hs't.lt_top
  obtain ⟨v, vt, vx, vxx, hv, hvf, -⟩ := (hN a ha lam hlam T).1 f hf
  have he := huf.trans (EventuallyEq.symm hvf)
  have hd : (0 : ℝ) ≤ (d : ℝ) + 1 := by positivity
  have huv : u =ᵐ[volume.restrict (halfSpace d T)] v := by
    rcases le_total s s' with h | h
    · refine ae_eq_of_heat_eq hκ ha hlam hs le_rfl h hst hs't (by simp) ?_ hu hv he
      exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (le_abs_self _) hd) hδ
    · refine ae_eq_of_heat_eq hκ ha hlam hs' h le_rfl hst hs't ?_ (by simp) hu hv he
      rw [abs_sub_comm] at hδ
      exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (le_abs_self _) hd) hδ
  refine ⟨vt, vx, vxx, hv.congr_ae huv.symm EventuallyEq.rfl (fun _ => EventuallyEq.rfl)
    (fun _ _ => EventuallyEq.rfl), ?_⟩
  filter_upwards [huv, hvf] with z h1 h2
  rw [h1]
  exact h2

/-- **Krylov, Theorem 4.3.12(i).** -/
theorem part_i (hκ : 0 < κ ∧ κ < 1) {p q : ℝ≥0∞} (hp : 1 < p) (hp' : p < ∞) (hq : 1 < q)
    (hq' : q < ∞) {lam : ℝ} (hlam : 0 < lam) (T : WithBot ℝ)
    (a : ℝ → Matrix (Fin d) (Fin d) ℝ) (ha : IsCh4Coeff κ a) (u ut : ℝ × (Fin d → ℝ) → ℂ)
    (ux : Fin d → ℝ × (Fin d → ℝ) → ℂ) (uxx : Fin d → Fin d → ℝ × (Fin d → ℝ) → ℂ)
    (hu : IsW12pSobolev p (halfSpace d T) u ut ux uxx)
    (hF : MemLp (fun z => modelOp a uxx z + ut z - (lam : ℂ) * u z) q
      (volume.restrict (halfSpace d T))) :
    MemW12p q (halfSpace d T) u := by
  set f := fun z => modelOp a uxx z + ut z - (lam : ℂ) * u z
  have hfp : MemLp f p (volume.restrict (halfSpace d T)) :=
    ((memLp_modelOp_restrict hκ.1 ha hu.2.2.2.1).add hu.2.1).sub (hu.1.const_mul _)
  have hd : (0 : ℝ) < (d : ℝ) + 1 := by positivity
  set P : ℝ≥0∞ → Prop := fun s => ∃ ut ux uxx, IsW12pSobolev s (halfSpace d T) u ut ux uxx ∧
    (fun z => modelOp a uxx z + ut z - (lam : ℂ) * u z) =ᵐ[volume.restrict (halfSpace d T)] f
  have hp0 : p ≠ 0 := (zero_lt_one.trans hp).ne'
  have hq0 : q ≠ 0 := (zero_lt_one.trans hq).ne'
  have hstep : ∀ s s' : ℝ≥0∞, 1 < s → s ≠ ∞ → 1 < s' → s' ≠ ∞ →
      ((p ≤ s' ∧ s' ≤ q) ∨ (q ≤ s' ∧ s' ≤ p)) →
        |1 / s.toReal - 1 / s'.toReal| < 1 / ((d : ℝ) + 1) → P s → P s' := by
    intro s s' hs hst hs' hs't hb hδ hP
    have hf : MemLp f s' (volume.restrict (halfSpace d T)) := by
      rcases hb with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact memLp_of_between hfp hF hp0 hq'.ne h1 h2
      · exact memLp_of_between hF hfp hq0 hp'.ne h1 h2
    exact step_par hκ ha hlam hs hst hs' hs't ((lt_div_iff₀' hd).1 hδ) hf hP
  obtain ⟨ut', ux', uxx', h, -⟩ := chain hp hp'.ne hq hq'.ne (one_div_pos.2 hd) hstep
    ⟨ut, ux, uxx, hu, EventuallyEq.rfl⟩
  exact ⟨ut', ux', uxx', h⟩

end ReactionDiffusionLib.Krylov.Ch04d

end
