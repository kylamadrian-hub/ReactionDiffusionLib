/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.Foundations.ComPrinSuperSub.TouchingAtMax
public import ReactionDiffusionLib.Foundations.ComPrinSuperSub.GenSuperSubDefs
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Order.CompletePartialOrder

/-!
# The comparison principle for generalized sub/supersolutions

`genComparison`: comparison of a generalized subsolution and a generalized
supersolution on an open space-time domain `D ⊆ {t > T₀}`, given order on `∂D`. The argument: if
`u − v` were positive somewhere in
`D̄ ∩ {t ≤ T₁}`, then `F = e^{−L t}(u − v) − Φ`, with the barrier
`Φ(t,x) = e^{κ(t−T₀)} ε (1 + x²)`, attains a positive maximum over `D̄ ∩ {t ≤ T₁}` at a
point `p ∈ D` (compactness in `x` comes from the growth of `Φ`). Touching at that maximum
(`touching_max`) gives `Φₜ − Φₓₓ − bΦₓ ≤ e^{−Lt}(f(u) − f(v) − L(u − v)) ≤ 0`, while the
barrier makes the left side positive.
-/

public section

namespace ReactionDiffusionLib.Comparison
open Set Filter Topology

/-- The barrier `Φ(t, x) = e^{κ(t − T₀)} ε (1 + x²)`. -/
noncomputable def genBarrier (T₀ κ ε : ℝ) (q : ℝ × ℝ) : ℝ :=
  Real.exp (κ * (q.1 - T₀)) * (ε * (1 + q.2 ^ 2))

/-- The barrier is continuous. -/
theorem continuous_genBarrier (T₀ κ ε : ℝ) : Continuous (genBarrier T₀ κ ε) := by
  unfold genBarrier; fun_prop

/-- The barrier is `C^{2,1}` on all of `ℝ²`, with `Φₜ = κΦ`, `Φₓ = e^{κ(t−T₀)} 2εx` and
`Φₓₓ = e^{κ(t−T₀)} 2ε`. -/
theorem hasC21_genBarrier (T₀ κ ε : ℝ) :
    HasC21 (genBarrier T₀ κ ε) (fun q => κ * genBarrier T₀ κ ε q)
      (fun q => Real.exp (κ * (q.1 - T₀)) * (2 * ε * q.2))
      (fun q => Real.exp (κ * (q.1 - T₀)) * (2 * ε)) univ where
  hasDerivAt_t p _ := by
    unfold genBarrier
    have h := (((hasDerivAt_id' p.1).sub_const T₀).const_mul κ).exp.mul_const
      (ε * (1 + p.2 ^ 2))
    convert h using 1; ring
  hasDerivAt_x p _ := by
    unfold genBarrier
    have h := (((hasDerivAt_pow 2 p.2).const_add 1).const_mul ε).const_mul
      (Real.exp (κ * (p.1 - T₀)))
    convert h using 1; ring
  hasDerivAt_xx p _ := by
    have h := ((hasDerivAt_id' p.2).const_mul (2 * ε)).const_mul (Real.exp (κ * (p.1 - T₀)))
    convert h using 1; ring
  continuousOn_t := by unfold genBarrier; exact Continuous.continuousOn (by fun_prop)
  continuousOn_x := Continuous.continuousOn (by fun_prop)
  continuousOn_xx := Continuous.continuousOn (by fun_prop)

/-- For `t ≥ T₀`, `κ ≥ 0`, `ε ≥ 0`: `ε (1 + x²) ≤ Φ(t, x)`. -/
theorem genBarrier_ge {T₀ κ ε : ℝ} {q : ℝ × ℝ} (hκ : 0 ≤ κ) (ht : T₀ ≤ q.1) (hε : 0 ≤ ε) :
    ε * (1 + q.2 ^ 2) ≤ genBarrier T₀ κ ε q := by
  unfold genBarrier
  have h1 : 1 ≤ Real.exp (κ * (q.1 - T₀)) :=
    Real.one_le_exp (mul_nonneg hκ (sub_nonneg.2 ht))
  have h2 : 0 ≤ ε * (1 + q.2 ^ 2) := by positivity
  nlinarith

/-- The barrier is positive when `ε > 0`. -/
theorem genBarrier_pos {T₀ κ ε : ℝ} (q : ℝ × ℝ) (hε : 0 < ε) : 0 < genBarrier T₀ κ ε q := by
  unfold genBarrier
  have := Real.exp_pos (κ * (q.1 - T₀))
  positivity

/-- Barrier inequality: for `|b| ≤ B`, `κ = B + 3` and `ε > 0`,
`Φₜ − Φₓₓ − bΦₓ > 0` (uses `2|x| ≤ 1 + x²`). -/
theorem genBarrier_ineq {T₀ κ ε B bq : ℝ} (q : ℝ × ℝ) (hε : 0 < ε) (hB : |bq| ≤ B)
    (hκ : κ = B + 3) :
    0 < κ * genBarrier T₀ κ ε q - Real.exp (κ * (q.1 - T₀)) * (2 * ε)
      - bq * (Real.exp (κ * (q.1 - T₀)) * (2 * ε * q.2)) := by
  have he := Real.exp_pos (κ * (q.1 - T₀))
  have hB0 : 0 ≤ B := (abs_nonneg _).trans hB
  have h1 : bq * q.2 ≤ B * |q.2| := by
    calc bq * q.2 ≤ |bq * q.2| := le_abs_self _
      _ = |bq| * |q.2| := abs_mul _ _
      _ ≤ B * |q.2| := mul_le_mul_of_nonneg_right hB (abs_nonneg _)
  have h2 : 2 * |q.2| ≤ 1 + q.2 ^ 2 := by
    nlinarith [sq_nonneg (|q.2| - 1), sq_abs q.2]
  have inner : 0 < κ * (ε * (1 + q.2 ^ 2)) - 2 * ε - bq * (2 * ε * q.2) := by
    subst hκ
    nlinarith [mul_le_mul_of_nonneg_left h1 hε.le, mul_le_mul_of_nonneg_left h2
      (mul_nonneg hε.le hB0), mul_pos hε (show (0:ℝ) < 1 + q.2 ^ 2 by positivity)]
  unfold genBarrier
  nlinarith [mul_pos he inner]

/-- `D̄ ∩ {t ≤ T₁}` lies in the slab `T₀ ≤ t ≤ T₁` when `D ⊆ {t > T₀}`. -/
theorem closure_inter_subset_slab {T₀ T₁ : ℝ} {D : Set (ℝ × ℝ)} (hD : D ⊆ {p | T₀ < p.1})
    {q : ℝ × ℝ} (hq : q ∈ closure D ∩ {p | p.1 ≤ T₁}) : T₀ ≤ q.1 ∧ q.1 ≤ T₁ := by
  refine ⟨?_, hq.2⟩
  have hcl : closure D ⊆ {p : ℝ × ℝ | T₀ ≤ p.1} :=
    closure_minimal (hD.trans fun p (hp : T₀ < p.1) => (le_of_lt hp : T₀ ≤ p.1))
      (isClosed_le continuous_const
      continuous_fst)
  exact hcl hq.1

/-- `D̄ ∩ {t ≤ T₁} ∩ {|x| ≤ R}` is compact when `D ⊆ {t > T₀}`. -/
theorem isCompact_closure_inter_ball {T₀ T₁ R : ℝ} {D : Set (ℝ × ℝ)} (hD : D ⊆ {p | T₀ < p.1}) :
    IsCompact (closure D ∩ {p | p.1 ≤ T₁} ∩ {p | |p.2| ≤ R}) := by
  have hcl : IsClosed (closure D ∩ {p : ℝ × ℝ | p.1 ≤ T₁} ∩ {p | |p.2| ≤ R}) :=
    (isClosed_closure.inter (isClosed_le continuous_fst continuous_const)).inter
      (isClosed_le (continuous_abs.comp continuous_snd) continuous_const)
  refine ((isCompact_Icc (a := T₀) (b := T₁)).prod (isCompact_Icc (a := -R) (b := R)))
    |>.of_isClosed_subset hcl ?_
  intro q hq
  obtain ⟨h1, h2⟩ := closure_inter_subset_slab hD hq.1
  exact ⟨⟨h1, h2⟩, abs_le.1 hq.2⟩

/-- **Comparison principle** for generalized sub/supersolutions. -/
theorem genComparison :
    ∀ (T₀ T₁ : ℝ) (D : Set (ℝ × ℝ)) (b : ℝ × ℝ → ℝ) (f : ℝ × ℝ → ℝ → ℝ)
      (u v : ℝ × ℝ → ℝ),
      IsOpen D → D ⊆ {p | T₀ < p.1} → CoeffHyp b f D →
      ContinuousOn u (closure D ∩ {p | p.1 ≤ T₁}) →
      ContinuousOn v (closure D ∩ {p | p.1 ≤ T₁}) →
      BddAbove (u '' (closure D ∩ {p | p.1 ≤ T₁})) →
      BddBelow (v '' (closure D ∩ {p | p.1 ≤ T₁})) →
      IsGenSub b f u D → IsGenSuper b f v D →
      (∀ p ∈ frontier D, p.1 ≤ T₁ → u p ≤ v p) →
      ∀ p ∈ closure D, p.1 ≤ T₁ → u p ≤ v p := by
  intro T₀ T₁ D b f u v hDo hD hC hu hv hU hW hsub hsup hbd ps hps hpsT
  by_contra hcon
  push Not at hcon
  set S := closure D ∩ {p : ℝ × ℝ | p.1 ≤ T₁} with hSdef
  have hpsS : ps ∈ S := ⟨hps, hpsT⟩
  obtain ⟨U, hUb⟩ := hU
  obtain ⟨W, hWb⟩ := hW
  have hUq : ∀ q ∈ S, u q ≤ U := fun q hq => hUb ⟨q, hq, rfl⟩
  have hWq : ∀ q ∈ S, W ≤ v q := fun q hq => hWb ⟨q, hq, rfl⟩
  -- Lipschitz constant and drift bound
  obtain ⟨L₀, hL₀⟩ := hC.lip_f (max |U| |W| + 1) (by positivity)
  set L := max L₀ 0 with hLdef
  have hL : 0 ≤ L := le_max_right _ _
  have hlip : ∀ p ∈ D, ∀ z z' : ℝ, |z| ≤ max |U| |W| + 1 → |z'| ≤ max |U| |W| + 1 →
      |f p z - f p z'| ≤ L * |z - z'| := fun p hp z z' hz hz' =>
    (hL₀ p hp z z' hz hz').trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (abs_nonneg _))
  obtain ⟨B₀, hB₀⟩ := hC.bdd_b T₁
  set B := max B₀ 0 with hBdef
  have hB : 0 ≤ B := le_max_right _ _
  have hbB : ∀ p ∈ D, p.1 ≤ T₁ → |b p| ≤ B := fun p hp ht => (hB₀ p hp ht).trans
    (le_max_left _ _)
  set κ := B + 3 with hκdef
  have hκ : 0 ≤ κ := by positivity
  -- choice of ε
  set a := Real.exp (-L * ps.1) * (u ps - v ps) with hadef
  have ha : 0 < a := mul_pos (Real.exp_pos _) (sub_pos.2 hcon)
  set A := Real.exp (κ * (ps.1 - T₀)) * (1 + ps.2 ^ 2) with hAdef
  have hA : 0 < A := by have := Real.exp_pos (κ * (ps.1 - T₀)); positivity
  set ε := a / (2 * A) with hεdef
  have hε : 0 < ε := by positivity
  set Φ := genBarrier T₀ κ ε with hΦdef
  set F : ℝ × ℝ → ℝ := fun q => Real.exp (-L * q.1) * (u q - v q) - Φ q with hFdef
  have hFps : 0 < F ps := by
    have : Φ ps = a / 2 := by
      simp only [hΦdef, genBarrier, hεdef, hAdef]
      field_simp
    simp only [hFdef]
    rw [this]; linarith
  -- growth bound
  set C := Real.exp (-L * T₀) * max (U - W) 0 with hCdef
  have hFle : ∀ q ∈ S, F q ≤ C - ε * q.2 ^ 2 := by
    intro q hq
    obtain ⟨h1, _⟩ := closure_inter_subset_slab hD hq
    have he : Real.exp (-L * q.1) ≤ Real.exp (-L * T₀) :=
      Real.exp_le_exp.2 (by nlinarith)
    have huv : u q - v q ≤ max (U - W) 0 :=
      (by linarith [hUq q hq, hWq q hq] : u q - v q ≤ U - W).trans (le_max_left _ _)
    have h3 : Real.exp (-L * q.1) * (u q - v q) ≤ C :=
      (mul_le_mul_of_nonneg_left huv (Real.exp_pos _).le).trans
        (mul_le_mul_of_nonneg_right he (le_max_right _ _))
    have h4 := genBarrier_ge (T₀ := T₀) (κ := κ) (q := q) hκ h1 hε.le
    simp only [hFdef, hΦdef]
    nlinarith
  have hC0 : 0 ≤ C := mul_nonneg (Real.exp_pos _).le (le_max_right _ _)
  set R := |ps.2| + C / ε + 1 with hRdef
  have hR1 : 1 ≤ R := by have := div_nonneg hC0 hε.le; have := abs_nonneg ps.2; linarith
  have hFneg : ∀ q ∈ S, R < |q.2| → F q < 0 := by
    intro q hq hqR
    have h1 : C / ε < R := by have := abs_nonneg ps.2; linarith
    have h2 : R ≤ q.2 ^ 2 := by
      rw [← sq_abs]; nlinarith
    have h3 : C < ε * q.2 ^ 2 := by
      rw [div_lt_iff₀ hε] at h1; nlinarith
    linarith [hFle q hq]
  -- maximum on the compact set
  set K := S ∩ {p : ℝ × ℝ | |p.2| ≤ R} with hKdef
  have hK : IsCompact K := isCompact_closure_inter_ball hD
  have hpsK : ps ∈ K := ⟨hpsS, by simp only [mem_ofPred_eq, hRdef]; linarith [div_nonneg hC0 hε.le]⟩
  have hFc : ContinuousOn F K := by
    have hsub : K ⊆ S := inter_subset_left
    refine ContinuousOn.sub (ContinuousOn.mul (Continuous.continuousOn (by fun_prop))
      ((hu.mono hsub).sub (hv.mono hsub))) (Continuous.continuousOn ?_)
    exact continuous_genBarrier T₀ κ ε
  obtain ⟨p, hpK, hpmax⟩ := hK.exists_isMaxOn ⟨ps, hpsK⟩ hFc
  have hFp : 0 < F p := hFps.trans_le (hpmax hpsK)
  have hpS : p ∈ S := hpK.1
  have hglob : ∀ q ∈ S, F q ≤ F p := by
    intro q hq
    by_cases hqR : |q.2| ≤ R
    · exact hpmax ⟨hq, hqR⟩
    · exact ((hFneg q hq (lt_of_not_ge hqR)).trans hFp).le
  have huvp : v p < u p := by
    by_contra h
    push Not at h
    have : F p ≤ -Φ p := by
      simp only [hFdef]
      nlinarith [Real.exp_pos (-L * p.1)]
    linarith [genBarrier_pos (T₀ := T₀) (κ := κ) p hε]
  have hpD : p ∈ D := by
    by_contra h
    have hfr : p ∈ frontier D := by rw [hDo.frontier_eq]; exact ⟨hpS.1, h⟩
    linarith [hbd p hfr hpS.2]
  -- touching
  have htouch := touching_max (O := univ) L hsub hsup hpD isOpen_univ trivial
    (hasC21_genBarrier T₀ κ ε) (fun q hq hqp => hglob q ⟨subset_closure hq.1, hqp.trans hpS.2⟩)
  have hlhs := genBarrier_ineq (T₀ := T₀) (ε := ε) p hε (hbB p hpD hpS.2) hκdef
  have hM : max |U| |W| ≤ max |U| |W| + 1 := by linarith
  have hup : |u p| ≤ max |U| |W| + 1 := by
    rw [abs_le]; constructor
    · linarith [hWq p hpS, neg_abs_le W, le_max_right |U| |W|]
    · linarith [hUq p hpS, le_abs_self U, le_max_left |U| |W|]
  have hvp : |v p| ≤ max |U| |W| + 1 := by
    rw [abs_le]; constructor
    · linarith [hWq p hpS, neg_abs_le W, le_max_right |U| |W|]
    · linarith [hUq p hpS, le_abs_self U, le_max_left |U| |W|]
  have hf := hlip p hpD (u p) (v p) hup hvp
  rw [abs_of_pos (sub_pos.2 huvp)] at hf
  have hrhs : Real.exp (-L * p.1) * (f p (u p) - f p (v p) - L * (u p - v p)) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le
      (by linarith [le_abs_self (f p (u p) - f p (v p))])
  linarith

end ReactionDiffusionLib.Comparison

end
