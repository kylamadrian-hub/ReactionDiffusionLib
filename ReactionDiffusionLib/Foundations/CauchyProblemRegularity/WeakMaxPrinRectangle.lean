/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.Foundations.CauchyProblemRegularity.AEDerivsCalculus

/-!
# Weak maximum principle on a rectangle (energy argument)

`rect_weak_max_of_bdd`: if `P` has weak derivatives (`HasAEDerivs`), satisfies a.e. on
`Rect = [t₁, t₂] × [a, R]` (inside the quadrant) the inequality
`P > m ⇒ Pₜ − P_yy − b P_y ≤ K (P − m)` with `|b| ≤ B` on `Rect` (no continuity or
measurability of `b`), and `P ≤ m` on the parabolic boundary of `Rect`, then `P ≤ m` on
`Rect`. `rect_weak_max` is the special case of a drift continuous on the quadrant.

Proof. Let `Z = (P − m)₊`, `D = 1_{P>m} P_y` and `F(τ) = ∫_a^R Z(τ, y)² dy`.
1. *Time* (`sq_posPart_eq_integral`): on each vertical line `P(·, y)` is absolutely
   continuous, hence so is `Z(·, y)`, with a.e. derivative `1_{P>m} Pₜ`
   (`posPart_ac_ae`, `hasDerivAt_posPart_of_differentiableAt`); so
   `Z(τ, y)² = ∫_{t₁}^τ 2 Z Pₜ dt` since `Z(t₁, y) = 0`.
2. *Space* (`posPart_ibp_eq`): at fixed `t`, integration by parts (boundary terms vanish)
   and `D = ∂_y Z` a.e. give `∫_a^R (Z P_yy + D P_y) = 0`.
3. *Pointwise bound and Fubini* (`slice_energy_le`): a.e. on `Rect`,
   `Z Pₜ ≤ Z P_yy + b Z D + K Z² ≤ Z P_yy + D P_y + (B²/4 + K) Z²`, using `Z P_y = Z D`,
   `D P_y = D²` and `b Z D ≤ D² + (B²/4) Z²`; the drift is gone before anything is
   integrated. Slicing (`Measure.ae_ae_of_ae_prod`) and step 2 give, for a.e. `t`,
   `∫_a^R 2 Z Pₜ dy ≤ C F(t)` with `C = 2 (B²/4 + K₊)`. Swapping the integrals of the
   bounded function `2 Z Pₜ` and step 1 give `F(τ) ≤ C ∫_{t₁}^τ F`.
4. *Gronwall* (`eq_zero_of_le_const_mul_integral`): `F` is continuous (computed with a
   clamped copy of `Z`), so `F ≡ 0`, hence `Z ≡ 0` on `Rect` by continuity.
-/

public section

namespace ReactionDiffusionLib.Cauchy
open Set Filter Topology MeasureTheory ReactionDiffusionLib.Comparison

/-- Where `max (p - m) 0` is differentiable and `p` has derivative `p'`, the derivative of
`max (p - m) 0` is `p'` on `{p > m}` and `0` elsewhere. -/
theorem hasDerivAt_posPart_of_differentiableAt {p : ℝ → ℝ} {p' m x : ℝ}
    (hp : HasDerivAt p p' x) (hZ : DifferentiableAt ℝ (fun x => max (p x - m) 0) x) :
    HasDerivAt (fun x => max (p x - m) 0) (if m < p x then p' else 0) x := by
  rcases lt_trichotomy m (p x) with h | h | h
  · rw [ite_eq_left_iff.2 (fun h' => absurd h h')]
    have hev : ∀ᶠ z in 𝓝 x, m < p z := hp.continuousAt.eventually (lt_mem_nhds h)
    refine (hp.sub_const m).congr_of_eventuallyEq ?_
    filter_upwards [hev] with z hz
    exact max_eq_left (by linarith)
  · rw [ite_eq_right_iff.2 (fun h' => absurd h' (by rw [h]; exact lt_irrefl _))]
    have hmin : IsLocalMin (fun x => max (p x - m) 0) x :=
      Filter.Eventually.of_forall fun z => by
        simp only [← h, sub_self, max_self]; exact le_max_right _ _
    have hd' := hZ.hasDerivAt
    rwa [hmin.hasDerivAt_eq_zero hd'] at hd'
  · rw [ite_eq_right_iff.2 (fun h' => absurd h' (not_lt.2 h.le))]
    have hev : ∀ᶠ z in 𝓝 x, p z < m := hp.continuousAt.eventually (gt_mem_nhds h)
    refine (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [hev] with z hz
    exact max_eq_right (by linarith)

/-- `max (p - m) 0` is absolutely continuous with a.e. derivative `1_{p > m} p'`. -/
theorem posPart_ac_ae {p p' : ℝ → ℝ} {a b m : ℝ} (hp : AbsolutelyContinuousOnInterval p a b)
    (hd : ∀ᵐ x, x ∈ uIcc a b → HasDerivAt p (p' x) x) :
    AbsolutelyContinuousOnInterval (fun x => max (p x - m) 0) a b ∧
      ∀ᵐ x, x ∈ uIcc a b →
        HasDerivAt (fun x => max (p x - m) 0) (if m < p x then p' x else 0) x := by
  have hL : LipschitzWith 1 (fun u : ℝ => max (u - m) 0) :=
    LipschitzWith.of_dist_le_mul fun u v => by
      simp only [Real.dist_eq, NNReal.coe_one, one_mul]
      have := abs_max_sub_max_le_abs (u - m) (v - m) 0
      rwa [show u - m - (v - m) = u - v by ring] at this
  have hac : AbsolutelyContinuousOnInterval (fun x => max (p x - m) 0) a b :=
    hL.comp_absolutelyContinuousOnInterval hp
  refine ⟨hac, ?_⟩
  filter_upwards [hd, hac.ae_differentiableAt] with x h1 h2 hx
  exact hasDerivAt_posPart_of_differentiableAt (h1 hx) (h2 hx)

/-- Time step: `(p - m)₊(b)² = ∫_a^b 2 (p - m)₊ p'` when `p(a) ≤ m`. -/
theorem sq_posPart_eq_integral {p p' : ℝ → ℝ} {a b m : ℝ}
    (hp : AbsolutelyContinuousOnInterval p a b)
    (hd : ∀ᵐ x, x ∈ uIcc a b → HasDerivAt p (p' x) x) (ha : p a ≤ m) :
    max (p b - m) 0 ^ 2 = ∫ x in a..b, 2 * (max (p x - m) 0 * p' x) := by
  obtain ⟨hac, hZd⟩ := posPart_ac_ae (m := m) hp hd
  have hsq := (ftc_of_ac_ae (hac.fun_mul hac) (ae_hasDerivAt_mul hZd hZd)).2
  have hza : max (p a - m) 0 = 0 := max_eq_right (by linarith)
  rw [hza] at hsq
  have : max (p b - m) 0 ^ 2 = max (p b - m) 0 * max (p b - m) 0 - 0 * 0 := by ring
  rw [this, hsq]
  refine intervalIntegral.integral_congr fun x _ => ?_
  split_ifs with h
  · ring
  · have : max (p x - m) 0 = 0 := max_eq_right (by linarith [not_lt.1 h])
    rw [this]; ring

/-- Space step (integration by parts): with `Z = (p - m)₊` and `D = 1_{p > m} p'`,
`∫_a^R (Z p'' + D p') = 0` when `p ≤ m` at both ends. The drift does not enter. -/
theorem posPart_ibp_eq {p py pyy : ℝ → ℝ} {a R m : ℝ} (haR : a ≤ R)
    (hp : ∀ y ∈ Icc a R, HasDerivAt p (py y) y)
    (hpyac : AbsolutelyContinuousOnInterval py a R)
    (hpyd : ∀ᵐ y, y ∈ uIcc a R → HasDerivAt py (pyy y) y)
    (hpa : p a ≤ m) (hpR : p R ≤ m) :
    IntervalIntegrable
        (fun y => max (p y - m) 0 * pyy y + (if m < p y then py y else 0) * py y) volume a R ∧
    ∫ y in a..R, (max (p y - m) 0 * pyy y + (if m < p y then py y else 0) * py y) = 0 := by
  have hI : uIcc a R = Icc a R := uIcc_of_le haR
  have hpyc' : ContinuousOn py (uIcc a R) := hpyac.continuousOn
  have hpac : AbsolutelyContinuousOnInterval p a R :=
    ac_of_hasDerivAt_of_continuousOn (fun x hx => hp x (hI ▸ hx)) hpyc'
  have hpd : ∀ᵐ x, x ∈ uIcc a R → HasDerivAt p (py x) x :=
    ae_of_all _ fun x hx => hp x (hI ▸ hx)
  obtain ⟨hZac, hZd⟩ := posPart_ac_ae (m := m) hpac hpd
  set Z := fun x => max (p x - m) 0 with hZdef
  set D := fun x => if m < p x then py x else 0 with hDdef
  have hpyyi : IntervalIntegrable pyy volume a R := (ftc_of_ac_ae hpyac hpyd).1
  have hZc : ContinuousOn Z (uIcc a R) := hZac.continuousOn
  have hDi : IntervalIntegrable D volume a R := (ftc_of_ac_ae hZac hZd).1
  have i1 : IntervalIntegrable (fun y => Z y * pyy y) volume a R := hpyyi.continuousOn_mul hZc
  have i3 : IntervalIntegrable (fun y => D y * py y) volume a R := hDi.mul_continuousOn hpyc'
  refine ⟨i1.add i3, ?_⟩
  have hibp := hZac.integral_mul_deriv_eq_deriv_mul hpyac
  have hZa : Z a = 0 := max_eq_right (by linarith)
  have hZR : Z R = 0 := max_eq_right (by linarith)
  rw [hZa, hZR, zero_mul, zero_mul, sub_zero, zero_sub] at hibp
  have e1 : ∫ y in a..R, Z y * deriv py y = ∫ y in a..R, Z y * pyy y := by
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [hpyd] with y hy hyI
    rw [(hy (uIoc_subset_uIcc hyI)).deriv]
  have e2 : ∫ y in a..R, deriv Z y * py y = ∫ y in a..R, D y * py y := by
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [hZd] with y hy hyI
    rw [(hy (uIoc_subset_uIcc hyI)).deriv]
  rw [e1, e2] at hibp
  rw [intervalIntegral.integral_add i1 i3, hibp]
  ring

/-- Slice inequality at a fixed time: from the a.e. differential inequality in `y`,
`∫_a^R 2 (p - m)₊ pₜ ≤ 2 (B²/4 + K₊) ∫_a^R (p - m)₊²`. The drift `β` is only assumed
bounded, `|β| ≤ B` (no measurability): it is removed pointwise by
`β Z D ≤ D² + (B²/4) Z²` before integrating. -/
theorem slice_energy_le {p py pyy pt β : ℝ → ℝ} {a R m K B : ℝ} (haR : a ≤ R)
    (hp : ∀ y ∈ Icc a R, HasDerivAt p (py y) y)
    (hpyac : AbsolutelyContinuousOnInterval py a R)
    (hpyd : ∀ᵐ y, y ∈ uIcc a R → HasDerivAt py (pyy y) y)
    (hB : ∀ y ∈ Icc a R, |β y| ≤ B)
    (hpa : p a ≤ m) (hpR : p R ≤ m)
    (hpt : IntegrableOn (fun y => 2 * (max (p y - m) 0 * pt y)) (Ioc a R))
    (hineq : ∀ᵐ y ∂(volume.restrict (Ioc a R)),
      m < p y → pt y - pyy y - β y * py y ≤ K * (p y - m)) :
    ∫ y in Ioc a R, 2 * (max (p y - m) 0 * pt y) ≤
      2 * (B ^ 2 / 4 + max K 0) * ∫ y in a..R, max (p y - m) 0 ^ 2 := by
  obtain ⟨hi, hle⟩ := posPart_ibp_eq haR hp hpyac hpyd hpa hpR
  have hI : uIcc a R = Icc a R := uIcc_of_le haR
  have hpc : ContinuousOn p (uIcc a R) := fun x hx =>
    (hp x (hI ▸ hx)).continuousAt.continuousWithinAt
  have hZc : ContinuousOn (fun y => max (p y - m) 0) (uIcc a R) :=
    by fun_prop
  have hZ2 : IntervalIntegrable (fun y => max (p y - m) 0 ^ 2) volume a R :=
    (hZc.pow 2).intervalIntegrable
  have hg : IntervalIntegrable (fun y =>
      2 * (max (p y - m) 0 * pyy y + (if m < p y then py y else 0) * py y) +
      2 * (B ^ 2 / 4 + K) * max (p y - m) 0 ^ 2) volume a R :=
    (hi.const_mul 2).add (hZ2.const_mul _)
  have h1 := setIntegral_mono_ae_restrict hpt hg.1 (by
    filter_upwards [hineq, ae_restrict_mem measurableSet_Ioc] with y hy hyI
    have hB0 : β y ^ 2 ≤ B ^ 2 := by
      have := hB y (Ioc_subset_Icc_self hyI)
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) this 2
    by_cases h : m < p y
    · rw [max_eq_left (sub_pos.2 h).le, ite_eq_left h]
      nlinarith [mul_le_mul_of_nonneg_left (hy h) (sub_pos.2 h).le,
        sq_nonneg (py y - β y * (p y - m) / 2),
        mul_le_mul_of_nonneg_right hB0 (sq_nonneg (p y - m))]
    · rw [max_eq_right (by linarith [not_lt.1 h]), ite_eq_right h]
      simp)
  rw [← intervalIntegral.integral_of_le haR, ← intervalIntegral.integral_of_le haR,
    intervalIntegral.integral_add (hi.const_mul 2) (hZ2.const_mul _)] at h1
  rw [← intervalIntegral.integral_of_le haR]
  simp only [intervalIntegral.integral_const_mul] at h1 ⊢
  rw [hle, mul_zero, zero_add] at h1
  have hI2 : 0 ≤ ∫ y in a..R, max (p y - m) 0 ^ 2 :=
    intervalIntegral.integral_nonneg haR fun y _ => sq_nonneg _
  have hK : K * ∫ y in a..R, max (p y - m) 0 ^ 2 ≤
      max K 0 * ∫ y in a..R, max (p y - m) 0 ^ 2 :=
    mul_le_mul_of_nonneg_right (le_max_left _ _) hI2
  nlinarith

/-- Gronwall with zero data: a continuous `F ≥ 0` with `F(τ) ≤ C ∫_{t₁}^τ F` on `[t₁, t₂]`
vanishes there. -/
theorem eq_zero_of_le_const_mul_integral {F : ℝ → ℝ} {t₁ t₂ C : ℝ} (hF : Continuous F)
    (h0 : ∀ t, 0 ≤ F t) (hle : ∀ τ ∈ Icc t₁ t₂, F τ ≤ C * ∫ t in t₁..τ, F t) :
    ∀ τ ∈ Icc t₁ t₂, F τ = 0 := by
  set G := fun τ => ∫ t in t₁..τ, F t with hGdef
  have hGd : ∀ x, HasDerivAt G (F x) x := fun x =>
    (hF.integral_hasStrictDerivAt t₁ x).hasDerivAt
  have hGc : Continuous G := continuous_iff_continuousAt.2 fun x => (hGd x).continuousAt
  have hG0 : ∀ τ ∈ Icc t₁ t₂, 0 ≤ G τ := fun τ hτ =>
    intervalIntegral.integral_nonneg hτ.1 fun t _ => h0 t
  have hb := norm_le_gronwallBound_of_norm_deriv_right_le (f := G) (f' := F) (δ := 0) (K := C)
    (a := t₁) (b := t₂)
    (ε := 0) hGc.continuousOn (fun x _ => (hGd x).hasDerivWithinAt) (by simp [G])
    (fun x hx => by
      rw [Real.norm_of_nonneg (h0 x), Real.norm_of_nonneg (hG0 x ⟨hx.1, hx.2.le⟩), add_zero]
      exact hle x ⟨hx.1, hx.2.le⟩)
  intro τ hτ
  have hGτ : G τ = 0 := by
    have := hb τ hτ
    rw [gronwallBound_ε0_δ0] at this
    exact norm_le_zero_iff.1 this
  have := hle τ hτ
  have h' : F τ ≤ C * G τ := this
  rw [hGτ, mul_zero] at h'
  exact le_antisymm h' (h0 τ)

/-- Weak maximum principle on a compact rectangle inside the quadrant (energy argument), for
a drift `b` that is only bounded on the rectangle (no continuity or measurability). -/
theorem rect_weak_max_of_bdd {P Pt Py Pyy b : ℝ × ℝ → ℝ} {t₀ t₁ t₂ a R m K B : ℝ}
    (hP : HasAEDerivs P Pt Py Pyy t₀) (ht₁ : t₀ < t₁) (ha : 0 < a) (haR : a ≤ R)
    (hB : ∀ q ∈ Icc t₁ t₂ ×ˢ Icc a R, |b q| ≤ B)
    (hineq : ∀ᵐ q ∂(volume.restrict (Icc t₁ t₂ ×ˢ Icc a R)),
      m < P q → Pt q - Pyy q - b q * Py q ≤ K * (P q - m))
    (hinit : ∀ y ∈ Icc a R, P (t₁, y) ≤ m)
    (hleft : ∀ t ∈ Icc t₁ t₂, P (t, a) ≤ m)
    (hright : ∀ t ∈ Icc t₁ t₂, P (t, R) ≤ m) :
    ∀ q ∈ Icc t₁ t₂ ×ˢ Icc a R, P q ≤ m := by
  rintro ⟨t, y⟩ ⟨⟨hqt1, hqt2⟩, ⟨hqa, hqR⟩⟩
  rcases le_or_gt t₂ t₁ with h12 | h12
  · rw [show t = t₁ from le_antisymm (hqt2.trans h12) hqt1]; exact hinit y ⟨hqa, hqR⟩
  rcases haR.eq_or_lt with haR' | haR'
  · rw [show y = a from le_antisymm (hqR.trans haR'.ge) hqa]; exact hleft t ⟨hqt1, hqt2⟩
  have hsub : Icc t₁ t₂ ×ˢ Icc a R ⊆ quadrant t₀ := fun q hq =>
    ⟨lt_of_lt_of_le ht₁ hq.1.1, lt_of_lt_of_le ha hq.2.1⟩
  have hsubC : Icc t₁ t₂ ×ˢ Icc a R ⊆ Ici t₀ ×ˢ Ici 0 := fun q hq =>
    ⟨(ht₁.trans_le hq.1.1).le, (ha.trans_le hq.2.1).le⟩
  have hcpt : IsCompact (Icc t₁ t₂ ×ˢ Icc a R) := isCompact_Icc.prod isCompact_Icc
  have hmeas : MeasurableSet (Icc t₁ t₂ ×ˢ Icc a R) :=
    measurableSet_Icc.prod measurableSet_Icc
  obtain ⟨M, hM⟩ := hP.bddOnCompact _ hcpt hsub
  have hPc := hP.continuousOn
  have hZcont : ContinuousOn (fun q => max (P q - m) 0) (Ici t₀ ×ˢ Ici 0) := by fun_prop
  obtain ⟨A, hA⟩ := exists_abs_le_of_continuousOn hcpt hsubC hZcont
  -- the clamped positive part and its energy
  let Zc : ℝ × ℝ → ℝ := fun q =>
    max (P ((projIcc t₁ t₂ h12.le q.1 : ℝ), (projIcc a R haR'.le q.2 : ℝ)) - m) 0
  have hZcc : Continuous Zc := by
    refine hZcont.comp_continuous (f := fun q : ℝ × ℝ =>
      ((projIcc t₁ t₂ h12.le q.1 : ℝ), (projIcc a R haR'.le q.2 : ℝ))) ?_ fun q => hsubC
        ⟨(projIcc t₁ t₂ h12.le q.1).2, (projIcc a R haR'.le q.2).2⟩
    exact ((continuous_subtype_val.comp continuous_projIcc).comp continuous_fst).prodMk
      ((continuous_subtype_val.comp continuous_projIcc).comp continuous_snd)
  have hZcEq : ∀ s ∈ Icc t₁ t₂, ∀ z ∈ Icc a R, Zc (s, z) = max (P (s, z) - m) 0 := by
    intro s hs z hz
    simp only [Zc, projIcc_of_mem _ hs, projIcc_of_mem _ hz]
  let Fc : ℝ → ℝ := fun τ => ∫ z in a..R, Zc (τ, z) ^ 2
  have hFcc : Continuous Fc :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun τ z => Zc (τ, z) ^ 2)
      (show Continuous fun p : ℝ × ℝ => Zc p ^ 2 from hZcc.pow 2) a R
  have hFc0 : ∀ s, 0 ≤ Fc s := fun s =>
    intervalIntegral.integral_nonneg haR'.le fun z _ => sq_nonneg _
  have hFcZ : ∀ s ∈ Icc t₁ t₂, Fc s = ∫ z in a..R, max (P (s, z) - m) 0 ^ 2 := by
    intro s hs
    refine intervalIntegral.integral_congr fun z hz => ?_
    rw [uIcc_of_le haR'.le] at hz
    simp only [hZcEq s hs z hz]
  have key : ∀ τ ∈ Icc t₁ t₂,
      Fc τ ≤ (2 * (B ^ 2 / 4 + max K 0)) * ∫ s in t₁..τ, Fc s := by
    intro τ hτ
    have hτ0 : t₀ < τ := ht₁.trans_le hτ.1
    -- time step on each vertical line
    have step1 : ∀ z ∈ Icc a R, max (P (τ, z) - m) 0 ^ 2 =
        ∫ s in t₁..τ, 2 * (max (P (s, z) - m) 0 * Pt (s, z)) := by
      intro z hz
      have hz0 : 0 < z := ha.trans_le hz.1
      have hint := hP.intervalIntegrable_t z t₁ τ hz0 ht₁ hτ0
      have heq : ∀ x ∈ Ioi t₀, P (x, z) = P (t₁, z) + ∫ s in t₁..x, Pt (s, z) :=
        fun x hx => by
          have := hP.eq_integral_t z t₁ x hz0 ht₁ hx
          linarith
      have hsubI := uIcc_subset_Ioi_of_pos ht₁ hτ0
      have hac := ac_of_eq_intervalIntegral (G := fun x => P (x, z)) hint
        (fun x hx => heq x (hsubI hx))
      have hd := ae_hasDerivAt_of_eq_integral (G := fun x => P (x, z)) isOpen_Ioi hsubI hint heq
      exact sq_posPart_eq_integral hac hd (hinit z hz)
    -- integrability on the product
    have hsubτ : Ioc t₁ τ ×ˢ Ioc a R ⊆ Icc t₁ t₂ ×ˢ Icc a R :=
      prod_mono (Ioc_subset_Icc_self.trans (Icc_subset_Icc_right hτ.2)) Ioc_subset_Icc_self
    have hWint : Integrable (fun q : ℝ × ℝ => 2 * (max (P q - m) 0 * Pt q))
        ((volume.restrict (Ioc t₁ τ)).prod (volume.restrict (Ioc a R))) := by
      rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
      have hZm : AEMeasurable (fun q => max (P q - m) 0)
          (volume.restrict (Ioc t₁ τ ×ˢ Ioc a R)) :=
        ((hZcont.mono hsubC).aemeasurable hmeas).mono_set hsubτ
      have hPtm : AEMeasurable Pt (volume.restrict (Ioc t₁ τ ×ˢ Ioc a R)) :=
        hP.aemeasurable_t.mono_set (hsubτ.trans hsub)
      refine ⟨(aemeasurable_const.mul (hZm.mul hPtm)).aestronglyMeasurable,
        HasFiniteIntegral.restrict_of_bounded (2 * (A * M))
          ((measure_mono hsubτ).trans_lt hcpt.measure_lt_top) ?_⟩
      refine ae_restrict_of_forall_mem (measurableSet_Ioc.prod measurableSet_Ioc) fun q hq => ?_
      have h1 := hA q (hsubτ hq)
      have h2 := (hM q (hsubτ hq)).1
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_two]
      exact mul_le_mul_of_nonneg_left (mul_le_mul h1 h2 (abs_nonneg _)
        ((abs_nonneg _).trans h1)) zero_le_two
    -- Fubini
    have hswap : ∫ z in a..R, max (P (τ, z) - m) 0 ^ 2 =
        ∫ s in Ioc t₁ τ, ∫ z in Ioc a R, 2 * (max (P (s, z) - m) 0 * Pt (s, z)) := by
      rw [intervalIntegral.integral_of_le haR'.le,
        setIntegral_congr_fun measurableSet_Ioc (fun z hz => step1 z (Ioc_subset_Icc_self hz))]
      simp_rw [intervalIntegral.integral_of_le hτ.1]
      exact (integral_integral_swap
        (f := fun s z => 2 * (max (P (s, z) - m) 0 * Pt (s, z))) hWint).symm
    -- the slice inequality for a.e. time
    have hprod : ∀ᵐ s ∂(volume.restrict (Icc t₁ t₂)), ∀ᵐ z ∂(volume.restrict (Icc a R)),
        m < P (s, z) → Pt (s, z) - Pyy (s, z) - b (s, z) * Py (s, z) ≤ K * (P (s, z) - m) := by
      have h := hineq
      rw [Measure.volume_eq_prod ℝ ℝ, ← Measure.prod_restrict] at h
      exact Measure.ae_ae_of_ae_prod h
    have hprod' := ae_restrict_of_ae_restrict_of_subset
      (Ioc_subset_Icc_self.trans (Icc_subset_Icc_right hτ.2)) hprod
    have hslice : ∀ᵐ s ∂(volume.restrict (Ioc t₁ τ)),
        ∫ z in Ioc a R, 2 * (max (P (s, z) - m) 0 * Pt (s, z)) ≤
          (2 * (B ^ 2 / 4 + max K 0)) * Fc s := by
      filter_upwards [hprod', hWint.prod_right_ae, ae_restrict_mem measurableSet_Ioc]
        with s hs hsi hsm
      have hsI : s ∈ Icc t₁ t₂ := ⟨hsm.1.le, hsm.2.trans hτ.2⟩
      have hs0 : t₀ < s := ht₁.trans hsm.1
      have hyint := hP.intervalIntegrable_yy s a R hs0 ha (ha.trans haR')
      have heqy : ∀ z ∈ Ioi (0 : ℝ), Py (s, z) = Py (s, a) + ∫ w in a..z, Pyy (s, w) :=
        fun z hz => by
          have := hP.eq_integral_yy s a z hs0 ha hz
          linarith
      have hsubI := uIcc_subset_Ioi_of_pos ha (ha.trans haR')
      have hpyac := ac_of_eq_intervalIntegral (G := fun z => Py (s, z)) hyint
        (fun z hz => heqy z (hsubI hz))
      have hpyd := ae_hasDerivAt_of_eq_integral (G := fun z => Py (s, z)) isOpen_Ioi hsubI
        hyint heqy
      rw [hFcZ s hsI]
      exact slice_energy_le (p := fun z => P (s, z)) (py := fun z => Py (s, z))
        (pyy := fun z => Pyy (s, z)) (pt := fun z => Pt (s, z)) (β := fun z => b (s, z))
        haR'.le (fun z hz => hP.hasDerivAt_y s z hs0 (ha.trans_le hz.1)) hpyac hpyd
        (fun z hz => hB (s, z) ⟨hsI, hz⟩) (hleft s hsI) (hright s hsI) hsi
        (ae_restrict_of_ae_restrict_of_subset Ioc_subset_Icc_self hs)
    rw [hFcZ τ hτ, hswap, intervalIntegral.integral_of_le hτ.1, ← integral_const_mul]
    exact integral_mono_ae hWint.integral_prod_left
      ((hFcc.intervalIntegrable t₁ τ).1.const_mul _) hslice
  have hF0 := eq_zero_of_le_const_mul_integral hFcc hFc0 key t ⟨hqt1, hqt2⟩
  by_contra hcon
  replace hcon := not_le.1 hcon
  have hpos : 0 < Fc t := by
    refine intervalIntegral.integral_pos haR' ?_ (fun _ _ => sq_nonneg _) ⟨y, ⟨hqa, hqR⟩, ?_⟩
    · exact ((hZcc.pow 2).comp (continuous_const.prodMk continuous_id)).continuousOn
    · rw [hZcEq t ⟨hqt1, hqt2⟩ y ⟨hqa, hqR⟩, max_eq_left (by linarith)]
      exact pow_pos (by linarith) 2
  linarith

/-- Weak maximum principle on a compact rectangle, for a drift continuous on the quadrant. -/
theorem rect_weak_max {P Pt Py Pyy b : ℝ × ℝ → ℝ} {t₀ t₁ t₂ a R m K : ℝ}
    (hP : HasAEDerivs P Pt Py Pyy t₀) (ht₁ : t₀ < t₁) (ha : 0 < a) (haR : a ≤ R)
    (hb : ContinuousOn b (quadrant t₀))
    (hineq : ∀ᵐ q ∂(volume.restrict (Icc t₁ t₂ ×ˢ Icc a R)),
      m < P q → Pt q - Pyy q - b q * Py q ≤ K * (P q - m))
    (hinit : ∀ y ∈ Icc a R, P (t₁, y) ≤ m)
    (hleft : ∀ t ∈ Icc t₁ t₂, P (t, a) ≤ m)
    (hright : ∀ t ∈ Icc t₁ t₂, P (t, R) ≤ m) :
    ∀ q ∈ Icc t₁ t₂ ×ˢ Icc a R, P q ≤ m := by
  have hsub : Icc t₁ t₂ ×ˢ Icc a R ⊆ quadrant t₀ := fun q hq =>
    ⟨lt_of_lt_of_le ht₁ hq.1.1, lt_of_lt_of_le ha hq.2.1⟩
  obtain ⟨B, hB⟩ := exists_abs_le_of_continuousOn
    (isCompact_Icc.prod isCompact_Icc) hsub hb
  exact rect_weak_max_of_bdd hP ht₁ ha haR hB hineq hinit hleft hright

end ReactionDiffusionLib.Cauchy
