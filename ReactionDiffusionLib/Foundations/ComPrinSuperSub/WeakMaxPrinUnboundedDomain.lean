/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.Foundations.ComPrinSuperSub.GenSuperSubDefs
public import ReactionDiffusionLib.Foundations.ComPrinSuperSub.TouchingAtMax
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Order.CompletePartialOrder

/-!
# Weak maximum principle on unbounded domains (dimension one)

`weakMaxPrinciple_unbounded` (Lam–Lou, Thm 6.2.1, with `N = 1`, `a ≡ 1`) by a pointwise argument.

* On a short time window `[s, s + 1/(32k)]` the Gaussian barrier
  `H(t,x) = exp((k + 32k²(t - s)) x² + ν t)` is a strict supersolution of
  `H_t - H_xx - b H_x > 0` and dominates `e^{k x²}`.
* If `u ≤ 0` at time `s`, maximize `e^{-λ t} u - ε H` on a compact box. The decay
  hypothesis keeps the maximum off `|x| = R`, the boundary data keep it off `∂Ω`, and
  `touching_max` (with the zero supersolution) gives a contradiction at an interior point.
* Stepping in time by `1/(32k)` covers `[0, T)`; continuity gives `t = T`.
-/

public section

namespace ReactionDiffusionLib.Comparison

open Set Filter Topology

/-- The time profile `a(t) = k + 32 k² (t - s)` of the Gaussian barrier. -/
noncomputable def gaussBarrierRate (k s t : ℝ) : ℝ := k + 32 * k ^ 2 * (t - s)

/-- The Gaussian barrier `H(t,x) = exp(a(t) x² + ν t)`. -/
noncomputable def gaussBarrier (k s ν : ℝ) (q : ℝ × ℝ) : ℝ := Real.exp
    (gaussBarrierRate k s q.1 * q.2 ^ 2 + ν * q.1)

/-- The barrier `ε H` is `C^{2,1}` on the whole plane, with explicit partial derivatives. -/
lemma barrier_hasC21 (ε k s ν : ℝ) :
    HasC21 (fun q => ε * gaussBarrier k s ν q)
      (fun q => ε * (gaussBarrier k s ν q * (32 * k ^ 2 * q.2 ^ 2 + ν)))
      (fun q => ε * (gaussBarrier k s ν q * (2 * gaussBarrierRate k s q.1 * q.2)))
      (fun q => ε * (gaussBarrier k s ν q *
          (2 * gaussBarrierRate k s q.1 + 4 * gaussBarrierRate k s q.1 ^ 2 * q.2 ^ 2))) univ where
  hasDerivAt_t := by
    intro p _
    have h1 : HasDerivAt (fun t => gaussBarrierRate k s t * p.2 ^ 2 + ν * t)
        (32 * k ^ 2 * p.2 ^ 2 + ν) p.1 := by
      have := (((((hasDerivAt_id p.1).sub_const s).const_mul (32 * k ^ 2)).const_add k).mul_const
        (p.2 ^ 2)).add ((hasDerivAt_id p.1).const_mul ν)
      convert this using 1
      · funext t; simp [gaussBarrierRate]
      · ring
    exact (h1.exp.const_mul ε)
  hasDerivAt_x := by
    intro p _
    have h1 : HasDerivAt (fun y => gaussBarrierRate k s p.1 * y ^ 2 + ν * p.1)
        (2 * gaussBarrierRate k s p.1 * p.2) p.2 := by
      have := ((hasDerivAt_pow 2 p.2).const_mul (gaussBarrierRate k s p.1)).add_const (ν * p.1)
      convert this using 1; ring
    simp only [gaussBarrier]; exact h1.exp.const_mul ε
  hasDerivAt_xx := by
    intro p _
    have h1 : HasDerivAt (fun y => gaussBarrierRate k s p.1 * y ^ 2 + ν * p.1)
        (2 * gaussBarrierRate k s p.1 * p.2) p.2 := by
      have := ((hasDerivAt_pow 2 p.2).const_mul (gaussBarrierRate k s p.1)).add_const (ν * p.1)
      convert this using 1; ring
    have h2 := (hasDerivAt_id p.2).const_mul (2 * gaussBarrierRate k s p.1)
    have := (h1.exp.mul h2).const_mul ε
    simp only [gaussBarrier]
    exact this.congr_deriv (by simp only [id]; ring)
  continuousOn_t := by
    apply Continuous.continuousOn; unfold gaussBarrier gaussBarrierRate; fun_prop
  continuousOn_x := by
    apply Continuous.continuousOn; unfold gaussBarrier gaussBarrierRate; fun_prop
  continuousOn_xx := by
    apply Continuous.continuousOn; unfold gaussBarrier gaussBarrierRate; fun_prop

/-- `HasC21` restricts to smaller sets. -/
lemma HasC21.mono {w wt wx wxx : ℝ × ℝ → ℝ} {O O' : Set (ℝ × ℝ)}
    (h : HasC21 w wt wx wxx O) (hO : O' ⊆ O) : HasC21 w wt wx wxx O' where
  hasDerivAt_t p hp := h.hasDerivAt_t p (hO hp)
  hasDerivAt_x p hp := h.hasDerivAt_x p (hO hp)
  hasDerivAt_xx p hp := h.hasDerivAt_xx p (hO hp)
  continuousOn_t := h.continuousOn_t.mono hO
  continuousOn_x := h.continuousOn_x.mono hO
  continuousOn_xx := h.continuousOn_xx.mono hO

/-- The zero function is a generalized supersolution of any linear equation
`w_t - w_xx - b w_x - c w = 0` on an open set. -/
lemma zero_isGenSuper (b c : ℝ × ℝ → ℝ) {D : Set (ℝ × ℝ)} (hD : IsOpen D) :
    IsGenSuper b (fun p z => c p * z) 0 D := by
  refine ⟨continuousOn_const, fun p hp => ⟨D, hD, hp, subset_rfl, 0, 0, 0, 0, ?_, ?_, rfl, ?_⟩⟩
  · exact
      { hasDerivAt_t := fun q _ => hasDerivAt_const _ _
        hasDerivAt_x := fun q _ => hasDerivAt_const _ _
        hasDerivAt_xx := fun q _ => hasDerivAt_const _ _
        continuousOn_t := continuousOn_const
        continuousOn_x := continuousOn_const
        continuousOn_xx := continuousOn_const }
  · intro q _; exact le_rfl
  · simp [parabolicOp]

/-- The barrier inequality: with `0 ≤ a ≤ 2k` and `|β| ≤ B`,
`32k²x² + ν - 2a - 4a²x² - 2aβx ≥ 1` for `ν = 4k + B²/4 + 1`. -/
lemma barrier_ineq {k a x β B : ℝ} (ha0 : 0 ≤ a) (ha : a ≤ 2 * k) (hβ : |β| ≤ B) :
    1 ≤ 32 * k ^ 2 * x ^ 2 + (4 * k + B ^ 2 / 4 + 1) - (2 * a + 4 * a ^ 2 * x ^ 2)
      - β * (2 * a * x) := by
  have hβ2 : β ^ 2 ≤ B ^ 2 := by
    have := pow_le_pow_left₀ (abs_nonneg β) hβ 2
    simpa [sq_abs] using this
  have ha2 : a ^ 2 ≤ 4 * k ^ 2 := by nlinarith
  have h1 : 0 ≤ (32 * k ^ 2 - 8 * a ^ 2) * x ^ 2 := mul_nonneg (by linarith) (sq_nonneg x)
  nlinarith [sq_nonneg (2 * a * x - β / 2)]

/-- A pointwise inequality `u(t,x) ≤ 0` passes from times `t ∈ A` to a time in the closure
of `A`, by continuity of `u`. -/
lemma nonpos_of_mem_closure {u : ℝ × ℝ → ℝ} {S : Set (ℝ × ℝ)} {A : Set ℝ} {x t₀ : ℝ}
    (hu : ContinuousOn u S) (hA : ∀ t ∈ A, (t, x) ∈ S) (ht₀ : t₀ ∈ closure A)
    (ht₀S : (t₀, x) ∈ S) (h : ∀ t ∈ A, u (t, x) ≤ 0) : u (t₀, x) ≤ 0 := by
  have hc : ContinuousOn (fun t => u (t, x)) (insert t₀ A) := by
    refine hu.comp (Continuous.continuousOn (by fun_prop)) ?_
    intro t ht
    rcases ht with rfl | ht
    · exact ht₀S
    · exact hA t ht
  have hw : ContinuousWithinAt (fun t => u (t, x)) A t₀ :=
    (hc t₀ (mem_insert _ _)).mono (subset_insert _ _)
  exact hw.closure_le ht₀ continuousWithinAt_const h

/-- **One time step.** If `u ≤ 0` on `{s} × Ω̄` and on `[s, T) × ∂Ω`, then `u ≤ 0` on
`[s, s'] × Ω` whenever `0 ≤ s`, `s' < T` and `s' ≤ s + 1/(32k)`. -/
lemma step_nonpos {T k B C : ℝ} {Ω : Set ℝ} {b c u : ℝ × ℝ → ℝ} (hk : 0 < k)
    (hΩ : IsOpen Ω)
    (hB : ∀ p ∈ Icc 0 T ×ˢ closure Ω, |b p| ≤ B)
    (hC : ∀ p ∈ Icc 0 T ×ˢ closure Ω, c p ≤ C)
    (hu : ContinuousOn u (Icc 0 T ×ˢ closure Ω))
    (hsub : IsGenSub b (fun p z => c p * z) u (Ioo 0 T ×ˢ Ω))
    (hbd : ∀ t ∈ Ico 0 T, ∀ x ∈ frontier Ω, u (t, x) ≤ 0)
    (hdecay : ∀ ε > (0 : ℝ), ∀ R₀ : ℝ, ∃ R ≥ R₀, ∀ x ∈ Ω, |x| = R → ∀ t ∈ Icc 0 T,
        Real.exp (-k * R ^ 2) * u (t, x) ≤ ε)
    {s s' : ℝ} (hs : 0 ≤ s) (hs'T : s' < T) (hδ : s' ≤ s + 1 / (32 * k))
    (hinit : ∀ x ∈ closure Ω, u (s, x) ≤ 0) :
    ∀ t ∈ Icc s s', ∀ x ∈ Ω, u (t, x) ≤ 0 := by
  intro t ht x hx
  by_contra hneg
  push Not at hneg
  obtain ⟨lam, hlam⟩ : ∃ lam : ℝ, lam = max C 0 + 1 := ⟨_, rfl⟩
  obtain ⟨ν, hν⟩ : ∃ ν : ℝ, ν = 4 * k + B ^ 2 / 4 + 1 := ⟨_, rfl⟩
  have hlam0 : 0 < lam := by have := le_max_right C 0; linarith
  have hlamC : C < lam := by have := le_max_left C 0; linarith
  have hν0 : 0 ≤ ν := by have := sq_nonneg B; linarith
  have hHpos : ∀ q, 0 < gaussBarrier k s ν q := fun q => Real.exp_pos _
  obtain ⟨ε, hε⟩ : ∃ ε : ℝ, ε = Real.exp (-lam * t) * u (t, x) / (2 * gaussBarrier k s ν (t, x)) :=
    ⟨_, rfl⟩
  have hε0 : 0 < ε := by
    rw [hε]; exact div_pos (mul_pos (Real.exp_pos _) hneg) (by linarith [hHpos (t, x)])
  have hFtx : 0 < Real.exp (-lam * t) * u (t, x) - ε * gaussBarrier k s ν (t, x) := by
    have : ε * gaussBarrier k s ν (t, x) = Real.exp (-lam * t) * u (t, x) / 2 := by
      rw [hε]; field_simp [(hHpos (t, x)).ne']
    rw [this]; linarith [mul_pos (Real.exp_pos (-lam * t)) hneg]
  obtain ⟨R, hR, hRdec⟩ := hdecay (ε / 2) (by linarith) (|x| + 1)
  obtain ⟨K, hK⟩ : ∃ K : Set (ℝ × ℝ), K = Icc s s' ×ˢ (closure Ω ∩ Icc (-R) R) := ⟨_, rfl⟩
  have hKsub : K ⊆ Icc 0 T ×ˢ closure Ω := by
    rw [hK]
    rintro ⟨q1, q2⟩ ⟨⟨h1, h2⟩, h3, _⟩
    exact ⟨⟨hs.trans h1, h2.trans hs'T.le⟩, h3⟩
  have hKc : IsCompact K := by
    rw [hK]; exact isCompact_Icc.prod (isCompact_Icc.inter_left isClosed_closure)
  have htxK : (t, x) ∈ K := by
    rw [hK]; exact ⟨ht, subset_closure hx, abs_le.mp (by linarith)⟩
  obtain ⟨F, hF⟩ : ∃ F : ℝ × ℝ → ℝ,
      F = fun q => Real.exp (-lam * q.1) * u q - ε * gaussBarrier k s ν q := ⟨_, rfl⟩
  have hFc : ContinuousOn F K := by
    rw [hF]
    have hg : Continuous (fun q : ℝ × ℝ => ε *
        gaussBarrier k s ν q) := by unfold gaussBarrier gaussBarrierRate; fun_prop
    have he : Continuous (fun q : ℝ × ℝ => Real.exp (-lam * q.1)) := by fun_prop
    exact (he.continuousOn.mul (hu.mono hKsub)).sub hg.continuousOn
  obtain ⟨⟨pt, px⟩, hpK, hpmax⟩ := hKc.exists_isMaxOn ⟨_, htxK⟩ hFc
  have hFp : F (t, x) ≤ F (pt, px) := hpmax htxK
  have hpK' := hpK
  rw [hK] at hpK'
  obtain ⟨⟨hpt1, hpt2⟩, hpx1, hpx2⟩ := hpK'
  have hFp0 : 0 < Real.exp (-lam * pt) * u (pt, px) - ε * gaussBarrier k s ν (pt, px) := by
    have := lt_of_lt_of_le (by rw [hF]; exact hFtx) hFp
    rw [hF] at this; exact this
  have hεH : 0 < ε * gaussBarrier k s ν (pt, px) := mul_pos hε0 (hHpos _)
  have hup : 0 < u (pt, px) := by
    have h1 : 0 < Real.exp (-lam * pt) * u (pt, px) := by linarith
    exact (mul_pos_iff_of_pos_left (Real.exp_pos _)).mp h1
  have hpT : pt ∈ Ico 0 T := ⟨hs.trans hpt1, hpt2.trans_lt hs'T⟩
  have hpts : s < pt := by
    rcases eq_or_lt_of_le hpt1 with h | h
    · exfalso; have := hinit px hpx1; rw [h] at this; linarith
    · exact h
  have hpxΩ : px ∈ Ω := by
    by_contra h
    have hfr : px ∈ frontier Ω := by rw [hΩ.frontier_eq]; exact ⟨hpx1, h⟩
    have := hbd pt hpT px hfr
    linarith
  have hpxR : |px| < R := by
    refine lt_of_le_of_ne (abs_le.mpr hpx2) fun hR' => ?_
    have h1 := hRdec px hpxΩ hR' pt ⟨hpT.1, hpT.2.le⟩
    have h2 : u (pt, px) ≤ ε / 2 * Real.exp (k * R ^ 2) := by
      have he : Real.exp (k * R ^ 2) * Real.exp (-k * R ^ 2) = 1 := by
        rw [← Real.exp_add]; simp
      have := mul_le_mul_of_nonneg_left h1 (Real.exp_pos (k * R ^ 2)).le
      calc u (pt, px) = Real.exp (k * R ^ 2) * (Real.exp (-k * R ^ 2) * u (pt, px)) := by
            rw [← mul_assoc, he, one_mul]
        _ ≤ _ := by linarith
    have h3 : Real.exp (-lam * pt) * u (pt, px) ≤ u (pt, px) := by
      have : Real.exp (-lam * pt) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [hpT.1])
      nlinarith
    have h4 : Real.exp (k * R ^ 2) ≤ gaussBarrier k s ν (pt, px) := by
      unfold gaussBarrier gaussBarrierRate
      apply Real.exp_le_exp.mpr
      have : px ^ 2 = R ^ 2 := by rw [← sq_abs, hR']
      simp only [this]
      nlinarith [mul_nonneg (mul_nonneg (sq_nonneg k) (sub_nonneg.mpr hpt1)) (sq_nonneg R),
        mul_nonneg hν0 hpT.1]
    have : ε / 2 * Real.exp (k * R ^ 2) < ε * gaussBarrier k s ν (pt, px) := by
      nlinarith [Real.exp_pos (k * R ^ 2)]
    linarith
  have hpD : (pt, px) ∈ Ioo 0 T ×ˢ Ω := ⟨⟨hs.trans_lt hpts, hpt2.trans_lt hs'T⟩, hpxΩ⟩
  have hOo : IsOpen (Ioi s ×ˢ Ioo (-R) R) := isOpen_Ioi.prod isOpen_Ioo
  have hpO : (pt, px) ∈ Ioi s ×ˢ Ioo (-R) R := ⟨hpts, abs_lt.mp hpxR⟩
  have hΦ := HasC21.mono (barrier_hasC21 ε k s ν) (subset_univ (Ioi s ×ˢ Ioo (-R) R))
  have hmax : ∀ q ∈ (Ioo 0 T ×ˢ Ω) ∩ (Ioi s ×ˢ Ioo (-R) R), q.1 ≤ (pt, px).1 →
      Real.exp (-lam * q.1) * (u q - (0 : ℝ × ℝ → ℝ) q) - ε * gaussBarrier k s ν q ≤
        Real.exp (-lam * (pt, px).1) * (u (pt, px) - (0 : ℝ × ℝ → ℝ) (pt, px))
          - ε * gaussBarrier k s ν (pt, px) := by
    rintro ⟨q1, q2⟩ ⟨⟨_, hq2⟩, hq1, hqR⟩ hqp
    have hqK : (q1, q2) ∈ K := by
      rw [hK]; exact ⟨⟨le_of_lt hq1, hqp.trans hpt2⟩, subset_closure hq2, hqR.1.le, hqR.2.le⟩
    have : F (q1, q2) ≤ F (pt, px) := hpmax hqK
    rw [hF] at this
    simpa only [Pi.zero_apply, sub_zero] using this
  have key := touching_max lam hsub (zero_isGenSuper b c (isOpen_Ioo.prod hΩ)) hpD hOo hpO hΦ
    hmax
  have hpmem : (pt, px) ∈ Icc 0 T ×ˢ closure Ω := ⟨⟨hpT.1, hpT.2.le⟩, hpx1⟩
  have hb := hB _ hpmem
  have hc := hC _ hpmem
  have ha0 : 0 ≤ gaussBarrierRate k s pt := by
    unfold gaussBarrierRate; nlinarith [mul_nonneg (sq_nonneg k) (sub_nonneg.mpr hpt1)]
  have ha : gaussBarrierRate k s pt ≤ 2 * k := by
    have h1 : (pt - s) * (32 * k) ≤ 1 := by
      rw [← le_div_iff₀ (by positivity)]; linarith
    unfold gaussBarrierRate; nlinarith
  have hineq := barrier_ineq (x := px) ha0 ha hb
  rw [← hν] at hineq
  have h5 := mul_le_mul_of_nonneg_left hineq hεH.le
  have h6 : 0 < Real.exp (-lam * pt) * ((lam - c (pt, px)) * u (pt, px)) :=
    mul_pos (Real.exp_pos _) (mul_pos (by linarith) hup)
  simp only [Pi.zero_apply, mul_zero, sub_zero] at key
  linarith

/-- **Weak maximum principle** on unbounded domains (Lam–Lou Thm 6.2.1 in
dimension one), proved. -/
theorem weakMaxPrinciple_unbounded :
    ∀ (T k : ℝ) (Ω : Set ℝ) (b c u : ℝ × ℝ → ℝ),
      0 < T → 0 < k →
      IsOpen Ω → IsPreconnected Ω → ¬ Bornology.IsBounded Ω →
      ContinuousOn b (Icc 0 T ×ˢ closure Ω) →
      (∃ B : ℝ, ∀ p ∈ Icc 0 T ×ˢ closure Ω, |b p| ≤ B) →
      (∃ C : ℝ, ∀ p ∈ Icc 0 T ×ˢ closure Ω, c p ≤ C) →
      ContinuousOn u (Icc 0 T ×ˢ closure Ω) →
      IsGenSub b (fun p z => c p * z) u (Ioo 0 T ×ˢ Ω) →
      (∀ t ∈ Ioo 0 T, ∀ x ∈ frontier Ω, u (t, x) ≤ 0) →
      (∀ x ∈ Ω, u (0, x) ≤ 0) →
      (∀ ε > (0 : ℝ), ∀ R₀ : ℝ, ∃ R ≥ R₀, ∀ x ∈ Ω, |x| = R → ∀ t ∈ Icc 0 T,
        Real.exp (-k * R ^ 2) * u (t, x) ≤ ε) →
      ∀ t ∈ Icc 0 T, ∀ x ∈ Ω, u (t, x) ≤ 0 := by
  intro T k Ω b c u hT hk hΩ _ _ _ ⟨B, hB⟩ ⟨C, hC⟩ hu hsub hbdry hinit hdecay
  -- boundary data on `[0, T) × ∂Ω`, the time `0` by continuity
  have hbd : ∀ t ∈ Ico 0 T, ∀ x ∈ frontier Ω, u (t, x) ≤ 0 := by
    intro t ht x hx
    rcases eq_or_lt_of_le ht.1 with h | h
    · subst h
      have hxc : x ∈ closure Ω := frontier_subset_closure hx
      refine nonpos_of_mem_closure hu (A := Ioo 0 T) (fun t' ht' => ⟨Ioo_subset_Icc_self ht', hxc⟩)
        ?_ ⟨⟨le_rfl, hT.le⟩, hxc⟩ (fun t' ht' => hbdry t' ht' x hx)
      rw [closure_Ioo hT.ne]; exact ⟨le_rfl, hT.le⟩
    · exact hbdry t ⟨h, ht.2⟩ x hx
  have hcl : ∀ t ∈ Ico 0 T, ∀ x ∈ closure Ω, (∀ y ∈ Ω, u (t, y) ≤ 0) → u (t, x) ≤ 0 := by
    intro t ht x hx hΩt
    by_cases hxΩ : x ∈ Ω
    · exact hΩt x hxΩ
    · exact hbd t ht x (by rw [hΩ.frontier_eq]; exact ⟨hx, hxΩ⟩)
  -- time stepping by `δ = 1/(32k)`
  have hδ : 0 < 1 / (32 * k) := by positivity
  have hstep : ∀ n : ℕ, ∀ t ∈ Ico 0 T, t ≤ n * (1 / (32 * k)) → ∀ x ∈ closure Ω,
      u (t, x) ≤ 0 := by
    intro n
    induction n with
    | zero =>
      intro t ht htn x hx
      have ht0 : t = 0 := le_antisymm (by simpa using htn) ht.1
      subst ht0
      exact hcl 0 ht x hx hinit
    | succ n ih =>
      intro t ht htn x hx
      by_cases h : t ≤ n * (1 / (32 * k))
      · exact ih t ht h x hx
      push Not at h
      have hs0 : 0 ≤ (n : ℝ) * (1 / (32 * k)) := by positivity
      have hsT : (n : ℝ) * (1 / (32 * k)) ∈ Ico 0 T := ⟨hs0, h.trans ht.2⟩
      refine hcl t ht x hx ?_
      refine step_nonpos hk hΩ hB hC hu hsub hbd hdecay hs0 ht.2 ?_ (ih _ hsT le_rfl) t
        ⟨h.le, le_rfl⟩
      push_cast at htn; linarith
  intro t ht x hx
  have hlt : ∀ t' ∈ Ico 0 T, u (t', x) ≤ 0 := by
    intro t' ht'
    obtain ⟨n, hn⟩ := exists_nat_ge (t' / (1 / (32 * k)))
    exact hstep n t' ht' ((div_le_iff₀ hδ).mp hn) x (subset_closure hx)
  rcases eq_or_lt_of_le ht.2 with h | h
  · subst h
    refine nonpos_of_mem_closure hu (A := Ico 0 t)
      (fun t' ht' => ⟨Ico_subset_Icc_self ht', subset_closure hx⟩) ?_
      ⟨ht, subset_closure hx⟩ hlt
    rw [closure_Ico hT.ne]; exact ⟨hT.le, le_rfl⟩
  · exact hlt t ⟨ht.1, h⟩

end ReactionDiffusionLib.Comparison

end
