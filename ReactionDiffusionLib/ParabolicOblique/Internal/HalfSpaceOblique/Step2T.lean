/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.ParabolicOblique.Internal.HalfSpaceOblique.Step2
public import ReactionDiffusionLib.ParabolicOblique.Internal.HalfSpaceOblique.OddExtT
public import ReactionDiffusionLib.ParabolicOblique.Internal.HalfSpaceOblique.TimeCut

/-!
# Step 2 of the oblique model on `ℝ^{d+2}_T`, `T > −∞`

Our own result (`oblique_step2_T_unif`): the bound `‖D_i D_ℓ u‖ ≤ (1 + ∑ |m^j|) 2N ‖res‖` in
`L_p(Q_T)`, `Q_T = {t > T, x^k > 0}`, for `R_ℓ`-invariant `u ∈ W^{1,2}_p(ℝ^{d+2}_T)` (constant
block-diagonal coefficients). As for `T = −∞` (`oblique_step2_bot_unif`), with `U_e`, `U_o` now the
solutions on `ℝ^{d+2}_T`; the identity `D_ℓ u = V` is proved in `Q ∩ {t > T + 2ε}` for every
`ε > 0` (`dir_eq_of_cut`) by applying the whole-time boundary lemmas to the functions cut off in
time (`isW12pSobolev_tcut`) and `ae_eq_zero_of_weak_eq_strip_T`.
-/

@[expose] public section

namespace ReactionDiffusionLib.ParabolicOblique.HalfSpaceOblique

open MeasureTheory Filter Topology Set ReactionDiffusionLib.Krylov
open ReactionDiffusionLib.ParabolicOblique.HalfSpaceNeumann
open scoped ENNReal NNReal

variable {d : ℕ}

theorem timeCut_eq_one {T ε t : ℝ} (hε : 0 < ε) (ht : T + 2 * ε < t) : timeCut T ε t = 1 :=
  timeCut_of_ge hε ht.le

theorem timeCut'_eq_zero {T ε t : ℝ} (hε : 0 < ε) (ht : T + 2 * ε < t) : timeCut' T ε t = 0 := by
  unfold timeCut'
  rw [deriv_cutη_eq_zero (Or.inr (by rw [lt_div_iff₀ hε]; linarith)), zero_mul]

theorem tcut_of_gt {T ε : ℝ} (hε : 0 < ε) {g : ℝ × (Fin d → ℝ) → ℂ} {z : ℝ × (Fin d → ℝ)}
    (hz : T + 2 * ε < z.1) : tcut T (timeCut T ε) g z = g z := by
  rw [tcut_of_mem (by linarith [hε]), timeCut_eq_one hε hz]; simp

theorem tcut'_of_gt {T ε : ℝ} (hε : 0 < ε) {g : ℝ × (Fin d → ℝ) → ℂ} {z : ℝ × (Fin d → ℝ)}
    (hz : T + 2 * ε < z.1) : tcut T (timeCut' T ε) g z = 0 := by
  rw [tcut_of_mem (by linarith [hε]), timeCut'_eq_zero hε hz]; simp

/-- Invariance survives the time cut-off, for maps preserving time. -/
theorem tcut_comp_ae {T : ℝ} (c : ℝ → ℝ) {g : ℝ × (Fin d → ℝ) → ℂ}
    {F : ℝ × (Fin d → ℝ) → ℝ × (Fin d → ℝ)} (hF : ∀ z, (F z).1 = z.1) {s : ℂ}
    (h : (fun z => g (F z)) =ᵐ[volume.restrict (halfSpace d (T : WithBot ℝ))] fun z => s * g z) :
    (fun z => tcut T c g (F z)) =ᵐ[volume] fun z => s * tcut T c g z := by
  filter_upwards [(ae_restrict_iff' (measurableSet_halfSpace_coe T)).1 h] with z hz
  by_cases hzT : T < z.1
  · rw [tcut_of_mem (show T < (F z).1 by rw [hF]; exact hzT), tcut_of_mem hzT, hF,
      hz (mem_halfSpace_coe.2 hzT)]
    ring
  · rw [tcut_of_not (show (F z).1 ≤ T by rw [hF]; exact not_lt.1 hzT),
      tcut_of_not (not_lt.1 hzT), mul_zero]

/-- The residual of the cut-off function equals the residual of the function above `T + 2ε`. -/
theorem resid_tcut_eq {T ε : ℝ} (hε : 0 < ε) (A : Matrix (Fin d) (Fin d) ℝ) (lam : ℝ)
    (u ut : ℝ × (Fin d → ℝ) → ℂ) (uxx : Fin d → Fin d → ℝ × (Fin d → ℝ) → ℂ)
    {x : ℝ × (Fin d → ℝ)} (hx : T + 2 * ε < x.1) :
    modelOp (fun _ => A) (fun i j => tcut T (timeCut T ε) (uxx i j)) x +
        (tcut T (timeCut T ε) ut + tcut T (timeCut' T ε) u) x -
        (lam : ℂ) * tcut T (timeCut T ε) u x =
      modelOp (fun _ => A) uxx x + ut x - (lam : ℂ) * u x := by
  simp only [modelOp, Pi.add_apply, tcut_of_gt hε hx, tcut'_of_gt hε hx, add_zero]

/-- **`D_ℓ u = V` above `T + 2ε`.** -/
theorem dir_eq_of_cut {κ : ℝ} (hκ : 0 < κ ∧ κ < 1) {p : ℝ≥0∞} (hp : 1 < p) (hp' : p < ⊤)
    (k : Fin (d + 1)) {m : Fin (d + 1) → ℝ} (hmk : m k = 0)
    {A : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ} (hA : IsCh4Coeff κ (fun _ => A))
    (hAb : ∀ j, j ≠ k → A k j = 0 ∧ A j k = 0) {lam : ℝ} (hlam : 0 < lam) (T : ℝ) {ε : ℝ}
    (hε : 0 < ε) {f : ℝ × (Fin (d + 1) → ℝ) → ℂ}
    {u ut : ℝ × (Fin (d + 1) → ℝ) → ℂ} {ux : Fin (d + 1) → ℝ × (Fin (d + 1) → ℝ) → ℂ}
    {uxx : Fin (d + 1) → Fin (d + 1) → ℝ × (Fin (d + 1) → ℝ) → ℂ}
    (hu : IsW12pSobolev p (halfSpace (d + 1) (T : WithBot ℝ)) u ut ux uxx)
    (hinv : (fun z => u (linX (obliqueRefl k (Pi.single k 1 + m)) z))
      =ᵐ[volume.restrict (halfSpace (d + 1) (T : WithBot ℝ))] u)
    (hres : ∀ᵐ z ∂volume.restrict (neumannCyl k (T : WithBot ℝ)),
      modelOp (fun _ => A) uxx z + ut z - (lam : ℂ) * u z = f z)
    {Ue Uet : ℝ × (Fin (d + 1) → ℝ) → ℂ} {Uex : Fin (d + 1) → ℝ × (Fin (d + 1) → ℝ) → ℂ}
    {Uexx : Fin (d + 1) → Fin (d + 1) → ℝ × (Fin (d + 1) → ℝ) → ℂ}
    (hUe : IsW12pSobolev p (halfSpace (d + 1) (T : WithBot ℝ)) Ue Uet Uex Uexx)
    (heven : (fun z => Ue (reflZ k z)) =ᵐ[volume.restrict (halfSpace (d + 1) (T : WithBot ℝ))] Ue)
    (hUeQ : ∀ᵐ z ∂volume.restrict (neumannCyl k (T : WithBot ℝ)),
      modelOp (fun _ => A) Uexx z + Uet z - (lam : ℂ) * Ue z = f z)
    {Uo Uot : ℝ × (Fin (d + 1) → ℝ) → ℂ} {Uox : Fin (d + 1) → ℝ × (Fin (d + 1) → ℝ) → ℂ}
    {Uoxx : Fin (d + 1) → Fin (d + 1) → ℝ × (Fin (d + 1) → ℝ) → ℂ}
    (hUo : IsW12pSobolev p (halfSpace (d + 1) (T : WithBot ℝ)) Uo Uot Uox Uoxx)
    (hodd : (fun z => Uo (reflZ k z)) =ᵐ[volume.restrict (halfSpace (d + 1) (T : WithBot ℝ))] -Uo)
    (hUoQ : ∀ᵐ z ∂volume.restrict (neumannCyl k (T : WithBot ℝ)),
      modelOp (fun _ => A) Uoxx z + Uot z - (lam : ℂ) * Uo z = f z) :
    (fun x => ∑ j, (((Pi.single k (1 : ℝ) + m : Fin (d + 1) → ℝ) j : ℝ) : ℂ) * ux j x)
      =ᵐ[volume.restrict
      ({x | 0 < x.2 k} ∩ halfSpace (d + 1) ((T + 2 * ε : ℝ) : WithBot ℝ))]
      fun x => ∑ j, (((Pi.single k (1 : ℝ) : Fin (d + 1) → ℝ) j : ℝ) : ℂ) * Uex j x +
        ∑ j, ((m j : ℝ) : ℂ) * Uox j x := by
  set ℓ : Fin (d + 1) → ℝ := Pi.single k 1 + m with hℓdef
  set Q : Set (ℝ × (Fin (d + 1) → ℝ)) := {x | 0 < x.2 k} with hQdef
  have hQm : MeasurableSet Q :=
    measurableSet_lt measurable_const ((measurable_pi_apply k).comp measurable_snd)
  set Q' := Q ∩ halfSpace (d + 1) ((T + 2 * ε : ℝ) : WithBot ℝ)
  have hQ'm : MeasurableSet Q' := hQm.inter (measurableSet_halfSpace_coe _)
  have hQ'T : Q' ⊆ neumannCyl k (T : WithBot ℝ) := fun x hx =>
    ⟨mem_halfSpace_coe.2 (by have := mem_halfSpace_coe.1 hx.2; linarith), hx.1⟩
  have hgt : ∀ x ∈ Q', T + 2 * ε < x.1 := fun x hx => mem_halfSpace_coe.1 hx.2
  -- the cut-off functions
  have hu' := isW12pSobolev_tcut hε hu
  have hUe' := isW12pSobolev_tcut hε hUe
  have hUo' := isW12pSobolev_tcut hε hUo
  have hinv' : (fun z => tcut T (timeCut T ε) u (linX (obliqueRefl k ℓ) z)) =ᵐ[volume]
      tcut T (timeCut T ε) u := by
    have h := tcut_comp_ae (timeCut T ε) (g := u) (F := linX (obliqueRefl k ℓ)) (fun z => rfl)
      (s := 1)
      (hinv.mono fun z hz => by simp only at hz ⊢; rw [hz, one_mul])
    exact h.mono fun z hz => by simp only at hz ⊢; rw [hz, one_mul]
  have heven' : (fun z => tcut T (timeCut T ε) Ue (linX (obliqueRefl k (Pi.single k 1)) z))
      =ᵐ[volume] tcut T (timeCut T ε) Ue := by
    have h := tcut_comp_ae (timeCut T ε) (g := Ue) (F := reflZ k) (fun z => rfl) (s := 1)
      (heven.mono fun z hz => by simp only at hz ⊢; rw [hz, one_mul])
    refine h.mono fun z hz => ?_
    simp only at hz
    simp only [linX_obliqueRefl_single]
    rw [hz, one_mul]
  have hodd' : (fun z => tcut T (timeCut T ε) Uo (linX (obliqueRefl k (Pi.single k 1)) z))
      =ᵐ[volume] -tcut T (timeCut T ε) Uo := by
    have h := tcut_comp_ae (timeCut T ε) (g := Uo) (F := reflZ k) (fun z => rfl) (s := -1)
      (hodd.mono fun z hz => by simp only at hz ⊢; rw [hz]; simp)
    refine h.mono fun z hz => ?_
    simp only at hz
    simp only [linX_obliqueRefl_single, Pi.neg_apply]
    rw [hz]; ring
  set e : Fin (d + 1) → ℂ := fun j => ((Pi.single k (1 : ℝ) : Fin (d + 1) → ℝ) j : ℂ)
  set mc : Fin (d + 1) → ℂ := fun j => (m j : ℂ)
  set lc : Fin (d + 1) → ℂ := fun j => (ℓ j : ℂ)
  have hlc : ∀ j, lc j = e j + mc j := fun j => by simp [lc, e, mc, ℓ]
  set g1 : ℝ × (Fin (d + 1) → ℝ) → ℂ := fun x => ∑ j, lc j * tcut T (timeCut T ε) (ux j) x
  set g2 : ℝ × (Fin (d + 1) → ℝ) → ℂ := fun x => ∑ j, e j * tcut T (timeCut T ε) (Uex j) x
  set g3 : ℝ × (Fin (d + 1) → ℝ) → ℂ := fun x => ∑ j, mc j * tcut T (timeCut T ε) (Uox j) x
  set Z : ℝ × (Fin (d + 1) → ℝ) → ℂ := fun x => g1 x - (g2 x + g3 x)
  have hmemU : ∀ {w wt : ℝ × (Fin (d + 1) → ℝ) → ℂ}
      {wx : Fin (d + 1) → ℝ × (Fin (d + 1) → ℝ) → ℂ}
      {wxx : Fin (d + 1) → Fin (d + 1) → ℝ × (Fin (d + 1) → ℝ) → ℂ},
      IsW12pSobolev p univ w wt wx wxx → ∀ c : Fin (d + 1) → ℂ,
      MemLp (fun x => ∑ j, c j * wx j x) p volume := fun hw c => by
    have := memLp_finsetSum Finset.univ fun j _ => (hw.2.2.1 j).const_mul (c j)
    rwa [Measure.restrict_univ] at this
  have hg1 := hmemU hu' lc
  have hg2 := hmemU hUe' e
  have hg3 := hmemU hUo' mc
  -- residual identities on `Q'`
  have hr : ∀ {w wt : ℝ × (Fin (d + 1) → ℝ) → ℂ}
      {wxx : Fin (d + 1) → Fin (d + 1) → ℝ × (Fin (d + 1) → ℝ) → ℂ},
      (∀ᵐ z ∂volume.restrict (neumannCyl k (T : WithBot ℝ)),
        modelOp (fun _ => A) wxx z + wt z - (lam : ℂ) * w z = f z) →
      ∀ᵐ z ∂volume.restrict Q',
        modelOp (fun _ => A) (fun i j => tcut T (timeCut T ε) (wxx i j)) z +
          (tcut T (timeCut T ε) wt + tcut T (timeCut' T ε) w) z -
          (lam : ℂ) * tcut T (timeCut T ε) w z = f z := fun {w wt wxx} h => by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hQ'T h, ae_restrict_mem hQ'm]
      with z h1 h2
    rw [resid_tcut_eq hε A lam w wt wxx (hgt z h2), h1]
  -- (h1)
  have h1 : ∀ ψ : ℝ × (Fin (d + 1) → ℝ) → ℝ, IsTestR ψ → tsupport ψ ⊆ Q →
      tsupport ψ ⊆ halfSpace (d + 1) ((T + 2 * ε : ℝ) : WithBot ℝ) →
      ∫ x in Q, Z x * (adjOp A lam ψ x : ℂ) = 0 := fun ψ hψ hψQ hψH => by
    have hψQ' : tsupport ψ ⊆ Q' := fun x hx => ⟨hψQ hx, hψH hx⟩
    have hA' := IsTestR.adjOp hψ A lam
    have hint : ∀ {g : ℝ × (Fin (d + 1) → ℝ) → ℂ}, MemLp g p volume →
        Integrable (fun x => g x * (adjOp A lam ψ x : ℂ)) volume := fun hg => by
      have := integrable_mul_test (Ω := univ) hp.le (by rwa [Measure.restrict_univ])
        hA'.continuous hA'.2
      rwa [Measure.restrict_univ] at this
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
      have : adjOp A lam ψ x = 0 := by
        by_contra h; exact hx (hψQ (support_adjOp_subset A lam ψ h))
      simp [this]]
    have e1 := integral_dir_mul_adjOp hp.le hu' A lam hQ'm (hr hres) lc hψ hψQ'
    have e2 := integral_dir_mul_adjOp hp.le hUe' A lam hQ'm (hr hUeQ) e hψ hψQ'
    have e3 := integral_dir_mul_adjOp hp.le hUo' A lam hQ'm (hr hUoQ) mc hψ hψQ'
    have i1 : Integrable (fun x => g1 x * (adjOp A lam ψ x : ℂ)) volume := hint hg1
    have i2 : Integrable (fun x => g2 x * (adjOp A lam ψ x : ℂ)) volume := hint hg2
    have i3 : Integrable (fun x => g3 x * (adjOp A lam ψ x : ℂ)) volume := hint hg3
    have i23 : Integrable (fun x => g2 x * (adjOp A lam ψ x : ℂ) +
        g3 x * (adjOp A lam ψ x : ℂ)) volume := i2.add i3
    have hc : ∫ x, Z x * (adjOp A lam ψ x : ℂ) = ∫ x, (g1 x * (adjOp A lam ψ x : ℂ) -
        (g2 x * (adjOp A lam ψ x : ℂ) + g3 x * (adjOp A lam ψ x : ℂ))) :=
      integral_congr_ae (Eventually.of_forall fun x => by simp only [Z]; ring)
    rw [hc, integral_sub i1 i23, integral_add i2 i3, e1, e2, e3]
    have hs : ∑ j, lc j * (∫ x, f x * (dX ψ j x : ℂ)) =
        (∑ j, e j * (∫ x, f x * (dX ψ j x : ℂ))) + ∑ j, mc j * (∫ x, f x * (dX ψ j x : ℂ)) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ => by rw [hlc j]; ring
    rw [hs]
    ring
  -- (h2)
  have hg1Q := hg1.restrict Q
  have hg2Q := hg2.restrict Q
  have hg3Q := hg3.restrict Q
  have h2 : ∀ K : Set (ℝ × (Fin (d + 1) → ℝ)), IsCompact K →
      Tendsto (fun δ : ℝ => δ⁻¹ * ∫ x in Q ∩ (K ∩ {x | x.2 k ≤ 2 * δ}), ‖Z x‖)
        (𝓝[>] 0) (𝓝 0) := fun K hK => by
    have hℓk : ℓ k ≠ 0 := by simp [ℓ, hmk]
    have t1 := tendsto_strip_dir_of_invariant k hp.le hℓk hu' hinv' K hK
    have t2 := tendsto_strip_dir_of_invariant k hp.le (ℓ := Pi.single k 1) (by simp) hUe'
      heven' K hK
    have t3 := tendsto_strip_tan_of_odd k hp.le hmk hUo' hodd' K hK
    have t23 := tendsto_strip_add hp.le k hg2Q hg3Q K hK t2 t3 1 1
    simp only [one_mul] at t23
    have t := tendsto_strip_add hp.le k hg1Q (g₂ := fun x => g2 x + g3 x) (hg2Q.add hg3Q) K hK
      t1 t23 1 (-1)
    refine t.congr fun δ => ?_
    congr 2
    funext x
    simp only [Z, one_mul, neg_one_mul, ← sub_eq_add_neg]
    rfl
  have hz0 := ae_eq_zero_of_weak_eq_strip_T hκ hp hp' k hA hAb hlam (T + 2 * ε)
    (hg1Q.sub (hg2Q.add hg3Q)) h1 h2
  filter_upwards [hz0, ae_restrict_mem hQ'm] with x hx hxQ
  have hx' := hgt x hxQ
  simp only [Pi.sub_apply, Pi.add_apply, tcut_of_gt hε hx', Pi.zero_apply, sub_eq_zero] at hx
  exact hx

/-- **Step 2 on `ℝ^{d+2}_T`**, `T ∈ ℝ`, constant `(1 + ∑ |m^j|) 2N`, `N` independent of `m`,
`A`, `λ`, `T`. -/
theorem oblique_step2_T_unif {κ : ℝ} (hκ : 0 < κ ∧ κ < 1) {p : ℝ≥0∞} (hp : 1 < p)
    (hp' : p < ∞) (k : Fin (d + 1)) :
    ∃ N : ℝ≥0, ∀ m : Fin (d + 1) → ℝ, m k = 0 → ∀ A : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ,
      IsCh4Coeff κ (fun _ => A) → (∀ j, j ≠ k → A k j = 0) → ∀ lam : ℝ, 0 < lam → ∀ T : ℝ,
      ∀ u ut ux uxx, IsW12pSobolev p (halfSpace (d + 1) (T : WithBot ℝ)) u ut ux uxx →
      (fun z => u (linX (obliqueRefl k (Pi.single k 1 + m)) z)) =ᵐ[volume.restrict
        (halfSpace (d + 1) (T : WithBot ℝ))] u →
      ∀ i, eLpNorm (obliqueVFun k m uxx i) p (volume.restrict (neumannCyl k (T : WithBot ℝ))) ≤
        (1 + ∑ j, ‖(m j : ℂ)‖ₑ) * (2 * N) *
          eLpNorm (fun z => modelOp (fun _ => A) uxx z + ut z - (lam : ℂ) * u z) p
            (volume.restrict (neumannCyl k (T : WithBot ℝ))) := by
  obtain ⟨N, hN⟩ := (krylov_thm_4_3_8 (d + 1) hκ hp hp').1
  refine ⟨N, fun m hmk A hA hAk lam hlam T u ut ux uxx hu hinv i => ?_⟩
  set Q := neumannCyl k (T : WithBot ℝ)
  set H := halfSpace (d + 1) (T : WithBot ℝ)
  have hQH : Q ⊆ H := neumannCyl_subset k _
  have hQo : IsOpen Q := isOpen_neumannCyl k _
  have hak : ∀ t j, j ≠ k → (fun _ : ℝ => A) t k j = 0 := fun _ j hj => hAk j hj
  have hAb : ∀ j, j ≠ k → A k j = 0 ∧ A j k = 0 := fun j hj =>
    ⟨hAk j hj, by have := hA.2.1 0 j k; simp only at this; rw [this]; exact hAk j hj⟩
  obtain ⟨hex, hest⟩ := hN (fun _ => A) hA lam hlam (T : WithBot ℝ)
  have hNeu := halfSpaceNeumann_of_krylov hp hp' k hN (fun _ => A) hA hak lam hlam (T : WithBot ℝ)
  set f : ℝ × (Fin (d + 1) → ℝ) → ℂ :=
    fun z => modelOp (fun _ => A) uxx z + ut z - (lam : ℂ) * u z with hfdef
  have hfH : MemLp f p (volume.restrict H) :=
    ((memLp_modelOp_const A hu.2.2.2.1).add hu.2.1).sub (hu.1.const_mul _)
  have hf : MemLp f p (volume.restrict Q) := hfH.mono_measure (Measure.restrict_mono hQH le_rfl)
  obtain ⟨Ue, Uet, Uex, Uexx, hUe, heven, hUeQ, -⟩ := hNeu.1 f hf
  have hestE := hNeu.2 Ue Uet Uex Uexx hUe heven
  obtain ⟨Uo, Uot, Uox, Uoxx, hUo, hodd, hUoQ, hestO⟩ :=
    exists_odd_solution hp k hA hak hex hest hf
  set e : Fin (d + 1) → ℂ := fun j => ((Pi.single k (1 : ℝ) : Fin (d + 1) → ℝ) j : ℂ)
  set mc : Fin (d + 1) → ℂ := fun j => (m j : ℂ)
  set lc : Fin (d + 1) → ℂ := fun j => (((Pi.single k (1 : ℝ) + m : Fin (d + 1) → ℝ) j : ℝ) : ℂ)
  have hlc : ∀ j, lc j = e j + mc j := fun j => by simp [lc, e, mc]
  -- `D_ℓ u = V` in `Q`
  have hdir : (fun x => ∑ j, lc j * ux j x) =ᵐ[volume.restrict Q]
      fun x => ∑ j, e j * Uex j x + ∑ j, mc j * Uox j x := by
    have hcut := fun (j : ℕ) => dir_eq_of_cut hκ hp hp' k hmk hA hAb hlam T
      (ε := 1 / ((j : ℝ) + 1)) (by positivity) hu hinv (Eventually.of_forall fun _ => rfl)
      hUe heven hUeQ hUo hodd hUoQ
    have hU : Q ⊆ ⋃ j : ℕ, ({x : ℝ × (Fin (d + 1) → ℝ) | 0 < x.2 k} ∩
        halfSpace (d + 1) ((T + 2 * (1 / ((j : ℝ) + 1)) : ℝ) : WithBot ℝ)) := by
      intro x hx
      have hxT : T < x.1 := mem_halfSpace_coe.1 hx.1
      obtain ⟨j, hj⟩ := exists_nat_gt (2 / (x.1 - T))
      refine mem_iUnion.2 ⟨j, hx.2, mem_halfSpace_coe.2 ?_⟩
      have h0 : 0 < x.1 - T := by linarith
      have : 2 * (1 / ((j : ℝ) + 1)) < x.1 - T := by
        rw [mul_one_div, div_lt_iff₀ (by positivity)]
        rw [div_lt_iff₀ h0] at hj
        nlinarith
      linarith
    exact ae_restrict_of_ae_restrict_of_subset hU ((ae_restrict_iUnion_iff _ _).2 hcut)
  have hD := ae_eq_dir_uxx₃ hp.le hQo (isW12pSobolev_mono hu hQH)
    (isW12pSobolev_mono hUe hQH) (isW12pSobolev_mono hUo hQH) lc e mc hdir i
  -- the norm bound
  have hV : obliqueVFun k m uxx i =ᵐ[volume.restrict Q]
      fun x => Uexx k i x + ∑ j, mc j * Uoxx j i x := by
    filter_upwards [hD] with x hx
    have h1' : obliqueVFun k m uxx i x = ∑ j, lc j * uxx j i x := by
      simp only [obliqueVFun, obliqueV, hlc, add_mul, Finset.sum_add_distrib]
      rw [sum_single_mul k (fun j => uxx j i x)]
    rw [h1', hx, sum_single_mul k (fun j => Uexx j i x)]
  set F := eLpNorm f p (volume.restrict Q)
  have hE : eLpNorm (hessNorm Uexx) p (volume.restrict Q) ≤ N * F := by
    refine (le_add_right (le_add_left le_rfl)).trans (hestE.trans (le_of_eq ?_))
    rw [eLpNorm_congr_ae hUeQ]
  have hQHm : volume.restrict Q ≤ volume.restrict H := Measure.restrict_mono hQH le_rfl
  have hO : ∀ j, eLpNorm (Uoxx j i) p (volume.restrict Q) ≤ 2 * N * F := fun j => by
    refine (eLpNorm_mono_real ((hUo.2.2.2.1 j i).mono_measure hQHm).aestronglyMeasurable
      fun x => norm_le_hessNorm Uoxx x j i).trans ?_
    exact (eLpNorm_mono_measure _ hQHm).trans hestO
  have hEk : eLpNorm (Uexx k i) p (volume.restrict Q) ≤ N * F :=
    (eLpNorm_mono_real ((hUe.2.2.2.1 k i).mono_measure hQHm).aestronglyMeasurable
      fun x => norm_le_hessNorm Uexx x k i).trans hE
  calc eLpNorm (obliqueVFun k m uxx i) p (volume.restrict Q)
      = eLpNorm (fun x => Uexx k i x + ∑ j, mc j * Uoxx j i x) p (volume.restrict Q) :=
        eLpNorm_congr_ae hV
    _ ≤ eLpNorm (Uexx k i) p (volume.restrict Q) +
          eLpNorm (fun x => ∑ j, mc j * Uoxx j i x) p (volume.restrict Q) :=
        eLpNorm_add_le hp.le
    _ ≤ N * F + ∑ j, ‖mc j‖ₑ * (2 * N * F) := by
        gcongr
        refine (eLpNorm_sum_const_mul_le hp.le Finset.univ mc (fun j => Uoxx j i)).trans ?_
        exact Finset.sum_le_sum fun j _ => by gcongr; exact hO j
    _ ≤ (1 + ∑ j, ‖(m j : ℂ)‖ₑ) * (2 * N) * F := by
        rw [← Finset.sum_mul]
        have h2N : N * F ≤ 2 * N * F := by
          gcongr; exact le_mul_of_one_le_left zero_le one_le_two
        calc N * F + (∑ j, ‖mc j‖ₑ) * (2 * N * F)
            ≤ 2 * N * F + (∑ j, ‖mc j‖ₑ) * (2 * N * F) := by gcongr
          _ = (1 + ∑ j, ‖(m j : ℂ)‖ₑ) * (2 * N) * F := by simp only [mc]; ring

end ReactionDiffusionLib.ParabolicOblique.HalfSpaceOblique

end
