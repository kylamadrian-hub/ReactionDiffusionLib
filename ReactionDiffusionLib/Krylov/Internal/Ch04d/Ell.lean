/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.Krylov.Internal.Ch04d.Chain
public import ReactionDiffusionLib.Krylov.Internal.Ch04c.Thm438ii
public import ReactionDiffusionLib.Krylov.Ch01_Elliptic.MemW2p

/-!
# Krylov, Theorem 4.3.12(ii)

Krylov, GSM 96, Theorem 4.3.12(ii) (p. 111): "Assume that the coefficients of `L` are
independent of `t`, `u ∈ W^2_p`, and `Lu − λu ∈ 𝓛_q`. Then `u ∈ W^2_q`." Proof (p. 113): "In the
same way one proves (ii). Alternatively, one can use Exercise 13", which considers
`u(x)e^{−μt}`.

* `ae_eq_of_ell_eq`: if `u ∈ W^2_p`, `v ∈ W^2_q` have the same `Lu − λu`, and `r` is as in
  `ae_eq_of_heat_eq`, then `u = v`. The lifts `e^{−μt}u(x)`, `e^{−μt}v(x)` with `μ = λ/2` are in
  `W^{1,2}_p(ℝ^{d+1}_0)`, `W^{1,2}_q(ℝ^{d+1}_0)` and satisfy `LU + U_t − μU = e^{−μt}(Lu − λu)`;
  by `ae_eq_of_heat_eq` they coincide, and the factorisation of `L_r` norms gives `u = v`.
* `step_ell`, `part_ii`: as `step_par`, `part_i`, with the solution `v ∈ W^2_{s'}` of
  Theorem 4.3.8(ii).
-/

@[expose] public section

namespace ReactionDiffusionLib.Krylov.Ch04d

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
open ReactionDiffusionLib.Krylov.Ch04c

variable {d : ℕ} {κ : ℝ}

theorem ae_eq_liftT {T : WithBot ℝ} (ζ : ℝ → ℝ) {g₁ g₂ : (Fin d → ℝ) → ℂ}
    (h : g₁ =ᵐ[volume] g₂) :
    liftT ζ g₁ =ᵐ[volume.restrict (halfSpace d T)] liftT ζ g₂ := by
  rw [volume_restrict_halfSpace]
  filter_upwards [Measure.quasiMeasurePreserving_snd.ae_eq_comp h] with z hz
  simp only [Function.comp_apply] at hz
  simp [liftT, hz]

theorem heat_liftT (A : Matrix (Fin d) (Fin d) ℝ) {lam : ℝ} (u : (Fin d → ℝ) → ℂ)
    (uxx : Fin d → Fin d → (Fin d → ℝ) → ℂ) :
    (fun z => modelOp (fun _ => A) (fun i j => liftT (expW (lam / 2)) (uxx i j)) z +
      liftT (expW' (lam / 2)) u z - ((lam / 2 : ℝ) : ℂ) * liftT (expW (lam / 2)) u z) =
      liftT (expW (lam / 2)) (fun x => constOp A uxx x - (lam : ℂ) * u x) := by
  funext z
  rw [modelOp_liftT]
  simp only [liftT, expW, expW']
  push_cast
  ring

/-- **Solutions in `W^2_p` and `W^2_q` of the same elliptic equation coincide**, for exponents
close enough. -/
theorem ae_eq_of_ell_eq (hκ : 0 < κ ∧ κ < 1) {A : Matrix (Fin d) (Fin d) ℝ}
    (hA : IsCh4Coeff κ (fun _ => A)) {lam : ℝ} (hlam : 0 < lam) {p q r : ℝ≥0∞}
    (hr : 1 < r) (hrp : r ≤ p) (hrq : r ≤ q) (hpt : p ≠ ∞) (hqt : q ≠ ∞)
    (hθp : ((d : ℝ) + 1) * (1 / r.toReal - 1 / p.toReal) < 1)
    (hθq : ((d : ℝ) + 1) * (1 / r.toReal - 1 / q.toReal) < 1)
    {u : (Fin d → ℝ) → ℂ} {ux : Fin d → (Fin d → ℝ) → ℂ}
    {uxx : Fin d → Fin d → (Fin d → ℝ) → ℂ} (hu : IsW2pSobolev p u ux uxx)
    {v : (Fin d → ℝ) → ℂ} {vx : Fin d → (Fin d → ℝ) → ℂ}
    {vxx : Fin d → Fin d → (Fin d → ℝ) → ℂ} (hv : IsW2pSobolev q v vx vxx)
    (he : (fun x => constOp A uxx x - (lam : ℂ) * u x) =ᵐ[volume]
      fun x => constOp A vxx x - (lam : ℂ) * v x) :
    u =ᵐ[volume] v := by
  have hr0 : r ≠ 0 := (zero_lt_one.trans hr).ne'
  have hrt : r ≠ ∞ := ne_top_of_le_ne_top hpt hrp
  have hp0 : p ≠ 0 := (hr0.bot_lt.trans_le hrp).ne'
  have hq0 : q ≠ 0 := (hr0.bot_lt.trans_le hrq).ne'
  have hμ : 0 < lam / 2 := half_pos hlam
  have hU := isW12pSobolev_liftT hp0 hpt (isWeight_expW hμ hp0 hpt) hu
  have hV := isW12pSobolev_liftT hq0 hqt (isWeight_expW hμ hq0 hqt) hv
  have he' := ae_eq_liftT (T := ((0 : ℝ) : WithBot ℝ)) (expW (lam / 2)) he
  rw [← heat_liftT, ← heat_liftT] at he'
  have h := ae_eq_of_heat_eq hκ hA hμ hr hrp hrq hpt hqt hθp hθq hU hV he'
  have hm : AEStronglyMeasurable (u - v) volume :=
    hu.1.aestronglyMeasurable.sub hv.1.aestronglyMeasurable
  have h0 : eLpNorm (liftT (expW (lam / 2)) (u - v)) r
      (volume.restrict (halfSpace d ((0 : ℝ) : WithBot ℝ))) = 0 := by
    rw [eLpNorm_eq_zero_iff hr0]
    filter_upwards [h] with z hz
    simp only [liftT, Pi.sub_apply, Pi.zero_apply] at hz ⊢
    rw [mul_sub, hz, sub_self]
  rw [eLpNorm_liftT hr0 hrt _ (continuous_expW _) hm] at h0
  rcases mul_eq_zero.1 h0 with h1 | h1
  · exact absurd h1 (eLpNorm_expW_ne_zero hr0)
  · filter_upwards [(eLpNorm_eq_zero_iff hr0).1 h1] with x hx
    exact sub_eq_zero.1 hx

/-- One step of the chain, elliptic case. -/
theorem step_ell (hκ : 0 < κ ∧ κ < 1) {A : Matrix (Fin d) (Fin d) ℝ}
    (hA : IsCh4Coeff κ (fun _ => A)) {lam : ℝ} (hlam : 0 < lam) {f : (Fin d → ℝ) → ℂ}
    {s s' : ℝ≥0∞} (hs : 1 < s) (hst : s ≠ ∞) (hs' : 1 < s') (hs't : s' ≠ ∞)
    (hδ : ((d : ℝ) + 1) * |1 / s.toReal - 1 / s'.toReal| < 1) (hf : MemLp f s' volume)
    {u : (Fin d → ℝ) → ℂ}
    (h : ∃ ux uxx, IsW2pSobolev s u ux uxx ∧
      (fun x => constOp A uxx x - (lam : ℂ) * u x) =ᵐ[volume] f) :
    ∃ ux uxx, IsW2pSobolev s' u ux uxx ∧
      (fun x => constOp A uxx x - (lam : ℂ) * u x) =ᵐ[volume] f := by
  obtain ⟨ux, uxx, hu, huf⟩ := h
  have : Fact (1 ≤ s') := ⟨hs'.le⟩
  obtain ⟨v, vx, vxx, hv, hvf⟩ := solv_ell hκ hs' hs't hlam hA hf
  have he := huf.trans (EventuallyEq.symm hvf)
  have hd : (0 : ℝ) ≤ (d : ℝ) + 1 := by positivity
  have huv : u =ᵐ[volume] v := by
    rcases le_total s s' with h | h
    · refine ae_eq_of_ell_eq hκ hA hlam hs le_rfl h hst hs't (by simp) ?_ hu hv he
      exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (le_abs_self _) hd) hδ
    · refine ae_eq_of_ell_eq hκ hA hlam hs' h le_rfl hst hs't ?_ (by simp) hu hv he
      rw [abs_sub_comm] at hδ
      exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (le_abs_self _) hd) hδ
  refine ⟨vx, vxx, isW2pSobolev_congr_ae hv huv.symm (fun _ => EventuallyEq.rfl)
    (fun _ _ => EventuallyEq.rfl), ?_⟩
  filter_upwards [huv, hvf] with z h1 h2
  rw [h1]
  exact h2

/-- **Krylov, Theorem 4.3.12(ii).** -/
theorem part_ii (hκ : 0 < κ ∧ κ < 1) {p q : ℝ≥0∞} (hp : 1 < p) (hp' : p < ∞) (hq : 1 < q)
    (hq' : q < ∞) {lam : ℝ} (hlam : 0 < lam) (A : Matrix (Fin d) (Fin d) ℝ)
    (hA : IsCh4Coeff κ (fun _ => A)) (u : (Fin d → ℝ) → ℂ) (ux : Fin d → (Fin d → ℝ) → ℂ)
    (uxx : Fin d → Fin d → (Fin d → ℝ) → ℂ) (hu : IsW2pSobolev p u ux uxx)
    (hF : MemLp (fun x => constOp A uxx x - (lam : ℂ) * u x) q volume) :
    MemW2p q u := by
  set f := fun x => constOp A uxx x - (lam : ℂ) * u x
  have hfp : MemLp f p volume := by
    refine MemLp.sub ?_ (hu.1.const_mul _)
    unfold constOp
    exact memLp_finsetSum _ fun i _ => memLp_finsetSum _ fun j _ => (hu.2.2.1 i j).const_mul _
  have hd : (0 : ℝ) < (d : ℝ) + 1 := by positivity
  set P : ℝ≥0∞ → Prop := fun s => ∃ ux uxx, IsW2pSobolev s u ux uxx ∧
    (fun x => constOp A uxx x - (lam : ℂ) * u x) =ᵐ[volume] f
  have hp0 : p ≠ 0 := (zero_lt_one.trans hp).ne'
  have hq0 : q ≠ 0 := (zero_lt_one.trans hq).ne'
  have hstep : ∀ s s' : ℝ≥0∞, 1 < s → s ≠ ∞ → 1 < s' → s' ≠ ∞ →
      ((p ≤ s' ∧ s' ≤ q) ∨ (q ≤ s' ∧ s' ≤ p)) →
        |1 / s.toReal - 1 / s'.toReal| < 1 / ((d : ℝ) + 1) → P s → P s' := by
    intro s s' hs hst hs' hs't hb hδ hP
    have hf : MemLp f s' volume := by
      rcases hb with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact memLp_of_between hfp hF hp0 hq'.ne h1 h2
      · exact memLp_of_between hF hfp hq0 hp'.ne h1 h2
    exact step_ell hκ hA hlam hs hst hs' hs't ((lt_div_iff₀' hd).1 hδ) hf hP
  obtain ⟨ux', uxx', h, -⟩ := chain hp hp'.ne hq hq'.ne (one_div_pos.2 hd) hstep
    ⟨ux, uxx, hu, EventuallyEq.rfl⟩
  exact ⟨ux', uxx', h⟩

end ReactionDiffusionLib.Krylov.Ch04d

end
