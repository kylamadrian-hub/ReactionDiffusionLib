/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import Mathlib.Analysis.ODE.Gronwall

/-!
# Gronwall's inequality with derivatives in the open interval only

Mathlib's `norm_le_gronwallBound_of_norm_deriv_right_le` needs right derivatives on `[a, b)`.
For the eigenfunctions of the drift problem on `(0, L)` the derivatives are known in the open
interval only, with continuity up to the ends; this file passes to the limit at the left end:
if `‖Y'‖ ≤ K ‖Y‖ + ε` in `(0, L)` and `Y` is continuous on `[0, L]`, then
`‖Y t‖ ≤ ‖Y 0‖ e^{KL} + (ε/K)(e^{KL} − 1)` on `[0, L]`.

## Main statements

* `ReactionDiffusionLib.LamLou.Internal.ParamDependence.norm_le_of_norm_deriv_le_Ioo`
-/

public section

namespace ReactionDiffusionLib.LamLou.Internal.ParamDependence

open Filter Set Topology

/-- **Gronwall on `[0, L]` with derivatives in `(0, L)`.** -/
theorem norm_le_of_norm_deriv_le_Ioo {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {L K ε : ℝ} (hK : 0 < K) (hε : 0 ≤ ε) {Y Y' : ℝ → E} (hc : ContinuousOn Y (Icc 0 L))
    (hd : ∀ t ∈ Ioo 0 L, HasDerivAt Y (Y' t) t)
    (hb : ∀ t ∈ Ioo 0 L, ‖Y' t‖ ≤ K * ‖Y t‖ + ε) :
    ∀ t ∈ Icc 0 L, ‖Y t‖ ≤ ‖Y 0‖ * Real.exp (K * L) + ε / K * (Real.exp (K * L) - 1) := by
  set R := ‖Y 0‖ * Real.exp (K * L) + ε / K * (Real.exp (K * L) - 1)
  -- the bound in the open interval
  have hopen : ∀ t ∈ Ioo 0 L, ‖Y t‖ ≤ R := by
    intro t ht
    have hL : 0 ≤ L := (ht.1.trans ht.2).le
    have hs : ∀ s ∈ Ioo 0 t, ‖Y t‖ ≤ ‖Y s‖ * Real.exp (K * L) +
        ε / K * (Real.exp (K * L) - 1) := by
      intro s hs
      have hg := norm_le_gronwallBound_of_norm_deriv_right_le (a := s) (b := t) (δ := ‖Y s‖)
        (f' := Y') (hc.mono (Icc_subset_Icc hs.1.le ht.2.le))
        (fun x hx => (hd x ⟨hs.1.trans_le hx.1, hx.2.trans ht.2⟩).hasDerivWithinAt) le_rfl
        (fun x hx => hb x ⟨hs.1.trans_le hx.1, hx.2.trans ht.2⟩) t ⟨hs.2.le, le_rfl⟩
      rw [gronwallBound_of_K_ne_0 hK.ne'] at hg
      have hmono : Real.exp (K * (t - s)) ≤ Real.exp (K * L) :=
        Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (by linarith [hs.1, ht.2]) hK.le)
      refine hg.trans ?_
      have h1 : ‖Y s‖ * Real.exp (K * (t - s)) ≤ ‖Y s‖ * Real.exp (K * L) :=
        mul_le_mul_of_nonneg_left hmono (norm_nonneg _)
      have h2 : ε / K * (Real.exp (K * (t - s)) - 1) ≤ ε / K * (Real.exp (K * L) - 1) :=
        mul_le_mul_of_nonneg_left (by linarith) (div_nonneg hε hK.le)
      linarith
    -- let `s → 0+`
    have : NeBot (𝓝[Ioo 0 t] (0 : ℝ)) := left_nhdsWithin_Ioo_neBot ht.1
    have hY : Tendsto Y (𝓝[Ioo 0 t] 0) (𝓝 (Y 0)) :=
      ((hc 0 ⟨le_rfl, hL⟩).tendsto).mono_left
        (nhdsWithin_mono _ fun s hs => ⟨hs.1.le, (hs.2.trans ht.2).le⟩)
    have hlim : Tendsto (fun s => ‖Y s‖ * Real.exp (K * L) + ε / K * (Real.exp (K * L) - 1))
        (𝓝[Ioo 0 t] 0) (𝓝 R) :=
      ((continuous_norm.tendsto _).comp hY).mul_const _ |>.add_const _
    exact ge_of_tendsto hlim (eventually_nhdsWithin_of_forall hs)
  intro t ht
  rcases eq_or_lt_of_le ht.1 with h0 | h0
  · subst h0
    have h1 : 1 ≤ Real.exp (K * L) := Real.one_le_exp (mul_nonneg hK.le ht.2)
    have h2 : 0 ≤ ε / K * (Real.exp (K * L) - 1) :=
      mul_nonneg (div_nonneg hε hK.le) (by linarith)
    have h3 : ‖Y 0‖ ≤ ‖Y 0‖ * Real.exp (K * L) := le_mul_of_one_le_right (norm_nonneg _) h1
    linarith
  · have hL : 0 < L := h0.trans_le ht.2
    have : NeBot (𝓝[Ioo 0 L] t) := by
      rw [← mem_closure_iff_nhdsWithin_neBot, closure_Ioo hL.ne]
      exact ht
    have hY : Tendsto Y (𝓝[Ioo 0 L] t) (𝓝 (Y t)) :=
      ((hc t ht).tendsto).mono_left (nhdsWithin_mono _ Ioo_subset_Icc_self)
    exact le_of_tendsto ((continuous_norm.tendsto _).comp hY)
      (eventually_nhdsWithin_of_forall hopen)

end ReactionDiffusionLib.LamLou.Internal.ParamDependence

end
