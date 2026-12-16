/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.Krylov.Internal.Ch02.Thm2_2_8
public import PaperLib.Analysis.EllipticPDE.DirichletHolderSpace

/-!
# Krylov, Theorem 2.2.12 (p. 56): solvability, `k = 0`

N. V. Krylov, *Lectures on Elliptic and Parabolic Equations in Sobolev Spaces*, GSM 96,
Chapter 2, §2, p. 56:

"**12. Theorem.** Let `λ > 0` and let `L` be the operator from Section 1, `k ≥ 0`,
`f ∈ W^{0,k}_2(ℝ^{d+1}_T)`. Then there exists a unique solution `u ∈ W^{1,k+2}_2(ℝ^{d+1}_T)` of
equation (1.1). Furthermore, for any `u ∈ W^{1,k+2}_2(ℝ^{d+1}_T)` and `λ ≥ 0` we have
`‖u_t‖_{W^{0,k}_2} + ‖u_xx‖_{W^{0,k}_2} + λ‖u‖_{W^{0,k}_2}`
`≤ N(d, κ, k) ‖u_t + Lu − λu‖_{W^{0,k}_2}`."

Proof: "If `L = Δ`, the first assertion is part of Lemma 11. For arbitrary `L` it only remains
to use the method of continuity and to consider the family of operators `τL + (1 − τ)Δ`,
`τ ∈ [0, 1]`." Here `L = Δ` is Theorem 2.2.8 (`krylov_thm_2_2_8_core`), the method of continuity is
PaperLib's `TauCeti.PDE.method_of_continuity` on the Banach space `W12Sub`, and the uniform
estimate is `exists_norm_le_opL` for `τ a + (1 − τ) δ`, which satisfies the conditions of §2.1
with `min κ 1`. The case `k = 0` is proved.
-/

@[expose] public section

namespace ReactionDiffusionLib.Krylov

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

variable {d : ℕ} {T : WithBot ℝ}

/-- The homotopy `(1 − τ)(∂_t + Δ − λ) + τ(∂_t + L − λ) = ∂_t + L_τ − λ`. -/
theorem homotopy_opX {κ : ℝ} (hκ : 0 < κ) {a : ℝ → Matrix (Fin d) (Fin d) ℝ}
    (ha : IsCh4Coeff κ a) (lam : ℝ) {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1) (x : W12Sub d T) :
    (((1 - τ) • opX (T := T) isCh4Coeff_one (by norm_num) lam + τ • opX ha hκ lam :
      W12Sub d T →L[ℝ] L2T d T) x) =
      opX (isCh4Coeff_coeffHom ha hκ hτ) (lt_min hκ one_pos) lam x := by
  refine Lp.ext ?_
  simp only [add_apply, smul_apply, opX,
    ContinuousLinearMap.comp_apply, Submodule.subtypeL_apply]
  filter_upwards [Lp.coeFn_add ((1 - τ) • opL (T := T) isCh4Coeff_one (by norm_num) lam x.1)
      (τ • opL (T := T) ha hκ lam x.1),
    Lp.coeFn_smul (1 - τ) (opL (T := T) isCh4Coeff_one (by norm_num) lam x.1),
    Lp.coeFn_smul τ (opL (T := T) ha hκ lam x.1),
    coeFn_opL (T := T) isCh4Coeff_one (by norm_num) lam x.1, coeFn_opL (T := T) ha hκ lam x.1,
    coeFn_opL (T := T) (isCh4Coeff_coeffHom ha hκ hτ) (lt_min hκ one_pos) lam x.1]
    with z h1 h2 h3 h4 h5 h6
  rw [h1, Pi.add_apply, h2, h3, Pi.smul_apply, Pi.smul_apply, h4, h5, h6]
  simp only [heatExpr, modelOp_one, modelOp_coeffHom, Complex.real_smul]
  push_cast
  ring

/-- **Solvability by the method of continuity**: `∂_t + L − λ` maps `W12Sub` onto
`L_2(ℝ^{d+1}_T)`, `λ > 0`. -/
theorem surjective_opX {κ : ℝ} (hκ : 0 < κ) {a : ℝ → Matrix (Fin d) (Fin d) ℝ}
    (ha : IsCh4Coeff κ a) {lam : ℝ} (hlam : 0 < lam) :
    Function.Surjective (opX (T := T) ha hκ lam) := by
  have := completeSpace_W12Sub (d := d) (T := T)
  obtain ⟨C0, hC0, hb0⟩ := exists_norm_le_opL (d := d) (T := T)
    (by norm_num : (0 : ℝ) < 1 / 2) hlam
  have hsurj₀ := surjective_of_bound_of_denseRange _ hC0 (hb0 _ isCh4Coeff_one)
    (denseRange_opX_heat hlam)
  obtain ⟨C, hC, hb⟩ := exists_norm_le_opL (d := d) (T := T) (lt_min hκ one_pos) hlam
  refine TauCeti.PDE.method_of_continuity _ _ hC (fun τ hτ x => ?_) hsurj₀
  rw [homotopy_opX hκ ha lam hτ x]
  exact hb _ (isCh4Coeff_coeffHom ha hκ hτ) x

/-- **Krylov, Theorem 2.2.12 (p. 56), solvability and uniqueness, `k = 0`.** Let `κ > 0`, let
`a` be a coefficient as in §2.1 (measurable in `t`, symmetric, `κ`-elliptic), `λ > 0`,
`T ∈ [−∞, ∞)` and `f ∈ L_2(ℝ^{d+1}_T)`. Then there is `u ∈ W^{1,2}_2(ℝ^{d+1}_T)` (with Sobolev
derivatives `u_t, u_x, u_xx`) such that `u_t + a^{ij}(t) u_{x^i x^j} − λu = f` a.e. in
`ℝ^{d+1}_T`, and any two such `u` coincide a.e. -/
theorem krylov_thm_2_2_12_solvability (d : ℕ) {κ : ℝ} (hκ : 0 < κ)
    {a : ℝ → Matrix (Fin d) (Fin d) ℝ} (ha : IsCh4Coeff κ a) {lam : ℝ} (hlam : 0 < lam)
    (T : WithBot ℝ) {f : ℝ × (Fin d → ℝ) → ℂ} (hf : MemLp f 2 (volume.restrict (halfSpace d T))) :
    (∃ (u ut : ℝ × (Fin d → ℝ) → ℂ) (ux : Fin d → ℝ × (Fin d → ℝ) → ℂ)
        (uxx : Fin d → Fin d → ℝ × (Fin d → ℝ) → ℂ),
        IsW12pSobolev 2 (halfSpace d T) u ut ux uxx ∧
        (fun z => ut z + modelOp a uxx z - (lam : ℂ) * u z) =ᵐ[volume.restrict (halfSpace d T)]
          f) ∧
    ∀ (u ut u' ut' : ℝ × (Fin d → ℝ) → ℂ) (ux ux' : Fin d → ℝ × (Fin d → ℝ) → ℂ)
      (uxx uxx' : Fin d → Fin d → ℝ × (Fin d → ℝ) → ℂ),
      IsW12pSobolev 2 (halfSpace d T) u ut ux uxx →
      IsW12pSobolev 2 (halfSpace d T) u' ut' ux' uxx' →
      (fun z => ut z + modelOp a uxx z - (lam : ℂ) * u z) =ᵐ[volume.restrict (halfSpace d T)] f →
      (fun z => ut' z + modelOp a uxx' z - (lam : ℂ) * u' z)
        =ᵐ[volume.restrict (halfSpace d T)] f →
      u =ᵐ[volume.restrict (halfSpace d T)] u' := by
  refine ⟨?_, fun u ut u' ut' ux ux' uxx uxx' hu hu' h1 h2 =>
    ae_eq_of_solutions hκ ha hlam hu hu' h1 h2⟩
  obtain ⟨⟨x, hx⟩, hxf⟩ := surjective_opX (T := T) hκ ha hlam (hf.toLp f)
  refine ⟨_, _, _, _, hx, ?_⟩
  have h := coeFn_opL (T := T) ha hκ lam x
  simp only [opX, ContinuousLinearMap.comp_apply, Submodule.subtypeL_apply] at hxf
  rw [hxf] at h
  filter_upwards [h, hf.coeFn_toLp] with z h1 h2
  rw [← h2, h1]
  rfl

/-- **Krylov, Theorem 2.2.12 (p. 56), `k = 0`**: unique solvability for `λ > 0` and the
estimate (10) for `λ ≥ 0`, with `N = N(d, κ)`. -/
theorem krylov_thm_2_2_12_k0 (d : ℕ) {κ : ℝ} (hκ : 0 < κ) :
    (∀ a : ℝ → Matrix (Fin d) (Fin d) ℝ, IsCh4Coeff κ a → ∀ lam : ℝ, 0 < lam →
      ∀ (T : WithBot ℝ) (f : ℝ × (Fin d → ℝ) → ℂ), MemLp f 2 (volume.restrict (halfSpace d T)) →
      (∃ (u ut : ℝ × (Fin d → ℝ) → ℂ) (ux : Fin d → ℝ × (Fin d → ℝ) → ℂ)
          (uxx : Fin d → Fin d → ℝ × (Fin d → ℝ) → ℂ),
          IsW12pSobolev 2 (halfSpace d T) u ut ux uxx ∧
          (fun z => ut z + modelOp a uxx z - (lam : ℂ) * u z)
            =ᵐ[volume.restrict (halfSpace d T)] f) ∧
      ∀ (u ut u' ut' : ℝ × (Fin d → ℝ) → ℂ) (ux ux' : Fin d → ℝ × (Fin d → ℝ) → ℂ)
        (uxx uxx' : Fin d → Fin d → ℝ × (Fin d → ℝ) → ℂ),
        IsW12pSobolev 2 (halfSpace d T) u ut ux uxx →
        IsW12pSobolev 2 (halfSpace d T) u' ut' ux' uxx' →
        (fun z => ut z + modelOp a uxx z - (lam : ℂ) * u z)
          =ᵐ[volume.restrict (halfSpace d T)] f →
        (fun z => ut' z + modelOp a uxx' z - (lam : ℂ) * u' z)
          =ᵐ[volume.restrict (halfSpace d T)] f →
        u =ᵐ[volume.restrict (halfSpace d T)] u') ∧
    ∃ N : ℝ≥0, ∀ a : ℝ → Matrix (Fin d) (Fin d) ℝ, IsCh4Coeff κ a → ∀ lam : ℝ, 0 ≤ lam →
      ∀ (T : WithBot ℝ) (u ut : ℝ × (Fin d → ℝ) → ℂ) (ux : Fin d → ℝ × (Fin d → ℝ) → ℂ)
        (uxx : Fin d → Fin d → ℝ × (Fin d → ℝ) → ℂ),
        IsW12pSobolev 2 (halfSpace d T) u ut ux uxx →
        eLpNorm ut 2 (volume.restrict (halfSpace d T)) +
            eLpNorm (hessNorm uxx) 2 (volume.restrict (halfSpace d T)) +
            ENNReal.ofReal lam * eLpNorm u 2 (volume.restrict (halfSpace d T)) ≤
          (N : ℝ≥0∞) * eLpNorm (fun z => ut z + modelOp a uxx z - (lam : ℂ) * u z) 2
            (volume.restrict (halfSpace d T)) :=
  ⟨fun _ ha _ hlam T _ hf => krylov_thm_2_2_12_solvability d hκ ha hlam T hf,
    krylov_thm_2_2_12_estimate d hκ⟩

end ReactionDiffusionLib.Krylov

end

