/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.LamLou.Internal.Ch02Sys2.NeuSys
public import ReactionDiffusionLib.LamLou.Ch02.IsCompetitionNeumannSolution
public import ReactionDiffusionLib.LamLou.Ch01.ParabolicOp
import ReactionDiffusionLib.LamLou.Internal.Ch04Harnack.Slice
import ReactionDiffusionLib.LamLou.Internal.Ch02Sys2.LogLower

/-!
# Classical solutions of (2.35) are solutions of the source class (internal)

Lam–Lou §2.3. The statements of Theorems 2.3.1–2.3.2 quantify over classical
solutions `IsCompetitionNeumannSolution Ω τ d₁ d₂ m u v` (continuous on `Ω̄ × [0, ∞)`, `C^{2,1}`
in `Ω × (0, ∞)`, classical Neumann condition). On every interval `[s, T]` with `s > 0` they are
solutions of the source class used for the period map:

* `isSrcSol_of_classical`: a `C^{2,1}` solution of `τ' w_t − D Δw = C w` in `Ω × (0, ∞)`,
  continuous on `Ω̄ × [0, ∞)`, with the classical Neumann condition, is a source-class solution
  on `[s, T]` of `w_t − (D/τ') Δw = (C/τ') w` for any Neumann representatives `p, p⁰` (strong
  form on `Q' ⋐ Ω × (s, T)` by `Ch04Harnack.isParabolicStrongSolution_of_classical`; the two
  gradients of the sub- and supersolution parts agree by continuity);
* `NeuSys.sol_of_classical`: for the standing data `P : NeuSys hN Ω ![d₁/τ, d₂]`, the pair
  `(u, v)` solves the competition system with `σ = (1/τ, 1)` on `[s, T]`.

## Main statements

* `ReactionDiffusionLib.LamLou.Internal.Ch02Sys2.isSrcSol_of_classical`
* `ReactionDiffusionLib.LamLou.Internal.Ch02Sys2.NeuSys.sol_of_classical`
-/

@[expose] public section

noncomputable section

namespace ReactionDiffusionLib.LamLou.Internal.Ch02Sys2

open MeasureTheory Set Filter Topology TauCeti TauCeti.PDE
open ReactionDiffusionLib.LamLou.Internal.Ch02Evol ReactionDiffusionLib.LamLou.Internal.Ch03Per
open ReactionDiffusionLib.LamLou.Internal.Ch02Param ReactionDiffusionLib.LamLou.Internal.Ch02Sys

variable {N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin N))}

/-- **A classical Neumann solution is a source-class solution on `[s, T]`, `s > 0`.** See the
module docstring. -/
theorem isSrcSol_of_classical {τ' D : ℝ} (hτ : 0 < τ')
    {C w : EuclideanSpace ℝ (Fin N) × ℝ → ℝ}
    {pt : EuclideanSpace ℝ (Fin N) × ℝ → EuclideanSpace ℝ (Fin N)}
    {p0t : EuclideanSpace ℝ (Fin N) × ℝ → ℝ}
    (hpt : ∀ X ∈ frontier Ω ×ˢ (univ : Set ℝ), pt X = -inwardUnitNormal Ω X.1 ∧ p0t X = 0)
    (hc : ContinuousOn w (closure Ω ×ˢ Ici 0)) (hw : IsC21On (Ω ×ˢ Ioi 0) w)
    (heq : ∀ X ∈ Ω ×ˢ Ioi (0 : ℝ), τ' * deriv (fun s => w (X.1, s)) X.2 -
      nonDivergenceOp (fun _ => D • (1 : Matrix (Fin N) (Fin N) ℝ)) (fun _ => 0) (fun _ => 0)
        (fun y => w (y, X.2)) X.1 = C X * w X)
    (hsub : IsParabolicClassicalBoundarySubsolution Ω (Ioi 0) (Ioi 0)
      (fun X => -inwardUnitNormal Ω X.1) 0 0 w)
    (hsup : IsParabolicClassicalBoundarySupersolution Ω (Ioi 0) (Ioi 0)
      (fun X => -inwardUnitNormal Ω X.1) 0 0 w)
    {s T : ℝ} (hs : 0 < s) :
    IsSrcSol Ω (constA N (D / τ')) 0 pt (fun _ => 0) p0t s T (fun X => C X / τ' * w X) w := by
  have hIcc : Icc s T ⊆ Ici 0 := fun t ht => le_trans hs.le ht.1
  have hIoc : Ioc s T ⊆ Ioi 0 := fun t ht => lt_of_lt_of_le hs ht.1.le
  refine ⟨hc.mono (prod_mono subset_rfl hIcc), fun Q' h1 h2 h3 => ?_, ?_⟩
  · have hQV : closure Q' ⊆ Ω ×ˢ Ioi 0 :=
      h3.trans (prod_mono subset_rfl fun t ht => hs.trans ht.1)
    have h := Ch04Harnack.isParabolicStrongSolution_of_classical (A := constA N (D / τ'))
      (B := 0) (C := fun X => C X / τ') hw (fun X _ i j => by
        simp only [constA_apply, Matrix.smul_apply, smul_eq_mul]
        rw [Matrix.one_apply, Matrix.one_apply]
        by_cases hij : i = j
        · subst hij; rfl
        · simp [hij, Ne.symm hij]) (fun X hX => ?_) ((N : ℝ) + 1) h1 h2 hQV
    · have h' := strongSol_zero_c h
      convert h' using 1
      funext X
      ring
    · have e := heq X hX
      rw [nonDivergenceOp_apply] at e
      rw [parabolicOp, nonDivergenceOp_apply]
      simp only [constA_apply, Matrix.smul_apply, smul_eq_mul, Pi.zero_apply, map_zero,
        zero_mul, add_zero] at e ⊢
      have key : ∀ (H : Fin N → Fin N → ℝ),
          ∑ i, ∑ j, D / τ' * (1 : Matrix (Fin N) (Fin N) ℝ) i j * H i j =
            (∑ i, ∑ j, D * (1 : Matrix (Fin N) (Fin N) ℝ) i j * H i j) / τ' := by
        intro H
        rw [Finset.sum_div]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_div]
        refine Finset.sum_congr rfl fun j _ => ?_
        ring
      rw [key]
      field_simp
      linarith
  · obtain ⟨-, Du, hDc, hDd, hb1⟩ := hsub
    obtain ⟨-, Du', hDc', hDd', hb2⟩ := hsup
    have hDD : EqOn Du Du' (closure Ω ×ˢ Ioi 0) :=
      EqOn.of_subset_closure (fun X hX => (hDd X hX).unique (hDd' X hX)) hDc hDc'
        (prod_mono subset_closure subset_rfl)
        (by rw [closure_prod_eq]; exact prod_mono subset_rfl subset_closure)
    refine ⟨Du, hDc.mono (prod_mono subset_rfl hIoc), fun X hX => hDd X ⟨hX.1, hIoc hX.2⟩,
      fun X hX => ?_⟩
    obtain ⟨e1, e2⟩ := hpt X ⟨hX.1, mem_univ _⟩
    rw [e1, e2, zero_mul, add_zero]
    have a1 := hb1 X ⟨hX.1, hIoc hX.2⟩
    have a2 := hb2 X ⟨hX.1, hIoc hX.2⟩
    rw [← hDD ⟨frontier_subset_closure hX.1, hIoc hX.2⟩] at a2
    simp only [Pi.zero_apply, zero_mul, add_zero] at a1 a2
    linarith

namespace NeuSys

variable {hN : 0 < N}

/-- **The bridge from classical solutions of (2.35).** See the module docstring. -/
theorem sol_of_classical {τ d₁ d₂ : ℝ} (P : NeuSys hN Ω ![d₁ / τ, d₂]) (hτ : 0 < τ)
    {m u v : EuclideanSpace ℝ (Fin N) × ℝ → ℝ}
    (huv : LamLou.IsCompetitionNeumannSolution Ω τ d₁ d₂ m u v) {s T : ℝ} (hs : 0 < s) :
    P.Sol ![1 / τ, 1] m s T ![u, v] := by
  obtain ⟨hu, hv, hu2, hv2, heq, hsu, hSu, hsv, hSv⟩ := huv
  intro k
  obtain rfl | rfl : k = 0 ∨ k = 1 := by fin_cases k <;> simp
  · have h := isSrcSol_of_classical hτ (C := fun X => m X - u X - v X) (D := d₁)
      (fun X hX => P.heq 0 X hX) hu hu2 (fun X hX => (heq X hX).1.trans (mul_comm _ _))
      hsu hSu hs (T := T)
    refine h.congr_src fun X _ => ?_
    simp only [compSrc, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    ring
  · have h := isSrcSol_of_classical one_pos (C := fun X => m X - u X - v X)
      (D := d₂) (fun X hX => P.heq 1 X hX) hv hv2
      (fun X hX => by rw [one_mul]; exact (heq X hX).2.trans (mul_comm _ _)) hsv hSv hs (T := T)
    rw [div_one] at h
    refine h.congr_src fun X _ => ?_
    simp only [compSrc, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    ring

end NeuSys

end ReactionDiffusionLib.LamLou.Internal.Ch02Sys2

end
