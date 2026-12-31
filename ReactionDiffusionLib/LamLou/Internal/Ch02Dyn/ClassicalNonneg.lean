/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.LamLou.Internal.Ch02Sys2.Bridge
import ReactionDiffusionLib.LamLou.Internal.Ch02Sys.CompStrong
import ReactionDiffusionLib.LamLou.Internal.Ch02Sys.CompPeriod

/-!
# Classical solutions of (2.35): nonnegativity and time shifts (internal)

Lam–Lou §2.3. Classical solutions
(`IsCompetitionNeumannSolution`) are in the source class only on `[s, T]`, `s > 0`
(`NeuSys.sol_of_classical`); they are merely continuous at `t = 0`.

* `NeuSys.sol_shift_real`: shift of a solution on `[τ', τ' + T]` to `[0, T]` (any real `τ'`;
  the coefficient `m` is shifted with it);
* `NeuSys.nonneg_of_classical`: nonnegative data at `t = 0` give nonnegative solutions on
  `Ω̄ × [0, ∞)`. Proof: if `f = u_k` had `f(x, t) = g < 0`, choose `s > 0` so small that
  `f(·, s) ≥ −η` with `η = (−g/2) e^{−κ t}` (uniform continuity on `Ω̄ × [0, t]`); then
  `e^{−κ r} f` solves an equation with zero-order coefficient `c − κ ≤ 0`, and the comparison
  `IsSrcSol.ge_of_lin` with the constant `−η` gives `f(x, t) ≥ g/2`.

## Main statements

* `ReactionDiffusionLib.LamLou.Internal.Ch02Sys2.NeuSys.sol_shift_real`
* `ReactionDiffusionLib.LamLou.Internal.Ch02Sys2.NeuSys.nonneg_of_classical`
-/

@[expose] public section

noncomputable section

namespace ReactionDiffusionLib.LamLou.Internal.Ch02Sys2

open MeasureTheory Set Filter Topology TauCeti TauCeti.PDE
open ReactionDiffusionLib.LamLou.Internal.Ch02Evol ReactionDiffusionLib.LamLou.Internal.Ch03Per
open ReactionDiffusionLib.LamLou.Internal.Ch02Param ReactionDiffusionLib.LamLou.Internal.Ch02Eig
open ReactionDiffusionLib.LamLou.Internal.Ch02Sys

variable {N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin N))} {hN : 0 < N}

namespace NeuSys

/-- **Real time shifts** (the coefficient `m` moves with the solution). -/
theorem sol_shift_real {d : Fin 2 → ℝ} (P : NeuSys hN Ω d) {σ : Fin 2 → ℝ}
    {m : EuclideanSpace ℝ (Fin N) × ℝ → ℝ} {τ' T : ℝ}
    {u : Fin 2 → EuclideanSpace ℝ (Fin N) × ℝ → ℝ} (hu : P.Sol σ m τ' (τ' + T) u) :
    P.Sol σ (fun X => m (X + ((0 : EuclideanSpace ℝ (Fin N)), τ'))) 0 T
      (fun i X => u i (X + ((0 : EuclideanSpace ℝ (Fin N)), τ'))) := by
  have hpb : ∀ i, ∀ X ∈ frontier Ω ×ˢ (univ : Set ℝ),
      ptOf (P.β i) (X + ((0 : EuclideanSpace ℝ (Fin N)), τ')) = ptOf (P.β i) X ∧
      p0Of (P.γ i) (X + ((0 : EuclideanSpace ℝ (Fin N)), τ')) = p0Of (P.γ i) X := by
    intro i X hX
    have hX' : X + ((0 : EuclideanSpace ℝ (Fin N)), τ') ∈ frontier Ω ×ˢ (univ : Set ℝ) :=
      ⟨by simpa using hX.1, mem_univ _⟩
    obtain ⟨e1, e2⟩ := P.heq i X hX
    obtain ⟨e1', e2'⟩ := P.heq i _ hX'
    refine ⟨by rw [e1, e1']; simp, by rw [e2, e2']⟩
  exact IsCompSol.shift (fun _ _ _ => ⟨rfl, rfl⟩) hpb hu

/-- `r ↦ e^{−κ r}` and its derivative. -/
theorem hasDerivAt_exp_neg_mul (κ r : ℝ) :
    HasDerivAt (fun r => Real.exp (-κ * r)) (-κ * Real.exp (-κ * r)) r := by
  have h := ((hasDerivAt_id r).const_mul (-κ)).exp
  simp only [id, mul_one] at h
  convert h using 1
  ring

/-- **Nonnegativity of classical solutions.** See the module docstring. -/
theorem nonneg_of_classical {τ d₁ d₂ : ℝ} (P : NeuSys hN Ω ![d₁ / τ, d₂]) (hτ : 0 < τ)
    {m u v : EuclideanSpace ℝ (Fin N) × ℝ → ℝ} (hm : ContinuousOn m (closure Ω ×ˢ univ))
    (huv : LamLou.IsCompetitionNeumannSolution Ω τ d₁ d₂ m u v)
    (h0 : ∀ x ∈ closure Ω, 0 ≤ u (x, 0) ∧ 0 ≤ v (x, 0)) :
    ∀ k, ∀ X ∈ closure Ω ×ˢ Ici 0, 0 ≤ (![u, v] : Fin 2 → _ → ℝ) k X := by
  intro k X hX
  set f := (![u, v] : Fin 2 → EuclideanSpace ℝ (Fin N) × ℝ → ℝ) k with hfdef
  have hcont : ∀ l, ContinuousOn ((![u, v] : Fin 2 → EuclideanSpace ℝ (Fin N) × ℝ → ℝ) l)
      (closure Ω ×ˢ Ici 0) := fun l => by
    fin_cases l
    · exact huv.1
    · exact huv.2.1
  have hf0 : ∀ x ∈ closure Ω, 0 ≤ f (x, 0) := fun x hx => by
    fin_cases k
    · exact (h0 x hx).1
    · exact (h0 x hx).2
  obtain ⟨x, t⟩ := X
  obtain ⟨hx, ht⟩ := hX
  rw [mem_Ici] at ht
  by_contra hneg
  rw [not_le] at hneg
  set g := f (x, t) with hg
  rcases ht.eq_or_lt with h | htpos
  · subst h; exact absurd (hf0 x hx) (not_le.2 hneg)
  -- bounds on `Ω̄ × [0, t]`
  have hK : IsCompact (closure Ω ×ˢ Icc (0 : ℝ) t) := P.isCompact_closure.prod isCompact_Icc
  have hsubK : closure Ω ×ˢ Icc (0 : ℝ) t ⊆ closure Ω ×ˢ Ici 0 :=
    prod_mono subset_rfl Icc_subset_Ici_self
  obtain ⟨Bu, hBu⟩ := hK.exists_bound_of_continuousOn ((hcont 0).mono hsubK)
  obtain ⟨Bv, hBv⟩ := hK.exists_bound_of_continuousOn ((hcont 1).mono hsubK)
  obtain ⟨Bm, hBm⟩ := hK.exists_bound_of_continuousOn
    (hm.mono (prod_mono subset_rfl (subset_univ _)))
  set σ : Fin 2 → ℝ := ![1 / τ, 1] with hσdef
  set κ := |σ k| * (|Bm| + |Bu| + |Bv|) + 1 with hκdef
  have hκ : 0 < κ := by positivity
  -- uniform continuity
  have huc := (Metric.uniformContinuousOn_iff.1
    (hK.uniformContinuousOn_of_continuous ((hcont k).mono hsubK)))
  set η := -g / 2 * Real.exp (-κ * t) with hηdef
  have hη : 0 < η := mul_pos (by linarith) (Real.exp_pos _)
  obtain ⟨δ, hδ, hδf⟩ := huc η hη
  set s := min (δ / 2) (t / 2) with hsdef
  have hs : 0 < s := lt_min (by linarith) (by linarith)
  have hst : s < t := lt_of_le_of_lt (min_le_right _ _) (by linarith)
  have hfs : ∀ y ∈ closure Ω, -η ≤ f (y, s) := fun y hy => by
    have hd : dist (y, s) (y, (0 : ℝ)) < δ := by
      rw [Prod.dist_eq, dist_self, Real.dist_eq, sub_zero, abs_of_pos hs]
      exact max_lt hδ (lt_of_le_of_lt (min_le_left _ _) (by linarith))
    have h1 := hδf (y, s) ⟨hy, hs.le, hst.le⟩ (y, 0) ⟨hy, le_rfl, ht⟩ hd
    rw [Real.dist_eq] at h1
    linarith [(abs_lt.1 h1).1, hf0 y hy]
  -- the rescaled solution on `[s, t]`
  have hS := P.sol_of_classical hτ huv (s := s) (T := t) hs k
  have hdiff : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun r : ℝ => Real.exp (-κ * r)) := by
    fun_prop
  have hW := Ch02Sys.IsSrcSol.timeMul hdiff hS
  have hder : ∀ r, deriv (fun r : ℝ => Real.exp (-κ * r)) r = -κ * Real.exp (-κ * r) :=
    fun r => (hasDerivAt_exp_neg_mul κ r).deriv
  have hge := IsSrcSol.ge_of_lin (P.hyp k) hW
    (κ := fun X => σ k * (m X - u X - v X) - κ) (M := 2 * κ)
    (r := -η * Real.exp (-κ * s)) (fun X hX => ?_) (fun X hX => ?_)
    (by have := Real.exp_pos (-κ * s); nlinarith) (fun y hy => ?_)
  · have h1 := hge x hx t ⟨hst.le, le_rfl⟩
    have h2 : Real.exp (-κ * s) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith)
    have h3 : -η ≤ -η * Real.exp (-κ * s) := by nlinarith
    have h4 : -η ≤ Real.exp (-κ * t) * g := h3.trans h1
    have h5 : Real.exp (-κ * t) * (g / 2) ≤ Real.exp (-κ * t) * g := by
      rw [hηdef] at h4; linarith
    have h6 := le_of_mul_le_mul_left h5 (Real.exp_pos _)
    linarith
  · have hX' : X ∈ closure Ω ×ˢ Icc 0 t :=
      ⟨subset_closure hX.1, hs.le.trans hX.2.1.le, hX.2.2.le⟩
    have h1 := hBu X hX'
    have h2 := hBv X hX'
    have h3 := hBm X hX'
    rw [Real.norm_eq_abs] at h1 h2 h3
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at h1 h2
    have habs : |m X - u X - v X| ≤ |Bm| + |Bu| + |Bv| := by
      have e1 := abs_sub (m X - u X) (v X)
      have e2 := abs_sub (m X) (u X)
      linarith [h1.trans (le_abs_self Bu), h2.trans (le_abs_self Bv), h3.trans (le_abs_self Bm)]
    have hσk : |σ k * (m X - u X - v X)| ≤ κ - 1 := by
      rw [abs_mul, hκdef]
      have := mul_le_mul_of_nonneg_left habs (abs_nonneg (σ k))
      linarith
    have := abs_le.1 hσk
    rw [abs_le]
    constructor <;> linarith
  · have hX' : X ∈ closure Ω ×ˢ Icc 0 t :=
      ⟨subset_closure hX.1, hs.le.trans hX.2.1.le, hX.2.2.le⟩
    have h1 := hBu X hX'
    have h2 := hBv X hX'
    have h3 := hBm X hX'
    rw [Real.norm_eq_abs] at h1 h2 h3
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at h1 h2
    rw [hder X.2]
    have habs : |m X - u X - v X| ≤ |Bm| + |Bu| + |Bv| := by
      have e1 := abs_sub (m X - u X) (v X)
      have e2 := abs_sub (m X) (u X)
      linarith [h1.trans (le_abs_self Bu), h2.trans (le_abs_self Bv), h3.trans (le_abs_self Bm)]
    have hck : σ k * (m X - u X - v X) - κ ≤ 0 := by
      have h4 := le_abs_self (σ k * (m X - u X - v X))
      rw [abs_mul] at h4
      have := mul_le_mul_of_nonneg_left habs (abs_nonneg (σ k))
      linarith
    have hr : -η * Real.exp (-κ * s) ≤ 0 := by
      have := Real.exp_pos (-κ * s); nlinarith
    have key : compSrc σ m k X (fun l => (![u, v] : Fin 2 → _ → ℝ) l X) =
        σ k * (m X - u X - v X) * f X := by
      simp only [compSrc, hfdef, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one]
      ring
    rw [← hσdef, key]
    nlinarith [mul_nonneg_of_nonpos_of_nonpos hck hr]
  · have h1 := hfs y hy
    have h2 := Real.exp_pos (-κ * s)
    nlinarith

end NeuSys

end ReactionDiffusionLib.LamLou.Internal.Ch02Sys2

end
