/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import ReactionDiffusionLib.LamLou.Ch01.IsParabolicObliqueSetting
public import ReactionDiffusionLib.LamLou.Ch01.IsParabolicGenSubsolution
public import ReactionDiffusionLib.LamLou.Ch01.IsParabolicGenSupersolution
public import ReactionDiffusionLib.LamLou.Ch01.IsParabolicGenBoundarySubsolution
public import ReactionDiffusionLib.LamLou.Ch01.IsParabolicGenBoundarySupersolution
import ReactionDiffusionLib.LamLou.Internal.Ch01Gen.Touching
import ReactionDiffusionLib.LamLou.Ch03.Thm3_1_5

/-!
# The comparison principle for competitive systems of two equations (internal)

Lam–Lou, Theorem 3.3.4, first part (p. 70): sub- and supersolutions `(u₁, v₁)`, `(u₂, v₂)` of the
competitive system (3.22) (`f₁` nonincreasing in `v`, `f₂` nonincreasing in `u`) with
`u₁ ≤ u₂`, `v₁ ≥ v₂` at `t = 0` stay ordered. The book: "By Theorem 3.1.5". Here
Theorem 3.1.5 is applied with `K = 2` to the cooperative system for `(u, −v)`:
`F₁(x, t, s, w) = f₁(x, t, s, −w)`, `F₂(x, t, s, w) = −f₂(x, t, s, −w)`, boundary data
`(g₁, −g₂)`, subsolution `(u₁, −v₁)` and supersolution `(u₂, −v₂)`.

## Main statements

* `ReactionDiffusionLib.LamLou.Internal.Ch03Comp.thm_3_3_4_i`
-/

public section

namespace ReactionDiffusionLib.LamLou.Internal.Ch03Comp

open Set Filter Topology ReactionDiffusionLib.LamLou

variable {N : ℕ}

set_option hygiene false in
local notation "E" => EuclideanSpace ℝ (Fin N)

/-- The linear map `w ↦ (w₀, −w₁)` from `ℝ²` (as `Fin 2 → ℝ`) to `ℝ × ℝ`. -/
@[expose] noncomputable def flipL : (Fin 2 → ℝ) →L[ℝ] ℝ × ℝ :=
  (ContinuousLinearMap.proj 0).prod (-ContinuousLinearMap.proj 1)

@[simp] theorem flipL_apply (w : Fin 2 → ℝ) : flipL w = (w 0, -w 1) := rfl

/-- The nonlinearities of the cooperative system for `(u, −v)`. -/
@[expose] def flipF (f₁ f₂ : E × ℝ → ℝ → ℝ → ℝ) : Fin 2 → E × ℝ → (Fin 2 → ℝ) → ℝ :=
  ![fun X w => f₁ X (w 0) (-w 1), fun X w => -f₂ X (w 0) (-w 1)]

theorem flipF_zero (f₁ f₂ : E × ℝ → ℝ → ℝ → ℝ) (X : E × ℝ) :
    flipF f₁ f₂ 0 X = (fun z : ℝ × ℝ => f₁ X z.1 z.2) ∘ flipL := rfl

theorem flipF_one (f₁ f₂ : E × ℝ → ℝ → ℝ → ℝ) (X : E × ℝ) :
    flipF f₁ f₂ 1 X = fun w => -((fun z : ℝ × ℝ => f₂ X z.1 z.2) ∘ flipL) w := rfl

theorem differentiable_comp_flipL {g : ℝ × ℝ → ℝ} (hg : Differentiable ℝ g) :
    Differentiable ℝ (g ∘ flipL) :=
  hg.comp flipL.differentiable

theorem fderiv_comp_flipL {g : ℝ × ℝ → ℝ} (hg : Differentiable ℝ g) (w : Fin 2 → ℝ) :
    fderiv ℝ (g ∘ flipL) w = (fderiv ℝ g (flipL w)).comp flipL := by
  rw [fderiv_comp w (hg _) flipL.differentiableAt, flipL.fderiv]

/-- Continuity of `(X, w) ↦ D(g_X ∘ flipL)(w)` from that of `(X, z) ↦ D g_X (z)`. -/
theorem continuousOn_fderiv_comp_flipL {S : Set (E × ℝ)} {f : E × ℝ → ℝ → ℝ → ℝ}
    (hf : ∀ X ∈ S, Differentiable ℝ (fun z : ℝ × ℝ => f X z.1 z.2))
    (hfC : ContinuousOn (fun w : (E × ℝ) × (ℝ × ℝ) => fderiv ℝ (fun z : ℝ × ℝ => f w.1 z.1 z.2) w.2)
      (S ×ˢ univ)) :
    ContinuousOn (fun z : (E × ℝ) × (Fin 2 → ℝ) =>
      fderiv ℝ ((fun y : ℝ × ℝ => f z.1 y.1 y.2) ∘ flipL) z.2) (S ×ˢ univ) := by
  have h1 : ContinuousOn (fun z : (E × ℝ) × (Fin 2 → ℝ) =>
      fderiv ℝ (fun y : ℝ × ℝ => f z.1 y.1 y.2) (flipL z.2)) (S ×ˢ univ) :=
    hfC.comp (continuous_fst.prodMk (flipL.continuous.comp continuous_snd)).continuousOn
      fun z hz => ⟨hz.1, mem_univ _⟩
  have h2 : ContinuousOn (fun z : (E × ℝ) × (Fin 2 → ℝ) =>
      (fderiv ℝ (fun y : ℝ × ℝ => f z.1 y.1 y.2) (flipL z.2)).comp flipL) (S ×ˢ univ) :=
    h1.clm_comp continuousOn_const
  refine h2.congr fun z hz => ?_
  exact fderiv_comp_flipL (hf z.1 hz.1) z.2

/-- **Lam–Lou, Theorem 3.3.4, first part** (internal form of `lamlou_thm_3_3_4_i`). -/
theorem thm_3_3_4_i {Ω : Set E} {T : ℝ}
    {a : Fin 2 → E × ℝ → Matrix (Fin N) (Fin N) ℝ} {b p : Fin 2 → E × ℝ → E}
    {p0 : Fin 2 → E × ℝ → ℝ}
    (hset : ∀ k, IsParabolicObliqueSetting Ω T (a k) (b k) (fun _ => 0) (p k) (p0 k))
    {f₁ f₂ : E × ℝ → ℝ → ℝ → ℝ}
    (hf₁ : ∀ X ∈ closure Ω ×ˢ Icc 0 T, Differentiable ℝ (fun z : ℝ × ℝ => f₁ X z.1 z.2))
    (hf₂ : ∀ X ∈ closure Ω ×ˢ Icc 0 T, Differentiable ℝ (fun z : ℝ × ℝ => f₂ X z.1 z.2))
    (hf₁C : ContinuousOn
      (fun w : (E × ℝ) × (ℝ × ℝ) => fderiv ℝ (fun z : ℝ × ℝ => f₁ w.1 z.1 z.2) w.2)
      ((closure Ω ×ˢ Icc 0 T) ×ˢ univ))
    (hf₂C : ContinuousOn
      (fun w : (E × ℝ) × (ℝ × ℝ) => fderiv ℝ (fun z : ℝ × ℝ => f₂ w.1 z.1 z.2) w.2)
      ((closure Ω ×ˢ Icc 0 T) ×ˢ univ))
    (hf₁v : ∀ X ∈ Ω ×ˢ Ioc 0 T, ∀ s : ℝ, Antitone (fun w => f₁ X s w))
    (hf₂u : ∀ X ∈ Ω ×ˢ Ioc 0 T, ∀ w : ℝ, Antitone (fun s => f₂ X s w))
    {g₁ g₂ u₁ v₁ u₂ v₂ : E × ℝ → ℝ}
    (hu₁c : ContinuousOn u₁ (closure Ω ×ˢ Icc 0 T))
    (hv₁c : ContinuousOn v₁ (closure Ω ×ˢ Icc 0 T))
    (hu₂c : ContinuousOn u₂ (closure Ω ×ˢ Icc 0 T))
    (hv₂c : ContinuousOn v₂ (closure Ω ×ˢ Icc 0 T))
    (hu₁ : IsParabolicGenSubsolution (Ω ×ˢ Ioc 0 T) (a 0) (b 0) (fun _ => 0)
      (fun X _ _ => f₁ X (u₁ X) (v₁ X)) u₁)
    (hv₁ : IsParabolicGenSupersolution (Ω ×ˢ Ioc 0 T) (a 1) (b 1) (fun _ => 0)
      (fun X _ _ => f₂ X (u₁ X) (v₁ X)) v₁)
    (hu₁B : IsParabolicGenBoundarySubsolution (frontier Ω ×ˢ Ioc 0 T)
      (closure Ω ×ˢ Icc 0 T) (p 0) (p0 0) g₁ u₁)
    (hv₁B : IsParabolicGenBoundarySupersolution (frontier Ω ×ˢ Ioc 0 T)
      (closure Ω ×ˢ Icc 0 T) (p 1) (p0 1) g₂ v₁)
    (hu₂ : IsParabolicGenSupersolution (Ω ×ˢ Ioc 0 T) (a 0) (b 0) (fun _ => 0)
      (fun X _ _ => f₁ X (u₂ X) (v₂ X)) u₂)
    (hv₂ : IsParabolicGenSubsolution (Ω ×ˢ Ioc 0 T) (a 1) (b 1) (fun _ => 0)
      (fun X _ _ => f₂ X (u₂ X) (v₂ X)) v₂)
    (hu₂B : IsParabolicGenBoundarySupersolution (frontier Ω ×ˢ Ioc 0 T)
      (closure Ω ×ˢ Icc 0 T) (p 0) (p0 0) g₁ u₂)
    (hv₂B : IsParabolicGenBoundarySubsolution (frontier Ω ×ˢ Ioc 0 T)
      (closure Ω ×ˢ Icc 0 T) (p 1) (p0 1) g₂ v₂)
    (h0 : ∀ x ∈ Ω, u₁ (x, 0) ≤ u₂ (x, 0) ∧ v₂ (x, 0) ≤ v₁ (x, 0)) :
    ∀ X ∈ Ω ×ˢ Ioc 0 T, u₁ X ≤ u₂ X ∧ v₂ X ≤ v₁ X := by
  set F := flipF f₁ f₂ with hF
  set U : Fin 2 → E × ℝ → ℝ := ![u₁, fun X => -v₁ X] with hU
  set V : Fin 2 → E × ℝ → ℝ := ![u₂, fun X => -v₂ X] with hV
  set g : Fin 2 → E × ℝ → ℝ := ![g₁, fun X => -g₂ X] with hg
  set u0 : Fin 2 → E → ℝ := ![fun x => u₁ (x, 0), fun x => -v₁ (x, 0)] with hu0
  have hdiff : ∀ k, ∀ X ∈ closure Ω ×ˢ Icc 0 T, Differentiable ℝ (F k X) := by
    intro k X hX; fin_cases k
    · exact differentiable_comp_flipL (hf₁ X hX)
    · exact (differentiable_comp_flipL (hf₂ X hX)).neg
  have hC1 : ∀ k, ContinuousOn
      (fun z : (E × ℝ) × (Fin 2 → ℝ) => fderiv ℝ (F k z.1) z.2)
      ((closure Ω ×ˢ Icc 0 T) ×ˢ univ) := by
    intro k; fin_cases k
    · exact continuousOn_fderiv_comp_flipL hf₁ hf₁C
    · refine (continuousOn_fderiv_comp_flipL hf₂ hf₂C).neg.congr fun z hz => ?_
      change fderiv ℝ (-((fun y : ℝ × ℝ => f₂ z.1 y.1 y.2) ∘ flipL)) z.2 =
        -(fderiv ℝ ((fun y : ℝ × ℝ => f₂ z.1 y.1 y.2) ∘ flipL) z.2)
      rw [fderiv_neg]
  have hcoop : ∀ k l, l ≠ k → ∀ X ∈ Ω ×ˢ Ioc 0 T, ∀ w : Fin 2 → ℝ,
      Monotone (fun s => F k X (Function.update w l s)) := by
    intro k l hlk X hX w
    fin_cases k <;> fin_cases l
    · exact absurd rfl hlk
    · intro s s' hss'
      change f₁ X (Function.update w 1 s 0) (-Function.update w 1 s 1) ≤
        f₁ X (Function.update w 1 s' 0) (-Function.update w 1 s' 1)
      simp only [Function.update_self, Function.update_of_ne zero_ne_one]
      exact hf₁v X hX _ (neg_le_neg hss')
    · intro s s' hss'
      change -f₂ X (Function.update w 0 s 0) (-Function.update w 0 s 1) ≤
        -f₂ X (Function.update w 0 s' 0) (-Function.update w 0 s' 1)
      simp only [Function.update_self, Function.update_of_ne one_ne_zero, neg_le_neg_iff]
      exact hf₂u X hX _ hss'
    · exact absurd rfl hlk
  have hUc : ∀ k, ContinuousOn (U k) (closure Ω ×ˢ Icc 0 T) := by
    intro k; fin_cases k
    · exact hu₁c
    · exact hv₁c.neg
  have hVc : ∀ k, ContinuousOn (V k) (closure Ω ×ˢ Icc 0 T) := by
    intro k; fin_cases k
    · exact hu₂c
    · exact hv₂c.neg
  have hUsub : ∀ k, IsParabolicGenSubsolution (Ω ×ˢ Ioc 0 T) (a k) (b k) (fun _ => 0)
      (fun X _ _ => F k X (fun l => U l X)) (U k) := by
    intro k; fin_cases k
    · simpa [hF, hU, flipF] using hu₁
    · have h := (Ch01Gen.isParabolicGenSupersolution_iff_neg).1 hv₁
      simpa [hF, hU, flipF] using h
  have hVsup : ∀ k, IsParabolicGenSupersolution (Ω ×ˢ Ioc 0 T) (a k) (b k) (fun _ => 0)
      (fun X _ _ => F k X (fun l => V l X)) (V k) := by
    intro k; fin_cases k
    · simpa [hF, hV, flipF] using hu₂
    · refine (Ch01Gen.isParabolicGenSupersolution_iff_neg).2 ?_
      simpa [hF, hV, flipF] using hv₂
  have hUB : ∀ k, IsParabolicGenBoundarySubsolution (frontier Ω ×ˢ Ioc 0 T)
      (closure Ω ×ˢ Icc 0 T) (p k) (p0 k) (g k) (U k) := by
    intro k; fin_cases k
    · exact hu₁B
    · exact (Ch01Gen.isParabolicGenBoundarySupersolution_iff_neg).1 hv₁B
  have hVB : ∀ k, IsParabolicGenBoundarySupersolution (frontier Ω ×ˢ Ioc 0 T)
      (closure Ω ×ˢ Icc 0 T) (p k) (p0 k) (g k) (V k) := by
    intro k; fin_cases k
    · exact hu₂B
    · refine (Ch01Gen.isParabolicGenBoundarySupersolution_iff_neg).2 ?_
      simpa [hg, hV] using hv₂B
  have hU0 : ∀ k, ∀ x ∈ Ω, U k (x, 0) ≤ u0 k x := by
    intro k x _; fin_cases k <;> simp [hU, hu0]
  have hV0 : ∀ k, ∀ x ∈ Ω, u0 k x ≤ V k (x, 0) := by
    intro k x hx; fin_cases k
    · simpa [hV, hu0] using (h0 x hx).1
    · simpa [hV, hu0] using (h0 x hx).2
  have h := lamlou_thm_3_1_5 hset hdiff hC1 hcoop hUc hVc hUsub hUB hVsup hVB hU0 hV0
  intro X hX
  refine ⟨by simpa [hU, hV] using h 0 X hX, ?_⟩
  have := h 1 X hX
  simp only [hU, hV, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    neg_le_neg_iff] at this
  exact this

end ReactionDiffusionLib.LamLou.Internal.Ch03Comp

end
