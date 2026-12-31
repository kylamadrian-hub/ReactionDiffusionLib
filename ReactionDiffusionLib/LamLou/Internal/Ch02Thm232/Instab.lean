/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.LamLou.Internal.Ch02Thm232.Split
public import ReactionDiffusionLib.LamLou.Internal.Ch02Thm232.Transfer
public import ReactionDiffusionLib.LamLou.Internal.Ch02Thm232.CoexPer
public import ReactionDiffusionLib.LamLou.Internal.Ch02Sys2.LogAttract
public import ReactionDiffusionLib.LamLou.Internal.Ch02Sys2.LogHolder
public import ReactionDiffusionLib.LamLou.Internal.Ch02Sys2.LogUnique
import ReactionDiffusionLib.LamLou.Internal.Ch02Thm232.SepCalc
import ReactionDiffusionLib.LamLou.Internal.Ch02Thm232.UniqueDiff
import ReactionDiffusionLib.LamLou.Internal.Ch02Thm232.MHolder
import ReactionDiffusionLib.LamLou.Internal.Ch02Comp.TauMono
import ReactionDiffusionLib.LamLou.Internal.Ch02Reg.Lem221Upper

/-!
# Theorem 2.3.2: `λ < 0`, instability of `E₁` and no coexistence (internal)

Lam–Lou, proof of Theorem 2.3.2 (p. 53), for (2.35) with `d₁ = d₂ = d`, divided by `τ`
(`σ = (1/τ, 1)`, diffusions `(d/τ, d)`), in the period-map framework `NeuSys`.

* `extM`: `m` extended by `0` outside `Ω̄ × ℝ` (the framework asks for periodicity in `t` for
  every `x`); it agrees with `m` on `Ω̄ × ℝ`.
* `tauEig_neg`: `∫∫ m > 0` gives `λ(τ, d, m) < 0` (Lemma 2.2.1, upper bound).
* `false_of_prod`: a product form `m = A(x) + B(t) + Z(t) W(x)` in `Ω × ℝ` contradicts the
  non-separability hypothesis of the theorem.
* `instab_of_lt`: for `τ > 1` and the semi-trivial state `Θ` of `τ u_t − dΔu =
  u(m − u)`, `λ(1, d, m − Θ) < 0` with a positive periodic eigenfunction: Theorem 2.2.13
  (`λ(1) ≤ λ(τ) = 0`), and in the equality case the potential splits, `Θ` is a product
  (`eq_prod_of_split`) and `∂_{xt} m` separates.
* `no_coex`: the period map has no fixed point with two nonzero components: both
  `λ(τ, d, m − U − V)` and `λ(1, d, m − U − V)` vanish, so the potential splits and
  `m = ĉ + g + (κ₀ e^{G/τ} + κ₁ e^{G}) w`.

## Main statements

* `ReactionDiffusionLib.LamLou.Internal.Ch02Thm232.tauEig_neg`
* `ReactionDiffusionLib.LamLou.Internal.Ch02Thm232.instab_of_lt`
* `ReactionDiffusionLib.LamLou.Internal.Ch02Thm232.no_coex`
-/

public section

noncomputable section

namespace ReactionDiffusionLib.LamLou.Internal.Ch02Thm232

open MeasureTheory Set Filter Topology TauCeti.PDE
open ReactionDiffusionLib.LamLou.Internal.Ch02Param ReactionDiffusionLib.LamLou.Internal.Ch02Sys2
open scoped NNReal

variable {N : ℕ}

set_option hygiene false in
local notation "E" => EuclideanSpace ℝ (Fin N)

/-- `m` extended by `0` outside `Ω̄ × ℝ`. -/
def extM (Ω : Set E) (m : E × ℝ → ℝ) (X : E × ℝ) : ℝ :=
  open Classical in if X.1 ∈ closure Ω then m X else 0

theorem extM_eq {Ω : Set E} {m : E × ℝ → ℝ} {X : E × ℝ} (hX : X.1 ∈ closure Ω) :
    extM Ω m X = m X := by
  simp [extM, hX]

theorem extM_per {Ω : Set E} {m : E × ℝ → ℝ}
    (hmper : ∀ x ∈ closure Ω, ∀ t : ℝ, m (x, t + 1) = m (x, t)) (x : E) (t : ℝ) :
    extM Ω m (x, t + 1) = extM Ω m (x, t) := by
  by_cases hx : x ∈ closure Ω
  · rw [extM_eq hx, extM_eq hx, hmper x hx t]
  · simp [extM, hx]

theorem continuousOn_extM {Ω : Set E} {m : E × ℝ → ℝ}
    (hm : ContinuousOn m (closure Ω ×ˢ univ)) : ContinuousOn (extM Ω m) (closure Ω ×ˢ univ) :=
  hm.congr fun _ hX => extM_eq hX.1

/-- Hölder continuity is a property of the values on the set. -/
theorem holderOnWith_congr {s : Set (E × ℝ)} {K α : ℝ≥0} {f g : E × ℝ → ℝ}
    (h : HolderOnWith K α f s) (hfg : ∀ X ∈ s, f X = g X) : HolderOnWith K α g s := by
  intro x hx y hy
  rw [← hfg x hx, ← hfg y hy]
  exact h x hx y hy

/-- Difference of two `α`-Hölder functions. -/
theorem holderOnWith_sub {s : Set (E × ℝ)} {K K' α : ℝ≥0} {f g : E × ℝ → ℝ}
    (hf : HolderOnWith K α f s) (hg : HolderOnWith K' α g s) :
    HolderOnWith (K + K') α (fun X => f X - g X) s :=
  HolderOnWith.of_dist_le fun x hx y hy => by
    calc dist (f x - g x) (f y - g y) ≤ dist (f x) (f y) + dist (g x) (g y) :=
          dist_sub_sub_le _ _ _ _
      _ ≤ K * dist x y ^ (α : ℝ) + K' * dist x y ^ (α : ℝ) :=
          add_le_add (hf.dist_le hx hy) (hg.dist_le hx hy)
      _ = _ := by push_cast; ring

/-- From `λ(1, d/τ, (1/τ) c) = 0` to `λ(τ, d, c) = 0` (same eigenvalue problem). -/
theorem isTauEig_of_one_div {Ω : Set E} {τ d : ℝ} (hτ : 0 < τ) {c : E × ℝ → ℝ}
    (h : Ch02Comp.IsTauEig Ω 1 (d / τ) (fun X => 1 / τ * c X) 0) :
    Ch02Comp.IsTauEig Ω τ d c 0 := by
  unfold Ch02Comp.IsTauEig at h ⊢
  have e : (fun X => 1 / τ * c X / 1) = fun X => c X / τ := funext fun X => by
    field_simp
  rw [e, div_one, zero_div] at h
  rwa [zero_div]

/-- **`∫∫ m > 0` gives `λ(τ, d, m) < 0`** (Lemma 2.2.1, upper bound). -/
theorem tauEig_neg {Ω : Set E} (hΩ : IsSmoothConnectedDomain Ω) {m : E × ℝ → ℝ}
    {α : ℝ≥0} (hα : 0 < α) (hα1 : α < 1) (hm : ∃ K : ℝ≥0, HolderOnWith K α m (closure Ω ×ˢ univ))
    (hmper : ∀ x ∈ closure Ω, ∀ t : ℝ, m (x, t + 1) = m (x, t))
    (hmint : 0 < ∫ x in Ω, ∫ t in (0 : ℝ)..1, m (x, t)) {τ d lam : ℝ} (hτ : 0 < τ)
    (hd : 0 < d) (h : Ch02Comp.IsTauEig Ω τ d m lam) : lam < 0 := by
  obtain ⟨K, hK⟩ := hm
  have hup := Ch02Reg.lem_2_2_1_upper hΩ hα hα1 ⟨_, Ch02Comp.holderOnWith_div_const hK τ⟩
    (fun x hx t => by simp only [hmper x hx t]) (div_pos hd hτ) h
  have hint : (∫ x in Ω, ∫ t in (0 : ℝ)..1, m (x, t) / τ) =
      (∫ x in Ω, ∫ t in (0 : ℝ)..1, m (x, t)) / τ := by
    simp only [intervalIntegral.integral_div]
    exact integral_div τ _
  have hvol : 0 < (volume Ω).toReal :=
    ENNReal.toReal_pos (hΩ.isOpen.measure_pos volume hΩ.nonempty).ne'
      hΩ.isBounded.measure_lt_top.ne
  have havg : 0 < ⨍ x in Ω, ∫ t in (0 : ℝ)..1, m (x, t) / τ := by
    rw [setAverage_eq, hint, smul_eq_mul]
    exact mul_pos (by rw [measureReal_def]; exact inv_pos.2 hvol) (div_pos hmint hτ)
  have : lam / τ < 0 := lt_of_le_of_lt hup (neg_neg_iff_pos.2 havg)
  exact (div_neg_iff.1 this).resolve_left (fun h' => absurd h'.2 (not_lt.2 hτ.le)) |>.1

/-- **A product form of `m` contradicts the non-separability hypothesis.** -/
theorem false_of_prod {Ω : Set E} (hΩ : IsSmoothConnectedDomain Ω) {m : E × ℝ → ℝ}
    (hm : ContDiffOn ℝ 2 m (closure Ω ×ˢ univ))
    (hsep : ¬ ∃ (φ : E → E) (g : ℝ → ℝ),
      ContinuousOn φ (closure Ω) ∧ Continuous g ∧ (∀ t : ℝ, g (t + 1) = g t) ∧
      ∀ x ∈ Ω, ∀ t : ℝ, gradient (fun y => deriv (fun s => m (y, s)) t) x = g t • φ x)
    {A W : E → ℝ} {B Z Z' : ℝ → ℝ} (hZ : ∀ t, HasDerivAt Z (Z' t) t)
    (hZ'c : Continuous Z') (hZ'p : ∀ t, Z' (t + 1) = Z' t)
    (hprod : ∀ x ∈ Ω, ∀ t : ℝ, m (x, t) = A x + B t + Z t * W x) : False :=
  hsep (exists_sep_of_product hΩ.isOpen (uniqueDiffOn_closure_prod_univ hΩ) hm hZ hZ'c hZ'p
    hprod)

/-- Derivative data of `κ e^{G/s}` for the primitive `G` of a continuous periodic `g` with
mean zero. -/
theorem expPrim_data {g : ℝ → ℝ} (hgc : Continuous g) (hg : ∀ t, g (t + 1) = g t)
    (hg1 : (∫ s in (0 : ℝ)..1, g s) = 0) (κ s : ℝ) :
    (∀ t, HasDerivAt (fun t => κ * Real.exp ((∫ r in (0 : ℝ)..t, g r) / s))
      (κ * (g t / s * Real.exp ((∫ r in (0 : ℝ)..t, g r) / s))) t) ∧
    Continuous (fun t => κ * (g t / s * Real.exp ((∫ r in (0 : ℝ)..t, g r) / s))) ∧
    ∀ t, κ * (g (t + 1) / s * Real.exp ((∫ r in (0 : ℝ)..(t + 1), g r) / s)) =
      κ * (g t / s * Real.exp ((∫ r in (0 : ℝ)..t, g r) / s)) := by
  have hGd : ∀ t, HasDerivAt (fun t => ∫ r in (0 : ℝ)..t, g r) (g t) t := fun t =>
    (hgc.integral_hasStrictDerivAt 0 t).hasDerivAt
  have hGc : Continuous fun t => ∫ r in (0 : ℝ)..t, g r :=
    continuous_iff_continuousAt.2 fun t => (hGd t).continuousAt
  refine ⟨fun t => (((hGd t).div_const s).exp.const_mul κ).congr_deriv (by ring), ?_,
    fun t => by rw [hg, primitive_periodic hgc hg hg1]⟩
  exact continuous_const.mul ((hgc.div_const s).mul ((hGc.div_const s).rexp))

/-- `λ(τ, d, ·)` under pointwise equal potentials. -/
theorem isTauEig_congr {Ω : Set E} {τ d l : ℝ} {c c' : E × ℝ → ℝ}
    (h : Ch02Comp.IsTauEig Ω τ d c l) (e : ∀ X, c X = c' X) : Ch02Comp.IsTauEig Ω τ d c' l := by
  have : c = c' := funext e
  subst this
  exact h

/-- The extended `m` is `1/3`-Hölder on `Ω̄ × ℝ`. -/
theorem holder_extM {Ω : Set E} (hΩ : IsSmoothConnectedDomain Ω) {m : E × ℝ → ℝ}
    (hm : ContDiffOn ℝ 2 m (closure Ω ×ˢ univ))
    (hmper : ∀ x ∈ closure Ω, ∀ t : ℝ, m (x, t + 1) = m (x, t)) :
    ∃ K : ℝ≥0, HolderOnWith K (1 / 3 : ℝ≥0) (extM Ω m) (closure Ω ×ˢ univ) := by
  obtain ⟨K, hK⟩ := holderOnWith_of_contDiffOn hΩ (hm.of_le (by norm_num)) hmper
    (α := 1 / 3) (by norm_num) (by rw [one_div]; exact inv_le_one_of_one_le₀ (by norm_num))
  exact ⟨K, holderOnWith_congr hK fun X hX => (extM_eq hX.1).symm⟩

variable {hN : 0 < N}

/-- **Instability of the semi-trivial state `E₁ = (Θ, 0)` for `τ > 1`.** For a
nonnegative nonzero periodic strong solution `Θ` of `Θ_t − (d/τ)ΔΘ = (1/τ)(m − Θ)Θ`, the
principal eigenvalue `μ = λ(1, d, m − Θ)` of the second species is negative, with a positive
periodic eigenfunction (the form required by `NeuSys.gas_of_e3`). -/
theorem instab_of_lt {Ω : Set E} (hΩ : IsSmoothConnectedDomain Ω) {d' : Fin 2 → ℝ}
    (P : NeuSys hN Ω d') {τ d : ℝ} (hτ : 1 < τ) (hd : 0 < d) {m : E × ℝ → ℝ}
    (hm : ContDiffOn ℝ 2 m (closure Ω ×ˢ univ))
    (hmper : ∀ x ∈ closure Ω, ∀ t : ℝ, m (x, t + 1) = m (x, t))
    (hsep : ¬ ∃ (φ : E → E) (g : ℝ → ℝ),
      ContinuousOn φ (closure Ω) ∧ Continuous g ∧ (∀ t : ℝ, g (t + 1) = g t) ∧
      ∀ x ∈ Ω, ∀ t : ℝ, gradient (fun y => deriv (fun s => m (y, s)) t) x = g t • φ x)
    {Θ : E × ℝ → ℝ} (hΘc : ContinuousOn Θ (closure Ω ×ˢ univ))
    (hΘp : ∀ x t, Θ (x, t + 1) = Θ (x, t)) (hΘn : ∀ X ∈ closure Ω ×ˢ (univ : Set ℝ), 0 ≤ Θ X)
    (hne : ∃ y ∈ closure Ω, Θ (y, 0) ≠ 0)
    (hΘs : LamLou.IsPeriodicParabolicStrongSolution Ω 1 (constA N (d / τ)) 0
      (fun X => 1 / τ * (extM Ω m X - Θ X)) (fun X => -inwardUnitNormal Ω X.1) 0 Θ
      (fun _ => 0)) :
    ∃ μ : ℝ, μ < 0 ∧ ∃ ψ : E × ℝ → ℝ,
      LamLou.IsPeriodicParabolicStrongSolution Ω 1 (constA N d) 0
        (fun X => (![1 / τ, 1] : Fin 2 → ℝ) 1 * (extM Ω m X - Θ X))
        (fun X => -inwardUnitNormal Ω X.1) 0 ψ (fun X => μ * ψ X) ∧
      ∀ X ∈ closure Ω ×ˢ Icc 0 1, 0 < ψ X := by
  have hτ0 : 0 < τ := one_pos.trans hτ
  set M := extM Ω m with hMdef
  have hMc : ContinuousOn M (closure Ω ×ˢ univ) := continuousOn_extM hm.continuousOn
  have hMp : ∀ x t, M (x, t + 1) = M (x, t) := extM_per hmper
  obtain ⟨KM, hKM⟩ := holder_extM hΩ hm hmper
  obtain ⟨KΘ, hKΘ⟩ := P.holder_of_periodicStrong hΘs hΘc hΘp
  set c : E × ℝ → ℝ := fun X => M X - Θ X with hcdef
  have hcH : ∃ K : ℝ≥0, HolderOnWith K (1 / 3 : ℝ≥0) c (closure Ω ×ˢ univ) :=
    ⟨_, holderOnWith_sub hKM hKΘ⟩
  have hcper : ∀ x ∈ closure Ω, ∀ t : ℝ, c (x, t + 1) = c (x, t) := fun x _ t => by
    simp only [hcdef, hMp, hΘp]
  have hα : (0 : ℝ≥0) < 1 / 3 := by norm_num
  have hz : Ch02Comp.IsTauEig Ω τ d c 0 :=
    isTauEig_of_one_div hτ0 (NeuSys.isTauEig_zero_of_periodic hΩ (div_pos hd hτ0) hMc hMp hΘc
      hΘp hΘn hne hΘs)
  have hcI : ContinuousOn c (closure Ω ×ˢ Icc 0 1) :=
    (hMc.sub hΘc).mono (prod_mono subset_rfl (subset_univ _))
  obtain ⟨μ, hμ⟩ := Ch02Comp.exists_isTauEig hΩ hcI hcper one_pos hd
  have hle := Ch02Comp.isTauEig_mono_tau hΩ hα hcH hcper hd one_pos hτ.le hμ hz
  have hlt : μ < 0 := by
    refine lt_of_le_of_ne hle fun heq => ?_
    obtain ⟨g, hg, hsplit⟩ := Ch02Comp.isTauEig_split_of_eq hΩ hα hcH hcper hd one_pos hτ0
      hτ.ne hμ hz heq
    obtain ⟨μw, w, hw, hwpos⟩ := exists_ellEig hΩ hα hcH hd
    have hΦ : LamLou.IsPeriodicParabolicStrongSolution Ω 1
        (fun _ => (d / τ) • (1 : Matrix (Fin N) (Fin N) ℝ)) 0 (fun X => c X / τ)
        (fun X => -inwardUnitNormal Ω X.1) 0 Θ (fun _ => 0) :=
      isPeriodicStrong_congr_c (fun X _ => one_div_mul_eq_div _ _) hΘs hΩ.isOpen
    obtain ⟨hgc, hg1, κ, hprod⟩ := eq_prod_of_split hΩ hα hcH hτ0 hd hsplit hg hz hw hwpos hΦ hΘp
    obtain ⟨hZ, hZc, hZp⟩ := expPrim_data hgc hg hg1 κ τ
    refine false_of_prod hΩ hm hsep hZ hZc hZp (A := fun x => ∫ s in (0 : ℝ)..1, c (x, s))
      (B := g) (W := w) fun x hx t => ?_
    have h1 := hsplit x hx t
    have h2 := hprod x (subset_closure hx) t
    rw [← extM_eq (m := m) (subset_closure hx)]
    simp only [hcdef] at h1
    linear_combination h1 + h2
  obtain ⟨ψ, hψ, hψpos, -⟩ := Ch02Comp.isTauEig_one_iff.1 hμ
  exact ⟨μ, hlt, ψ, isPeriodicStrong_congr_c (fun X _ => by simp [hcdef]) hψ hΩ.isOpen, hψpos⟩

/-- **No coexistence.** For `τ ≠ 1`, the period map of (2.35) (`d₁ = d₂ = d`) has no
fixed point in `D` with two nonzero components. -/
theorem no_coex {Ω : Set E} (hΩ : IsSmoothConnectedDomain Ω) {τ d : ℝ} (hτ0 : 0 < τ)
    (hτ1 : τ ≠ 1) (hd : 0 < d) (P : NeuSys hN Ω ![d / τ, d]) {m : E × ℝ → ℝ}
    (hm : ContDiffOn ℝ 2 m (closure Ω ×ˢ univ))
    (hmper : ∀ x ∈ closure Ω, ∀ t : ℝ, m (x, t + 1) = m (x, t))
    (hsep : ¬ ∃ (φ : E → E) (g : ℝ → ℝ),
      ContinuousOn φ (closure Ω) ∧ Continuous g ∧ (∀ t : ℝ, g (t + 1) = g t) ∧
      ∀ x ∈ Ω, ∀ t : ℝ, gradient (fun y => deriv (fun s => m (y, s)) t) x = g t • φ x)
    (hc : CompCoef Ω ![1 / τ, 1] (extM Ω m)) :
    ∀ z ∈ P.D, P.pmap ![1 / τ, 1] (extM Ω m) z = z → z 0 = 0 ∨ z 1 = 0 := by
  intro z hz hfix
  by_contra hco
  push Not at hco
  obtain ⟨h0, h1⟩ := hco
  set M := extM Ω m with hMdef
  have hMc : ContinuousOn M (closure Ω ×ˢ univ) := continuousOn_extM hm.continuousOn
  have hMp : ∀ x t, M (x, t + 1) = M (x, t) := extM_per hmper
  have hd' : ∀ i, 0 < (![d / τ, d] : Fin 2 → ℝ) i := fun i => by
    fin_cases i
    · exact div_pos hd hτ0
    · exact hd
  obtain ⟨Θ, hΘ⟩ := P.exists_periodic_of_fix_pair hΩ hd' hc hz hfix
  obtain ⟨c0, p0, i0, n0, s0⟩ := hΘ 0
  obtain ⟨c1, p1, i1, n1, s1⟩ := hΘ 1
  obtain ⟨KM, hKM⟩ := holder_extM hΩ hm hmper
  obtain ⟨K0, hK0⟩ := P.holder_of_periodicStrong s0 c0 p0
  obtain ⟨K1, hK1⟩ := P.holder_of_periodicStrong s1 c1 p1
  set c : E × ℝ → ℝ := fun X => M X - Θ 0 X - Θ 1 X with hcdef
  have hcH : ∃ K : ℝ≥0, HolderOnWith K (1 / 3 : ℝ≥0) c (closure Ω ×ˢ univ) :=
    ⟨_, holderOnWith_sub (holderOnWith_sub hKM hK0) hK1⟩
  have hcper : ∀ x ∈ closure Ω, ∀ t : ℝ, c (x, t + 1) = c (x, t) := fun x _ t => by
    simp only [hcdef, hMp, p0, p1]
  have hα : (0 : ℝ≥0) < 1 / 3 := by norm_num
  have hne : ∀ i, z i ≠ 0 → ∃ y ∈ closure Ω, Θ i (y, 0) ≠ 0 := fun i hi => by
    obtain ⟨y, hy⟩ := NeuSys.exists_ne_zero_of_ne hi
    exact ⟨y, y.2, by rw [(hΘ i).2.2.1 y]; exact hy⟩
  -- `λ(τ, d, c) = 0` and `λ(1, d, c) = 0`
  have hzτ : Ch02Comp.IsTauEig Ω τ d c 0 := by
    have hs : LamLou.IsPeriodicParabolicStrongSolution Ω 1 (constA N (d / τ)) 0
        (fun X => 1 / τ * ((M X - Θ 1 X) - Θ 0 X)) (fun X => -inwardUnitNormal Ω X.1) 0
        (Θ 0) (fun _ => 0) :=
      isPeriodicStrong_congr_c (fun X _ => by simp only [Matrix.cons_val_zero]; ring) s0
        hΩ.isOpen
    have h := NeuSys.isTauEig_zero_of_periodic hΩ (m := fun X => M X - Θ 1 X) (div_pos hd hτ0)
      (hMc.sub c1)
      (fun x t => by simp only [hMp, p1]) c0 p0 n0 (hne 0 h0) hs
    exact isTauEig_congr (isTauEig_of_one_div hτ0 h) fun X => by rw [hcdef]; ring
  have hz1 : Ch02Comp.IsTauEig Ω 1 d c 0 := by
    have hs : LamLou.IsPeriodicParabolicStrongSolution Ω 1 (constA N d) 0
        (fun X => 1 * ((M X - Θ 0 X) - Θ 1 X)) (fun X => -inwardUnitNormal Ω X.1) 0
        (Θ 1) (fun _ => 0) :=
      isPeriodicStrong_congr_c
        (fun X _ => by simp only [Matrix.cons_val_one, Matrix.cons_val_zero]) s1
        hΩ.isOpen
    have h := NeuSys.isTauEig_zero_of_periodic hΩ (m := fun X => M X - Θ 0 X) hd (hMc.sub c0)
      (fun x t => by simp only [hMp, p0]) c1 p1 n1 (hne 1 h1) hs
    exact isTauEig_congr h fun X => by rw [hcdef]; ring
  obtain ⟨g, hg, hsplit⟩ := Ch02Comp.isTauEig_split_of_eq hΩ hα hcH hcper hd hτ0 one_pos hτ1
    hzτ hz1 rfl
  obtain ⟨μw, w, hw, hwpos⟩ := exists_ellEig hΩ hα hcH hd
  have hΦ0 : LamLou.IsPeriodicParabolicStrongSolution Ω 1
      (fun _ => (d / τ) • (1 : Matrix (Fin N) (Fin N) ℝ)) 0 (fun X => c X / τ)
      (fun X => -inwardUnitNormal Ω X.1) 0 (Θ 0) (fun _ => 0) :=
    isPeriodicStrong_congr_c (fun X _ => by simp only [Matrix.cons_val_zero, hcdef]; ring) s0
      hΩ.isOpen
  have hΦ1 : LamLou.IsPeriodicParabolicStrongSolution Ω 1
      (fun _ => (d / 1) • (1 : Matrix (Fin N) (Fin N) ℝ)) 0 (fun X => c X / 1)
      (fun X => -inwardUnitNormal Ω X.1) 0 (Θ 1) (fun _ => 0) := by
    simp only [div_one]
    exact isPeriodicStrong_congr_c
      (fun X _ => by simp only [Matrix.cons_val_one, Matrix.cons_val_zero, hcdef]; ring)
      s1 hΩ.isOpen
  obtain ⟨hgc, hg1, κ₀, hpr0⟩ := eq_prod_of_split hΩ hα hcH hτ0 hd hsplit hg hzτ hw hwpos hΦ0 p0
  obtain ⟨-, -, κ₁, hpr1⟩ := eq_prod_of_split hΩ hα hcH one_pos hd hsplit hg hz1 hw hwpos hΦ1 p1
  obtain ⟨hZ0, hZc0, hZp0⟩ := expPrim_data hgc hg hg1 κ₀ τ
  obtain ⟨hZ1, hZc1, hZp1⟩ := expPrim_data hgc hg hg1 κ₁ 1
  refine false_of_prod hΩ hm hsep (fun t => (hZ0 t).add (hZ1 t)) (hZc0.add hZc1)
    (fun t => by rw [hZp0, hZp1]) (A := fun x => ∫ s in (0 : ℝ)..1, c (x, s)) (B := g)
    (W := w) fun x hx t => ?_
  have e1 := hsplit x hx t
  have e2 := hpr0 x (subset_closure hx) t
  have e3 := hpr1 x (subset_closure hx) t
  rw [← extM_eq (m := m) (subset_closure hx)]
  simp only [hcdef] at e1
  simp only [Pi.add_apply]
  linear_combination e1 + e2 + e3

end ReactionDiffusionLib.LamLou.Internal.Ch02Thm232

end
