/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.LamLou.Internal.Ch02Sys2.PMapLim
public import ReactionDiffusionLib.LamLou.Ch01.IsObliqueStrongSolution
import ReactionDiffusionLib.LamLou.Internal.Ch02Reg.Lem225If
import ReactionDiffusionLib.LamLou.Internal.Ch02Eig.StrongLift
import ReactionDiffusionLib.LamLou.Internal.StrongMax.Lemma135
import ReactionDiffusionLib.LamLou.Internal.StrongMax.SmoothW2p

/-!
# The periodic logistic equation: the maximal periodic state (internal)

Lam–Lou §2.3, equation (2.36) divided by `τ`, as the axis `{x_1 = 0}` of the competition
system, first part. For `CompCoef Ω σ m`:

* `const_mem_L`: constants are liftable (the constant is a periodic strong solution of the
  Neumann problem, `isPeriodicParabolicStrongSolution_timeMul` with `g ≡ 1`, then
  `mem_liftSet_of_strong`);
* `pmap_snd_eq_zero`: the axis `x_1 = 0` is invariant (linear uniqueness for the second
  species, `IsSrcSol.le_of_lin`);
* `exists_tendsto_of_antitone`: a pointwise nonincreasing sequence in a compact subset of
  `C(X, ℝ)` converges, and its limit is below every term;
* `exists_upper_fix`: for `M ≥ |m|`, the orbit of `(M, 0)` is nonincreasing and converges in
  `C(Ω̄)²` to a fixed point `(θ⁺, 0) ∈ D`, `0 ≤ θ⁺ ≤ M`; it dominates every axis orbit with data
  `≤ M` (`iter_le_of_le`), hence every axis fixed point `≤ M`.

## Main statements

* `ReactionDiffusionLib.LamLou.Internal.Ch02Sys2.NeuSys.const_mem_L`
* `ReactionDiffusionLib.LamLou.Internal.Ch02Sys2.NeuSys.pmap_snd_eq_zero`
* `ReactionDiffusionLib.LamLou.Internal.Ch02Sys2.exists_tendsto_of_antitone`
* `ReactionDiffusionLib.LamLou.Internal.Ch02Sys2.NeuSys.exists_upper_fix`
-/

@[expose] public section

noncomputable section

namespace ReactionDiffusionLib.LamLou.Internal.Ch02Sys2

open Set Filter Topology TauCeti TauCeti.PDE
open ReactionDiffusionLib.LamLou.Internal.Ch02Evol ReactionDiffusionLib.LamLou.Internal.Ch03Per
open ReactionDiffusionLib.LamLou.Internal.Ch02Param ReactionDiffusionLib.LamLou.Internal.Ch02Eig
open ReactionDiffusionLib.LamLou.Internal.Ch02Sys

variable {N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin N))} {d : Fin 2 → ℝ} {hN : 0 < N}

/-- A constant is a strong solution of the Neumann problem with `c = 0`, `f = 0`. -/
theorem isObliqueStrongSolution_const_of_bounded (hΩb : Bornology.IsBounded Ω)
    {a : EuclideanSpace ℝ (Fin N) → Matrix (Fin N) (Fin N) ℝ}
    {b p : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)} (k : ℝ) :
    LamLou.IsObliqueStrongSolution Ω a b 0 p 0 (fun _ => k) (fun _ => 0) := by
  refine ⟨continuousOn_const, fun _ _ => 0, fun _ _ _ => 0, fun q hq _ => ?_,
    fun _ => continuousOn_const, Filter.Eventually.of_forall fun x => ?_, fun x _ => by simp⟩
  · have h := StrongMax.HasW2pWeakDerivs.const_mul (StrongMax.hasW2pWeakDerivs_one hΩb hq.le) k
    simpa using h
  · simp [GilbargTrudinger.strongOp]

/-- **A pointwise nonincreasing sequence in a compact set of `C(X, ℝ)` converges**, to a limit
below every term. -/
theorem exists_tendsto_of_antitone {X : Type*} [MetricSpace X] [CompactSpace X]
    {f : ℕ → C(X, ℝ)} {K : Set C(X, ℝ)} (hK : IsCompact K) (hf : ∀ n, f n ∈ K)
    (hmono : ∀ n x, f (n + 1) x ≤ f n x) :
    ∃ g ∈ K, Tendsto f atTop (𝓝 g) ∧ ∀ n x, g x ≤ f n x := by
  obtain ⟨g, hgK, φ, hφ, hlim⟩ := hK.tendsto_subseq hf
  have ha : ∀ x, Antitone fun n => f n x := fun x => antitone_nat_of_succ_le fun n => hmono n x
  have hle : ∀ n x, g x ≤ f n x := fun n x =>
    le_of_tendsto (((continuous_eval_const x).tendsto g).comp hlim)
      (eventually_atTop.2 ⟨n, fun j hj => ha x (hj.trans (hφ.id_le j))⟩)
  refine ⟨g, hgK, Metric.tendsto_atTop.2 fun ε hε => ?_, hle⟩
  obtain ⟨k, hk⟩ := Metric.tendsto_atTop.1 hlim ε hε
  refine ⟨φ k, fun n hn => lt_of_le_of_lt ?_ (hk k le_rfl)⟩
  change dist (f n) g ≤ dist (f (φ k)) g
  refine (ContinuousMap.dist_le dist_nonneg).2 fun x => ?_
  have h1 : f n x ≤ f (φ k) x := ha x hn
  have h2 := hle n x
  have h3 := ContinuousMap.dist_apply_le_dist (f := f (φ k)) (g := g) x
  rw [Real.dist_eq, abs_of_nonneg (by linarith)]
  rw [Real.dist_eq, abs_of_nonneg (by linarith [hle (φ k) x])] at h3
  linarith

namespace NeuSys

variable (P : NeuSys hN Ω d) {σ : Fin 2 → ℝ} {m : EuclideanSpace ℝ (Fin N) × ℝ → ℝ}

/-- **Constants are liftable.** -/
theorem const_mem_L (i : Fin 2) (k : ℝ) : ContinuousMap.const (closure Ω) k ∈ P.L i := by
  have hψ := isObliqueStrongSolution_const_of_bounded (a := fun _ => (1 : ℝ) •
    (1 : Matrix (Fin N) (Fin N) ℝ)) (b := 0) (p := fun x => -inwardUnitNormal Ω x)
    P.isBounded k
  have hψ' : LamLou.IsObliqueStrongSolution Ω (fun _ => (1 : ℝ) • (1 : Matrix (Fin N) (Fin N) ℝ))
      0 0 (fun x => -inwardUnitNormal Ω x) 0 (fun _ => k) (fun x => 0 * k) := by
    simpa using hψ
  have hw := Ch02Reg.isPeriodicParabolicStrongSolution_timeMul (c := fun _ => 0)
    (b := fun _ => 0) (g := fun _ => 1) P.isOpen P.isBounded
    (fun t => by simpa using hasDerivAt_const t (1 : ℝ)) continuous_const
    (fun X _ => by simp) rfl hψ'
  refine mem_liftSet_of_strong (P.set i one_pos) (fun X hX => ?_) hw (fun x => by simp)
  exact ⟨(P.heq i X ⟨hX.1, mem_univ _⟩).1, (P.heq i X ⟨hX.1, mem_univ _⟩).2⟩

/-- Nonnegative constants on the first axis are in `D`. -/
theorem const_axis_mem_D {k : ℝ} (hk : 0 ≤ k) :
    (![ContinuousMap.const (closure Ω) k, 0] : Fin 2 → C(closure Ω, ℝ)) ∈ P.D := by
  refine P.mem_D.2 fun i => ?_
  fin_cases i
  · exact ⟨P.const_mem_L 0 k, fun _ => by simpa using hk⟩
  · exact ⟨by simp, fun _ => by simp⟩

/-- **The first axis is invariant.** -/
theorem pmap_snd_eq_zero (hc : CompCoef Ω σ m) {x : Fin 2 → C(closure Ω, ℝ)} (hx : x ∈ P.D)
    (hx1 : x 1 = 0) : P.pmap σ m x 1 = 0 := by
  obtain ⟨R, hR0, hmR, hxR⟩ := P.exists_bound hc x
  obtain ⟨u, hu, hu0, hb⟩ := P.exists_sol' hc le_rfl hR0 hmR hx
    (fun i y => (le_abs_self _).trans (hxR i y))
  have o := bound_open hmR hb
  have hle := IsSrcSol.le_of_lin (P.hyp 1) (hu 1) (κ := fun X => σ 1 * (m X - u 0 X - u 1 X))
    (M := |σ 1| * (3 * R)) (r := 0) (fun X hX => ?_) (fun X _ => ?_) le_rfl (fun z hz => ?_)
  · ext y
    have e := P.pmap_eq hc hx le_rfl hu hu0 hb 1 y
    have h1 := hle y y.2 1 ⟨zero_le_one, le_rfl⟩
    have h2 := (hb 1 ((y : EuclideanSpace ℝ (Fin N)), 1) ⟨y.2, zero_le_one, le_rfl⟩).1
    rw [ContinuousMap.zero_apply, e]
    linarith
  · obtain ⟨h1, h2, -⟩ := o X hX
    rw [abs_mul]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    have := h2 0
    have := h2 1
    rw [abs_le] at *
    constructor <;> linarith
  · simp only [compSrc]
    nlinarith
  · rw [hu0 1 ⟨z, hz⟩, hx1, ContinuousMap.zero_apply]

/-- Iterates of the period map stay in `D`. -/
theorem iter_mem (hc : CompCoef Ω σ m) {x : Fin 2 → C(closure Ω, ℝ)} (hx : x ∈ P.D) (n : ℕ) :
    (P.pmap σ m)^[n] x ∈ P.D := by
  induction n with
  | zero => exact hx
  | succ n ih => rw [Function.iterate_succ_apply']; exact P.pmap_mem hc ih

/-- Iterates of axis data stay on the axis. -/
theorem iter_snd (hc : CompCoef Ω σ m) {x : Fin 2 → C(closure Ω, ℝ)} (hx : x ∈ P.D)
    (hx1 : x 1 = 0) (n : ℕ) : (P.pmap σ m)^[n] x 1 = 0 := by
  induction n with
  | zero => exact hx1
  | succ n ih =>
    rw [Function.iterate_succ_apply']; exact P.pmap_snd_eq_zero hc (P.iter_mem hc hx n) ih

/-- Iterates of axis data bounded by `R ≥ |m|` stay bounded by `R`. -/
theorem iter_le (hc : CompCoef Ω σ m) {x : Fin 2 → C(closure Ω, ℝ)} (hx : x ∈ P.D) {R : ℝ}
    (hR : 0 ≤ R) (hmR : ∀ X ∈ closure Ω ×ˢ (univ : Set ℝ), |m X| ≤ R)
    (hxR : ∀ i y, x i y ≤ R) (n : ℕ) : ∀ i y, (P.pmap σ m)^[n] x i y ≤ R := by
  induction n with
  | zero => exact hxR
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact fun i y => (P.pmap_le hc (P.iter_mem hc hx n) hR hmR ih i y).2

/-- **Axis orbits are dominated by the orbit of any larger axis datum.** -/
theorem iter_le_of_le (hc : CompCoef Ω σ m) {x x' : Fin 2 → C(closure Ω, ℝ)} (hx : x ∈ P.D)
    (hx' : x' ∈ P.D) (hx1 : x 1 = 0) (h0 : ∀ y, x' 0 y ≤ x 0 y) (n : ℕ) :
    ∀ y, (P.pmap σ m)^[n] x' 0 y ≤ (P.pmap σ m)^[n] x 0 y := by
  induction n with
  | zero => exact h0
  | succ n ih =>
    intro y
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    refine ((P.pmap_compete hc (P.iter_mem hc hx n) (P.iter_mem hc hx' n) ih
      (fun z => ?_)) y).1
    rw [P.iter_snd hc hx hx1 n, ContinuousMap.zero_apply]
    exact (P.mem_D.1 (P.iter_mem hc hx' n) 1).2 z

variable [CompactSpace (closure Ω)]

/-- **The maximal periodic state of the logistic equation.** For `M ≥ |m|`, the orbit of
`(M, 0)` converges to a fixed point `(θ⁺, 0) ∈ D` with `0 ≤ θ⁺ ≤ M`, nonincreasingly. -/
theorem exists_upper_fix (hc : CompCoef Ω σ m) {M : ℝ} (hM : 0 ≤ M)
    (hmM : ∀ X ∈ closure Ω ×ˢ (univ : Set ℝ), |m X| ≤ M) :
    ∃ θ : C(closure Ω, ℝ), (![θ, 0] : Fin 2 → C(closure Ω, ℝ)) ∈ P.D ∧
      P.pmap σ m ![θ, 0] = ![θ, 0] ∧ (∀ y, θ y ≤ M) ∧
      Tendsto (fun n => (P.pmap σ m)^[n] ![ContinuousMap.const (closure Ω) M, 0]) atTop
        (𝓝 ![θ, 0]) ∧
      ∀ n y, θ y ≤ (P.pmap σ m)^[n] ![ContinuousMap.const (closure Ω) M, 0] 0 y := by
  set x₀ : Fin 2 → C(closure Ω, ℝ) := ![ContinuousMap.const (closure Ω) M, 0] with hx₀
  have hx₀D : x₀ ∈ P.D := P.const_axis_mem_D hM
  have hx₀1 : x₀ 1 = 0 := by simp [hx₀]
  have hx₀M : ∀ i y, x₀ i y ≤ M := fun i y => by fin_cases i <;> simp [hx₀, hM]
  set X : ℕ → Fin 2 → C(closure Ω, ℝ) := fun n => (P.pmap σ m)^[n] x₀ with hX
  have hXD : ∀ n, X n ∈ P.D := P.iter_mem hc hx₀D
  have hX1 : ∀ n, X n 1 = 0 := P.iter_snd hc hx₀D hx₀1
  have hXM : ∀ n, ∀ i y, X n i y ≤ M := P.iter_le hc hx₀D hM hmM hx₀M
  have hsucc : ∀ n, X (n + 1) = P.pmap σ m (X n) := fun n => Function.iterate_succ_apply' _ _ _
  -- monotone decrease
  have hdec : ∀ n y, X (n + 1) 0 y ≤ X n 0 y := by
    intro n
    induction n with
    | zero =>
      intro y
      have := hXM 1 0 y
      simpa [hX, hx₀] using this
    | succ n ih =>
      intro y
      calc X (n + 1 + 1) 0 y = P.pmap σ m (X (n + 1)) 0 y := by rw [hsucc]
        _ ≤ P.pmap σ m (X n) 0 y :=
          ((P.pmap_compete hc (hXD n) (hXD (n + 1)) ih (fun z => by rw [hX1 n, hX1 (n + 1)]))
            y).1
        _ = X (n + 1) 0 y := by rw [hsucc]
  -- compactness
  obtain ⟨Kc, -, hK⟩ := P.pmap_holder 0
  set Kb := holderBall (closure Ω) (Real.exp (P.k 0 * 1) * (|M| + |σ 0| * (3 * M ^ 2) * 1))
    (Kc * (|M| + |σ 0| * (3 * M ^ 2))) (2 / 3) with hKb
  have hKbc : IsCompact Kb := isCompact_holderBall (by norm_num)
  have hmem : ∀ n, X (n + 1) 0 ∈ Kb := fun n => by
    rw [hsucc n]; exact hK σ m hc M hM hmM (X n) (hXD n) (hXM n)
  obtain ⟨θ, -, hθlim, hθle⟩ := exists_tendsto_of_antitone hKbc hmem fun n y => hdec (n + 1) y
  set z₀ : Fin 2 → C(closure Ω, ℝ) := ![θ, 0] with hz₀
  have hlim1 : Tendsto (fun n => X (n + 1)) atTop (𝓝 z₀) := by
    refine tendsto_pi_nhds.2 fun i => ?_
    fin_cases i
    · change Tendsto (fun n => X (n + 1) 0) atTop (𝓝 θ)
      exact hθlim
    · change Tendsto (fun n => X (n + 1) 1) atTop (𝓝 0)
      simp only [hX1]
      exact tendsto_const_nhds
  have hlim : Tendsto X atTop (𝓝 z₀) := (tendsto_add_atTop_iff_nat 1).1 hlim1
  -- the limit is in `D` and fixed
  obtain ⟨z, hzD, hz⟩ := P.exists_lim hc hXD hlim
  have hz' : Tendsto (fun n => P.pmap σ m (X n)) atTop (𝓝 z₀) := by
    simp_rw [← hsucc]; exact hlim1
  have hzz : z = z₀ := tendsto_nhds_unique hz hz'
  rw [hzz] at hzD
  have hfix : P.pmap σ m z₀ = z₀ := tendsto_nhds_unique (P.pmap_tendsto hc hXD hzD hlim) hz'
  have hθM : ∀ y, θ y ≤ M := fun y => (hθle 0 y).trans (hXM 1 0 y)
  refine ⟨θ, hzD, hfix, hθM, hlim, fun n y => ?_⟩
  cases n with
  | zero => exact (hθM y).trans (by simp [hx₀])
  | succ n => exact hθle n y

end NeuSys

end ReactionDiffusionLib.LamLou.Internal.Ch02Sys2

end
