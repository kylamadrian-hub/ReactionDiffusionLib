/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.LamLou.Internal.Ch02Sys2.LogUnique
public import ReactionDiffusionLib.LamLou.Internal.Ch02Eig.PosHyp
import ReactionDiffusionLib.LamLou.Internal.Ch02Sys.CompPos
import ReactionDiffusionLib.LamLou.Internal.DiffusionDependence.BoundaryLipschitz

/-!
# The periodic logistic equation: global attraction (internal)

Lam–Lou §2.3, the logistic equation (2.36) divided by `τ`, on the axis `x_1 = 0` of the
competition system.

* `NeuSys.posHyp`: the hypotheses of the strong positivity lemma (`IsCompSol.pos`,
  `IsCompSol.compete_strong`) for the Neumann data of species `i`, with an arbitrarily large
  coefficient bound `Λ` (from `Ch02Eig.exists_posHyp`);
* `NeuSys.pmap_pos`: data in `D` with `x_i ≢ 0` give `pmap x_i > 0` on `Ω̄` (Hüska);
* `exists_tendsto_of_monotone`, `tendsto_of_le_of_le_cmap`: monotone convergence and the
  squeeze in `C(X, ℝ)`;
* `NeuSys.exists_fix_of_mono`: a nondecreasing bounded axis orbit converges to a fixed point;
* `NeuSys.tendsto_fix` (**global attraction**, `σ_0 > 0`, `μ < 0`): there is a fixed point
  `(θ, 0) ∈ D` with `θ > 0` on `Ω̄`, and every axis orbit with nonzero data converges to it in
  `C(Ω̄)²`. After one period the datum is `≥ εφ(·, 0)`; the orbit is squeezed between the
  nondecreasing orbit of `εφ(·, 0)` and the nonincreasing orbit of a large constant, whose limits
  are positive fixed points, equal to `θ` by `fix_unique`.

## Main statements

* `ReactionDiffusionLib.LamLou.Internal.Ch02Sys2.NeuSys.posHyp`
* `ReactionDiffusionLib.LamLou.Internal.Ch02Sys2.NeuSys.pmap_pos`
* `ReactionDiffusionLib.LamLou.Internal.Ch02Sys2.NeuSys.tendsto_fix`
-/

@[expose] public section

noncomputable section

namespace ReactionDiffusionLib.LamLou.Internal.Ch02Sys2

open MeasureTheory Set Filter Topology TauCeti TauCeti.PDE
open ReactionDiffusionLib.LamLou.Internal.Ch02Evol ReactionDiffusionLib.LamLou.Internal.Ch03Per
open ReactionDiffusionLib.LamLou.Internal.Ch02Param ReactionDiffusionLib.LamLou.Internal.Ch02Eig
open ReactionDiffusionLib.LamLou.Internal.Ch02Sys
open scoped RealInnerProductSpace

variable {N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin N))} {d : Fin 2 → ℝ} {hN : 0 < N}

/-- **Monotone sequences in compact sets of `C(X, ℝ)` converge** (mirror of
`exists_tendsto_of_antitone`). -/
theorem exists_tendsto_of_monotone {X : Type*} [MetricSpace X] [CompactSpace X]
    {f : ℕ → C(X, ℝ)} {K : Set C(X, ℝ)} (hK : IsCompact K) (hf : ∀ n, f n ∈ K)
    (hmono : ∀ n x, f n x ≤ f (n + 1) x) :
    ∃ g ∈ K, Tendsto f atTop (𝓝 g) ∧ ∀ n x, f n x ≤ g x := by
  obtain ⟨g, hgK, hlim, hle⟩ := exists_tendsto_of_antitone (f := fun n => -f n) hK.neg
    (fun n => Set.neg_mem_neg.2 (hf n)) (fun n x => by
      simp only [ContinuousMap.neg_apply]
      linarith [hmono n x])
  refine ⟨-g, Set.mem_neg.1 hgK, ?_, fun n x => ?_⟩
  · have h := hlim.neg
    simpa using h
  · have h := hle n x
    simp only [ContinuousMap.neg_apply] at h ⊢
    linarith

/-- **Squeeze in `C(X, ℝ)`.** -/
theorem tendsto_of_le_of_le_cmap {X : Type*} [TopologicalSpace X] [CompactSpace X]
    {a b c : ℕ → C(X, ℝ)} {g : C(X, ℝ)} (ha : Tendsto a atTop (𝓝 g))
    (hc : Tendsto c atTop (𝓝 g)) (hab : ∀ n x, a n x ≤ b n x) (hbc : ∀ n x, b n x ≤ c n x) :
    Tendsto b atTop (𝓝 g) := by
  rw [tendsto_iff_dist_tendsto_zero] at ha hc ⊢
  have hm : Tendsto (fun n => max (dist (a n) g) (dist (c n) g)) atTop (𝓝 0) := by
    simpa using ha.max hc
  refine squeeze_zero (fun _ => dist_nonneg) (fun n => ?_) hm
  refine (ContinuousMap.dist_le (le_max_of_le_left dist_nonneg)).2 fun x => ?_
  have h1 := ContinuousMap.dist_apply_le_dist (f := a n) (g := g) x
  have h2 := ContinuousMap.dist_apply_le_dist (f := c n) (g := g) x
  rw [Real.dist_eq] at h1 h2 ⊢
  have e1 := hab n x
  have e2 := hbc n x
  rcases le_total (g x) (b n x) with h | h
  · rw [abs_of_nonneg (by linarith)]
    rw [abs_le] at h2
    exact le_max_of_le_right (by linarith [h2.2])
  · rw [abs_of_nonpos (by linarith)]
    rw [abs_le] at h1
    exact le_max_of_le_left (by linarith [h1.1])

namespace NeuSys

variable (P : NeuSys hN Ω d) {σ : Fin 2 → ℝ} {m : EuclideanSpace ℝ (Fin N) × ℝ → ℝ}

/-- **Hypotheses of strong positivity for the Neumann data of species `i`**, with a coefficient
bound `Λ ≥ L`. -/
theorem posHyp (hΩ : IsSmoothConnectedDomain Ω) (i : Fin 2) (hd : 0 < d i) {T : ℝ}
    (hT : 0 < T) (L : ℝ) :
    ∃ (lam0 Λ κ : ℝ) (ω : ℝ → ℝ), 0 < lam0 ∧ 0 < κ ∧ L ≤ Λ ∧ Tendsto ω (𝓝[>] 0) (𝓝 0) ∧
      (∀ X ∈ Ω ×ˢ Ioo 0 T, ∀ ξ : EuclideanSpace ℝ (Fin N),
        lam0 * ‖ξ‖ ^ 2 ≤ ∑ a, ∑ b, constA N (d i) X a b * ξ a * ξ b) ∧
      (∀ X ∈ Ω ×ˢ Ioo 0 T, (∀ a b, |constA N (d i) X a b| ≤ Λ) ∧
        ‖(0 : EuclideanSpace ℝ (Fin N) × ℝ → EuclideanSpace ℝ (Fin N)) X‖ ≤ Λ) ∧
      (∀ a b, AEStronglyMeasurable (fun X => constA N (d i) X a b)
        (volume.restrict (Ω ×ˢ Ioo 0 T))) ∧
      (∀ a, AEStronglyMeasurable
        (fun X => (0 : EuclideanSpace ℝ (Fin N) × ℝ → EuclideanSpace ℝ (Fin N)) X a)
        (volume.restrict (Ω ×ˢ Ioo 0 T))) ∧
      (∀ X ∈ frontier Ω ×ˢ Ioc 0 T,
        κ * ‖ptOf (P.β i) X‖ ≤ ⟪ptOf (P.β i) X, -inwardUnitNormal Ω X.1⟫ ∧
          κ ≤ ‖ptOf (P.β i) X‖ ∧ 0 ≤ p0Of (P.γ i) X ∧
          p0Of (P.γ i) X ≤ Λ * ⟪ptOf (P.β i) X, -inwardUnitNormal Ω X.1⟫) ∧
      ∀ X ∈ frontier Ω ×ˢ Ioc 0 T, ∀ Y ∈ frontier Ω ×ˢ Ioc 0 T,
        ‖ptOf (P.β i) X - ptOf (P.β i) Y‖ ≤ ω (dist X Y) ∧
          |p0Of (P.γ i) X - p0Of (P.γ i) Y| ≤ ω (dist X Y) := by
  obtain ⟨Ln, hLn⟩ := DiffusionDependence.exists_lipschitzOnWith_neg_inwardUnitNormal hΩ
  have hp : ∃ θ L : ℝ, 1 / 2 < θ ∧ θ ≤ 1 ∧ ∀ x ∈ frontier Ω, ∀ y ∈ frontier Ω, ∀ t s : ℝ,
      ‖(fun X : EuclideanSpace ℝ (Fin N) × ℝ => -inwardUnitNormal Ω X.1) (x, t) -
          (fun X : EuclideanSpace ℝ (Fin N) × ℝ => -inwardUnitNormal Ω X.1) (y, s)‖ ≤
        L * (dist x y + |t - s| ^ θ) ∧
      |(0 : EuclideanSpace ℝ (Fin N) × ℝ → ℝ) (x, t) - (0 : EuclideanSpace ℝ (Fin N) × ℝ → ℝ)
          (y, s)| ≤ L * (dist x y + |t - s| ^ θ) := by
    refine ⟨1, Ln, by norm_num, le_rfl, fun x hx y hy t s => ⟨?_, ?_⟩⟩
    · have h1 := hLn.norm_sub_le hx hy
      have h2 : 0 ≤ |t - s| ^ (1 : ℝ) := Real.rpow_nonneg (abs_nonneg _) _
      calc _ ≤ (Ln : ℝ) * dist x y := by simpa [dist_eq_norm] using h1
        _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) Ln.2
    · simp only [Pi.zero_apply, sub_zero, abs_zero]
      exact mul_nonneg Ln.2 (add_nonneg dist_nonneg (Real.rpow_nonneg (abs_nonneg _) _))
  obtain ⟨lam0, Λ₀, κ, ω, hlam0, hκ, hω, hell, hbd, ham, hbm, -, hobl, hmod⟩ :=
    exists_posHyp hN (neumann_setting_const hΩ hd hT 0) (fun _ _ _ => ⟨rfl, rfl, rfl⟩)
      (fun _ _ _ => ⟨rfl, rfl⟩) hp (pt := ptOf (P.β i)) (p0t := p0Of (P.γ i))
      (fun X hX => P.heq i X hX)
  rw [symmT_constA] at hell hbd ham
  refine ⟨lam0, max Λ₀ L, κ, ω, hlam0, hκ, le_max_right _ _, hω, hell, fun X hX => ?_, ham, hbm,
    fun X hX => ?_, hmod⟩
  · obtain ⟨h1, h2, -⟩ := hbd X hX
    exact ⟨fun a b => (h1 a b).trans (le_max_left _ _), h2.trans (le_max_left _ _)⟩
  · obtain ⟨h1, h2, h3, h4⟩ := hobl X hX
    have hin : 0 ≤ ⟪ptOf (P.β i) X, -inwardUnitNormal Ω X.1⟫ :=
      le_trans (mul_nonneg hκ.le (norm_nonneg _)) h1
    exact ⟨h1, h2, h3, h4.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hin)⟩

/-- **Strong positivity of the period map**: `x ∈ D`, `x_i ≢ 0` ⇒ `pmap x_i > 0` on `Ω̄`. -/
theorem pmap_pos (hΩ : IsSmoothConnectedDomain Ω) (hc : CompCoef Ω σ m) (i : Fin 2)
    (hd : 0 < d i) {x : Fin 2 → C(closure Ω, ℝ)} (hx : x ∈ P.D) (hne : x i ≠ 0) :
    ∀ y, 0 < P.pmap σ m x i y := by
  obtain ⟨R, hR0, hmR, hxR⟩ := P.exists_bound hc x
  obtain ⟨u, hu, hu0, hb⟩ := P.exists_sol' hc le_rfl hR0 hmR hx
    (fun i y => (le_abs_self _).trans (hxR i y))
  obtain ⟨lam0, Λ, κ, ω, hlam0, hκ, hΛ, hω, hell, hbd, ham, hbm, hobl, hmod⟩ :=
    P.posHyp hΩ i hd one_pos (|σ i| * (3 * |R|))
  have o := bound_open hmR hb
  obtain ⟨y₀, hy₀⟩ := exists_ne_zero_of_ne hne
  have hpos := IsCompSol.pos (a := fun i => constA N (d i))
    (b := fun _ => (0 : EuclideanSpace ℝ (Fin N) × ℝ → EuclideanSpace ℝ (Fin N)))
    (p := fun i => ptOf (P.β i)) (p0 := fun i => p0Of (P.γ i)) (σ := σ) (m := m) (T := 1)
    (u := u) hΩ one_pos hlam0 hκ ω hω i hell hbd ham hbm hobl hmod
    (hc.cont.mono (prod_mono subset_rfl (subset_univ _))) hu
    (fun X hX => ⟨(o X hX).1, (o X hX).2.1⟩) hΛ
    (fun z hz => by rw [hu0 i ⟨z, hz⟩]; exact (P.mem_D.1 hx i).2 _)
    ⟨y₀, y₀.2, by rw [hu0 i y₀]; exact hy₀⟩
  intro y
  rw [P.pmap_eq hc hx le_rfl hu hu0 hb i y]
  exact hpos y y.2 1 ⟨zero_lt_one, le_rfl⟩

variable [CompactSpace (closure Ω)]

/-- **A nondecreasing bounded axis orbit converges to a fixed point.** -/
theorem exists_fix_of_mono (hc : CompCoef Ω σ m) {M : ℝ} (hM : 0 ≤ M)
    (hmM : ∀ X ∈ closure Ω ×ˢ (univ : Set ℝ), |m X| ≤ M) {x₀ : Fin 2 → C(closure Ω, ℝ)}
    (hx₀ : x₀ ∈ P.D) (hx₀1 : x₀ 1 = 0) (hx₀M : ∀ i y, x₀ i y ≤ M)
    (hup : ∀ y, x₀ 0 y ≤ P.pmap σ m x₀ 0 y) :
    ∃ θ : C(closure Ω, ℝ), (![θ, 0] : Fin 2 → C(closure Ω, ℝ)) ∈ P.D ∧
      P.pmap σ m ![θ, 0] = ![θ, 0] ∧
      Tendsto (fun n => (P.pmap σ m)^[n] x₀) atTop (𝓝 ![θ, 0]) ∧
      ∀ n y, (P.pmap σ m)^[n] x₀ 0 y ≤ θ y := by
  set X : ℕ → Fin 2 → C(closure Ω, ℝ) := fun n => (P.pmap σ m)^[n] x₀ with hX
  have hXD : ∀ n, X n ∈ P.D := P.iter_mem hc hx₀
  have hX1 : ∀ n, X n 1 = 0 := P.iter_snd hc hx₀ hx₀1
  have hXM : ∀ n, ∀ i y, X n i y ≤ M := P.iter_le hc hx₀ hM hmM hx₀M
  have hsucc : ∀ n, X (n + 1) = P.pmap σ m (X n) := fun n => Function.iterate_succ_apply' _ _ _
  have hinc : ∀ n y, X n 0 y ≤ X (n + 1) 0 y := by
    intro n
    induction n with
    | zero => intro y; simpa [hX] using hup y
    | succ n ih =>
      intro y
      calc X (n + 1) 0 y = P.pmap σ m (X n) 0 y := by rw [hsucc]
        _ ≤ P.pmap σ m (X (n + 1)) 0 y :=
          ((P.pmap_compete hc (hXD (n + 1)) (hXD n) ih (fun z => by rw [hX1 n, hX1 (n + 1)]))
            y).1
        _ = X (n + 1 + 1) 0 y := by rw [hsucc (n + 1), hsucc n]
  obtain ⟨Kc, -, hK⟩ := P.pmap_holder 0
  set Kb := holderBall (closure Ω) (Real.exp (P.k 0 * 1) * (|M| + |σ 0| * (3 * M ^ 2) * 1))
    (Kc * (|M| + |σ 0| * (3 * M ^ 2))) (2 / 3) with hKb
  have hKbc : IsCompact Kb := isCompact_holderBall (by norm_num)
  have hmem : ∀ n, X (n + 1) 0 ∈ Kb := fun n => by
    rw [hsucc n]; exact hK σ m hc M hM hmM (X n) (hXD n) (hXM n)
  obtain ⟨θ, -, hθlim, hθle⟩ := exists_tendsto_of_monotone hKbc hmem fun n y => hinc (n + 1) y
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
  obtain ⟨z, hzD, hz⟩ := P.exists_lim hc hXD hlim
  have hz' : Tendsto (fun n => P.pmap σ m (X n)) atTop (𝓝 z₀) := by
    simp_rw [← hsucc]; exact hlim1
  have hzz : z = z₀ := tendsto_nhds_unique hz hz'
  rw [hzz] at hzD
  have hfix : P.pmap σ m z₀ = z₀ := tendsto_nhds_unique (P.pmap_tendsto hc hXD hzD hlim) hz'
  refine ⟨θ, hzD, hfix, hlim, fun n y => ?_⟩
  exact (hinc n y).trans (hθle n y)

/-- **Global attraction of the positive periodic state** (`σ_0 > 0`, instability of `0`:
`μ < 0`). See the module docstring. -/
theorem tendsto_fix (hΩ : IsSmoothConnectedDomain Ω) (hd : 0 < d 0) (hσ0 : 0 < σ 0)
    (hc : CompCoef Ω σ m) {μ : ℝ} (hμ : μ < 0) {φ : EuclideanSpace ℝ (Fin N) × ℝ → ℝ}
    (hφ : LamLou.IsPeriodicParabolicStrongSolution Ω 1 (constA N (d 0)) 0 (fun X => σ 0 * m X)
      (fun X => -inwardUnitNormal Ω X.1) 0 φ (fun X => μ * φ X))
    (hφpos : ∀ X ∈ closure Ω ×ˢ Icc 0 1, 0 < φ X) :
    ∃ θ : C(closure Ω, ℝ), (![θ, 0] : Fin 2 → C(closure Ω, ℝ)) ∈ P.D ∧
      P.pmap σ m ![θ, 0] = ![θ, 0] ∧ (∀ y, 0 < θ y) ∧
      ∀ x ∈ P.D, x 1 = 0 → x 0 ≠ 0 →
        Tendsto (fun n => (P.pmap σ m)^[n] x) atTop (𝓝 ![θ, 0]) := by
  obtain ⟨θ, hθD, hθfix, ε₀, hε₀, hθφ⟩ := P.exists_pos_fix hc hμ hφ hφpos
  have hθpos : ∀ y, 0 < θ y := fun y =>
    lt_of_lt_of_le (mul_pos hε₀ (hφpos _ ⟨y.2, le_rfl, zero_le_one⟩)) (hθφ y)
  have hθne : θ ≠ 0 := by
    intro h
    obtain ⟨y⟩ : Nonempty (closure Ω) :=
      ⟨⟨_, subset_closure (isSmoothConnectedDomain_iff.mp hΩ).2.nonempty.some_mem⟩⟩
    have := hθpos y
    rw [h, ContinuousMap.zero_apply] at this
    exact lt_irrefl _ this
  refine ⟨θ, hθD, hθfix, hθpos, fun x hx hx1 hx0 => ?_⟩
  -- one period
  set y₁ := P.pmap σ m x with hy₁
  have hy₁D : y₁ ∈ P.D := P.pmap_mem hc hx
  have hy₁1 : y₁ 1 = 0 := P.pmap_snd_eq_zero hc hx hx1
  have hy₁pos : ∀ y, 0 < y₁ 0 y := P.pmap_pos hΩ hc 0 hd hx hx0
  -- bounds
  obtain ⟨R, hR0, hmR, hxR⟩ := P.exists_bound hc ![x 0, θ]
  have hx0R : ∀ i y, x i y ≤ R := fun i y => by
    fin_cases i
    · exact (le_abs_self _).trans (by simpa using hxR 0 y)
    · simp [hx1, hR0]
  have hy₁R : ∀ i y, y₁ i y ≤ R := fun i y => (P.pmap_le hc hx hR0 hmR hx0R i y).2
  have hθR : ∀ y, θ y ≤ R := fun y => (le_abs_self _).trans (by simpa using hxR 1 y)
  -- `δ ≤ y₁`
  obtain ⟨δ, hδ, hδle⟩ : ∃ δ : ℝ, 0 < δ ∧ ∀ y, δ ≤ y₁ 0 y := by
    rcases isEmpty_or_nonempty (closure Ω) with h | h
    · exact ⟨1, one_pos, fun y => (IsEmpty.false y).elim⟩
    · obtain ⟨y₀, -, hy₀⟩ := isCompact_univ.exists_isMinOn univ_nonempty
        (y₁ 0).continuous.continuousOn
      exact ⟨y₁ 0 y₀, hy₁pos y₀, fun y => hy₀ (mem_univ y)⟩
  -- the subsolution `εφ₀`
  obtain ⟨φ₀, hφ₀, -, hlow⟩ := P.exists_lower hc hφ hφpos
  have hφc : ContinuousOn φ (closure Ω ×ˢ Icc 0 1) := hφ.2.1.1
  obtain ⟨Cφ, hCφ⟩ := (P.isCompact_closure.prod isCompact_Icc).exists_bound_of_continuousOn hφc
  set C := max Cφ 1 with hC
  have hC1 : 0 < C := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hφC : ∀ X ∈ closure Ω ×ˢ Icc 0 1, φ X ≤ C := fun X hX => by
    have := hCφ X hX
    rw [Real.norm_eq_abs] at this
    exact ((le_abs_self _).trans this).trans (le_max_left _ _)
  have hden : 0 < (|σ 0| + 1) * C := by positivity
  set ε := min (δ / C) ((-μ) / ((|σ 0| + 1) * C)) with hε
  have hεpos : 0 < ε := lt_min (div_pos hδ hC1) (div_pos (by linarith) hden)
  have hεC : ε * C ≤ δ := by
    have := min_le_left (δ / C) ((-μ) / ((|σ 0| + 1) * C))
    rw [← hε, le_div_iff₀ hC1] at this
    exact this
  have hεC' : ε * ((|σ 0| + 1) * C) ≤ -μ := by
    have := min_le_right (δ / C) ((-μ) / ((|σ 0| + 1) * C))
    rw [← hε, le_div_iff₀ hden] at this
    exact this
  have hsm : ∀ X ∈ closure Ω ×ˢ Icc 0 1, σ 0 * (ε * φ X) ≤ -μ := fun X hX => by
    have h1 := hφC X hX
    have h3 : σ 0 * (ε * φ X) ≤ σ 0 * (ε * C) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1 hεpos.le) hσ0.le
    have h4 : 0 ≤ ε * C := by positivity
    have h5 : σ 0 ≤ |σ 0| := le_abs_self _
    nlinarith
  obtain ⟨hxεD, hxεle⟩ := hlow ε hεpos hsm
  set xε : Fin 2 → C(closure Ω, ℝ) := ![ε • φ₀, 0] with hxε
  have hxε1 : xε 1 = 0 := by simp [hxε]
  have hxε0 : ∀ y, xε 0 y = ε * φ₀ y := fun y => by simp [hxε]
  have hxεy : ∀ y, xε 0 y ≤ y₁ 0 y := fun y => by
    rw [hxε0, hφ₀]
    have h1 := hφC ((y : EuclideanSpace ℝ (Fin N)), 0) ⟨y.2, le_rfl, zero_le_one⟩
    have : ε * φ ((y : EuclideanSpace ℝ (Fin N)), 0) ≤ ε * C :=
      mul_le_mul_of_nonneg_left h1 hεpos.le
    linarith [hδle y]
  have hxεR : ∀ i y, xε i y ≤ R := fun i y => by
    fin_cases i
    · exact (hxεy y).trans (hy₁R 0 y)
    · simp [hxε, hR0]
  -- the lower orbit
  obtain ⟨θl, hθlD, hθlfix, hθllim, hθlle⟩ := P.exists_fix_of_mono hc hR0 hmR hxεD hxε1 hxεR
    (fun y => by rw [hxε0]; exact hxεle y)
  have hθlne : θl ≠ 0 := by
    intro h
    obtain ⟨y⟩ : Nonempty (closure Ω) :=
      ⟨⟨_, subset_closure (isSmoothConnectedDomain_iff.mp hΩ).2.nonempty.some_mem⟩⟩
    have h1 := hθlle 0 y
    rw [h, ContinuousMap.zero_apply, Function.iterate_zero_apply, hxε0, hφ₀] at h1
    have := mul_pos hεpos (hφpos ((y : EuclideanSpace ℝ (Fin N)), 0) ⟨y.2, le_rfl, zero_le_one⟩)
    linarith
  have hθl : θl = θ := P.fix_unique hΩ hd hσ0 hc hθlD hθD hθlfix hθfix hθlne hθne
  -- the upper orbit
  obtain ⟨θp, hθpD, hθpfix, -, hθplim, -⟩ := P.exists_upper_fix hc hR0 hmR
  have hθθp := P.fix_le_upper hc hθD hθfix hR0 hθR hθplim
  have hθpne : θp ≠ 0 := by
    intro h
    obtain ⟨y⟩ : Nonempty (closure Ω) :=
      ⟨⟨_, subset_closure (isSmoothConnectedDomain_iff.mp hΩ).2.nonempty.some_mem⟩⟩
    have := hθθp y
    rw [h, ContinuousMap.zero_apply] at this
    linarith [hθpos y]
  have hθp : θp = θ := P.fix_unique hΩ hd hσ0 hc hθpD hθD hθpfix hθfix hθpne hθne
  -- the squeeze
  set xM : Fin 2 → C(closure Ω, ℝ) := ![ContinuousMap.const (closure Ω) R, 0] with hxM
  have hxMD : xM ∈ P.D := P.const_axis_mem_D hR0
  have hlo := P.iter_le_of_le hc hy₁D hxεD hy₁1 hxεy
  have hhi := P.iter_le_of_le hc hxMD hy₁D (by simp [hxM]) (fun z => by simpa [hxM] using hy₁R 0 z)
  have h0lim : Tendsto (fun n => (P.pmap σ m)^[n] y₁ 0) atTop (𝓝 θ) := by
    have hl : Tendsto (fun n => (P.pmap σ m)^[n] xε 0) atTop (𝓝 θ) := by
      have := ((continuous_apply 0).tendsto _).comp hθllim
      simpa [Function.comp_def, hθl] using this
    have hu : Tendsto (fun n => (P.pmap σ m)^[n] xM 0) atTop (𝓝 θ) := by
      have := ((continuous_apply 0).tendsto _).comp hθplim
      simpa [Function.comp_def, hθp] using this
    exact tendsto_of_le_of_le_cmap hl hu (fun n y => hlo n y) (fun n y => hhi n y)
  have hlimy : Tendsto (fun n => (P.pmap σ m)^[n] y₁) atTop (𝓝 ![θ, 0]) := by
    refine tendsto_pi_nhds.2 fun i => ?_
    fin_cases i
    · exact h0lim
    · change Tendsto (fun n => (P.pmap σ m)^[n] y₁ 1) atTop (𝓝 0)
      simp only [P.iter_snd hc hy₁D hy₁1]
      exact tendsto_const_nhds
  refine (tendsto_add_atTop_iff_nat 1).1 ?_
  simpa only [Function.iterate_succ_apply, hy₁] using hlimy

end NeuSys

end ReactionDiffusionLib.LamLou.Internal.Ch02Sys2

end
