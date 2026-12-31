/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.LamLou.Internal.Ch02Dyn.Swap
public import ReactionDiffusionLib.LamLou.Internal.Ch02Dyn.Super

/-!
# The competitive sandwich: global attraction of a semi-trivial state (internal)

Lam–Lou §2.3, system (2.35) divided by `τ`; the argument does not use
Appendix E. Standing hypotheses (`σ_i > 0`, `d_i > 0`):

* `(θ, 0)`, `θ ≠ 0`, is a fixed point of the period map, with periodic extension `Θ`;
* `ψ > 0` is a periodic eigenfunction of `ψ_t − d_1Δψ − σ_1 (m − Θ) ψ = μ ψ`, `μ < 0`
  (instability of `(Θ, 0)` for the second species);
* no coexistence: every fixed point in `D` has a vanishing component.

Results.

* `iter_compete`: iterates preserve the competitive order;
* `exists_fix_of_kanti`: an orbit that starts `K`-decreasing converges to a fixed point;
* `upper_point`: the points `z = (a_k, δψ(·, 0))`, `a_k` the axis orbit of a large constant `M`
  (decreasing to `θ`), are `K`-super for large `k` and small `δ`; their orbits converge to a
  fixed point `(0, g)` with `g ≥ δψ(·, 0)` (no coexistence);
* `exists_snd_state`: there is a fixed point `(0, θ_v)`, `θ_v > 0`;
* `tendsto_lower`: the orbit of `(0, M)` converges to `(0, θ_v)` (uniqueness on the axis,
  `fix_unique_snd`);
* `eventually_close` (**the sandwich**, for any sequence `f n` of pairs of functions that is
  compared with the period map as the values `u(·, n)` of a solution are): `f n → (0, θ_v)`
  uniformly. It serves both the period map (`tendsto_snd_state`) and continuous-time solutions
  (`Traj`);
* `tendsto_snd_state` (**global attraction**): every orbit with both components nonzero converges to
  `(0, θ_v)` in `C(Ω̄)²`.

## Main statements

* `ReactionDiffusionLib.LamLou.Internal.Ch02Sys2.NeuSys.exists_snd_state`
* `ReactionDiffusionLib.LamLou.Internal.Ch02Sys2.NeuSys.eventually_close`
* `ReactionDiffusionLib.LamLou.Internal.Ch02Sys2.NeuSys.tendsto_snd_state`
-/

@[expose] public section

noncomputable section

namespace ReactionDiffusionLib.LamLou.Internal.Ch02Sys2

open MeasureTheory Set Filter Topology TauCeti TauCeti.PDE
open ReactionDiffusionLib.LamLou.Internal.Ch02Evol ReactionDiffusionLib.LamLou.Internal.Ch03Per
open ReactionDiffusionLib.LamLou.Internal.Ch02Param ReactionDiffusionLib.LamLou.Internal.Ch02Eig
open ReactionDiffusionLib.LamLou.Internal.Ch02Sys ReactionDiffusionLib.LamLou.Internal.Ch02Dyn

variable {N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin N))} {d : Fin 2 → ℝ} {hN : 0 < N}

/-- Pointwise values are controlled by the distance in `C(Ω̄)²`. -/
theorem abs_sub_le_dist_pi {X : Type*} [TopologicalSpace X] [CompactSpace X]
    (x g : Fin 2 → C(X, ℝ)) (i : Fin 2) (y : X) : |x i y - g i y| ≤ dist x g := by
  rw [← Real.dist_eq]
  exact (ContinuousMap.dist_apply_le_dist y).trans (dist_le_pi_dist x g i)

/-- A positive continuous function on a compact space has a positive lower bound. -/
theorem exists_pos_le {X : Type*} [TopologicalSpace X] [CompactSpace X] {g : C(X, ℝ)}
    (hg : ∀ y, 0 < g y) : ∃ c : ℝ, 0 < c ∧ ∀ y, c ≤ g y := by
  rcases isEmpty_or_nonempty X with h | h
  · exact ⟨1, one_pos, fun y => (IsEmpty.false y).elim⟩
  · obtain ⟨y₀, -, hy₀⟩ := isCompact_univ.exists_isMinOn univ_nonempty g.continuous.continuousOn
    exact ⟨g y₀, hg y₀, fun y => hy₀ (mem_univ y)⟩

theorem nonempty_closure (hΩ : IsSmoothConnectedDomain Ω) : Nonempty (closure Ω) :=
  ⟨⟨_, subset_closure (isSmoothConnectedDomain_iff.mp hΩ).2.nonempty.some_mem⟩⟩

theorem ne_zero_of_pos (hΩ : IsSmoothConnectedDomain Ω) {g : C(closure Ω, ℝ)} {h : closure Ω → ℝ}
    (hh : ∀ y, 0 < h y) (hle : ∀ y, h y ≤ g y) : g ≠ 0 := by
  intro hg
  obtain ⟨y⟩ := nonempty_closure hΩ
  have := hle y
  rw [hg, ContinuousMap.zero_apply] at this
  linarith [hh y]

namespace NeuSys

variable (P : NeuSys hN Ω d) {σ : Fin 2 → ℝ} {m : EuclideanSpace ℝ (Fin N) × ℝ → ℝ}

/-- **Iterates preserve the competitive order.** -/
theorem iter_compete (hc : CompCoef Ω σ m) {x x' : Fin 2 → C(closure Ω, ℝ)} (hx : x ∈ P.D)
    (hx' : x' ∈ P.D) (h0 : ∀ y, x' 0 y ≤ x 0 y) (h1 : ∀ y, x 1 y ≤ x' 1 y) (n : ℕ) :
    ∀ y, (P.pmap σ m)^[n] x' 0 y ≤ (P.pmap σ m)^[n] x 0 y ∧
      (P.pmap σ m)^[n] x 1 y ≤ (P.pmap σ m)^[n] x' 1 y := by
  induction n with
  | zero => exact fun y => ⟨h0 y, h1 y⟩
  | succ n ih =>
    intro y
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact P.pmap_compete hc (P.iter_mem hc hx n) (P.iter_mem hc hx' n) (fun z => (ih z).1)
      (fun z => (ih z).2) y

/-- The axis orbit of a large constant is nonincreasing. -/
theorem iter_const_anti (hc : CompCoef Ω σ m) {M : ℝ} (hM : 0 ≤ M)
    (hmM : ∀ X ∈ closure Ω ×ˢ (univ : Set ℝ), |m X| ≤ M) (n : ℕ) (y : closure Ω) :
    (P.pmap σ m)^[n + 1] ![ContinuousMap.const (closure Ω) M, 0] 0 y ≤
      (P.pmap σ m)^[n] ![ContinuousMap.const (closure Ω) M, 0] 0 y := by
  set xM : Fin 2 → C(closure Ω, ℝ) := ![ContinuousMap.const (closure Ω) M, 0] with hxM
  have hxMD : xM ∈ P.D := P.const_axis_mem_D hM
  have hxMR : ∀ i y, xM i y ≤ M := fun i y => by fin_cases i <;> simp [hxM, hM]
  rw [Function.iterate_succ_apply]
  exact P.iter_le_of_le hc hxMD (P.pmap_mem hc hxMD) (by simp [hxM])
    (fun z => by simpa [hxM] using (P.pmap_le hc hxMD hM hmM hxMR 0 z).2) n y

variable [CompactSpace (closure Ω)]

/-- **An orbit that starts `K`-decreasing converges to a fixed point.** -/
theorem exists_fix_of_kanti (hc : CompCoef Ω σ m) {M : ℝ} (hM : 0 ≤ M)
    (hmM : ∀ X ∈ closure Ω ×ˢ (univ : Set ℝ), |m X| ≤ M) {z : Fin 2 → C(closure Ω, ℝ)}
    (hz : z ∈ P.D) (hzM : ∀ i y, z i y ≤ M) (h0 : ∀ y, P.pmap σ m z 0 y ≤ z 0 y)
    (h1 : ∀ y, z 1 y ≤ P.pmap σ m z 1 y) :
    ∃ g ∈ P.D, P.pmap σ m g = g ∧ Tendsto (fun n => (P.pmap σ m)^[n] z) atTop (𝓝 g) ∧
      ∀ n y, (P.pmap σ m)^[n] z 1 y ≤ g 1 y := by
  set X : ℕ → Fin 2 → C(closure Ω, ℝ) := fun n => (P.pmap σ m)^[n] z with hX
  have hXD : ∀ n, X n ∈ P.D := P.iter_mem hc hz
  have hXM : ∀ n, ∀ i y, X n i y ≤ M := P.iter_le hc hz hM hmM hzM
  have hsucc : ∀ n, X (n + 1) = P.pmap σ m (X n) := fun n => Function.iterate_succ_apply' _ _ _
  have hmono : ∀ n y, X (n + 1) 0 y ≤ X n 0 y ∧ X n 1 y ≤ X (n + 1) 1 y := by
    intro n
    induction n with
    | zero => intro y; simpa [hX] using And.intro (h0 y) (h1 y)
    | succ n ih =>
      intro y
      have := (P.pmap_compete hc (hXD n) (hXD (n + 1)) (fun w => (ih w).1)
        (fun w => (ih w).2)) y
      simpa only [← hsucc] using this
  obtain ⟨Kc0, -, hK0⟩ := P.pmap_holder 0
  obtain ⟨Kc1, -, hK1⟩ := P.pmap_holder 1
  have hm0 : ∀ n, X (n + 1) 0 ∈ holderBall (closure Ω)
      (Real.exp (P.k 0 * 1) * (|M| + |σ 0| * (3 * M ^ 2) * 1))
      (Kc0 * (|M| + |σ 0| * (3 * M ^ 2))) (2 / 3) := fun n => by
    rw [hsucc n]; exact hK0 σ m hc M hM hmM (X n) (hXD n) (hXM n)
  have hm1 : ∀ n, X (n + 1) 1 ∈ holderBall (closure Ω)
      (Real.exp (P.k 1 * 1) * (|M| + |σ 1| * (3 * M ^ 2) * 1))
      (Kc1 * (|M| + |σ 1| * (3 * M ^ 2))) (2 / 3) := fun n => by
    rw [hsucc n]; exact hK1 σ m hc M hM hmM (X n) (hXD n) (hXM n)
  obtain ⟨g0, -, hg0, -⟩ := exists_tendsto_of_antitone (isCompact_holderBall (by norm_num)) hm0
    fun n y => (hmono (n + 1) y).1
  obtain ⟨g1, -, hg1, hg1le⟩ := exists_tendsto_of_monotone (isCompact_holderBall (by norm_num))
    hm1 fun n y => (hmono (n + 1) y).2
  set g : Fin 2 → C(closure Ω, ℝ) := ![g0, g1] with hg
  have hlim1 : Tendsto (fun n => X (n + 1)) atTop (𝓝 g) := by
    refine tendsto_pi_nhds.2 fun i => ?_
    fin_cases i
    · exact hg0
    · exact hg1
  have hlim : Tendsto X atTop (𝓝 g) := (tendsto_add_atTop_iff_nat 1).1 hlim1
  obtain ⟨w, hwD, hw⟩ := P.exists_lim hc hXD hlim
  have hw' : Tendsto (fun n => P.pmap σ m (X n)) atTop (𝓝 g) := by
    simp_rw [← hsucc]; exact hlim1
  have hwg : w = g := tendsto_nhds_unique hw hw'
  rw [hwg] at hwD
  have hfix : P.pmap σ m g = g := tendsto_nhds_unique (P.pmap_tendsto hc hXD hwD hlim) hw'
  exact ⟨g, hwD, hfix, hlim, fun n y => (hmono n y).2.trans (hg1le n y)⟩

/-- **The upper point of the sandwich.** See the module docstring. -/
theorem upper_point (hΩ : IsSmoothConnectedDomain Ω) (hd : ∀ i, 0 < d i) (hσ : ∀ i, 0 < σ i)
    (hc : CompCoef Ω σ m) {θ : C(closure Ω, ℝ)}
    (hθ : (![θ, 0] : Fin 2 → C(closure Ω, ℝ)) ∈ P.D) (hθfix : P.pmap σ m ![θ, 0] = ![θ, 0])
    (hθne : θ ≠ 0) {Θ : EuclideanSpace ℝ (Fin N) × ℝ → ℝ}
    (hΘ : ∀ (T' : ℝ) (u : Fin 2 → EuclideanSpace ℝ (Fin N) × ℝ → ℝ) (B : ℝ), 1 ≤ T' →
      P.Sol σ m 0 T' u →
      (∀ i (y : closure Ω), u i (y, 0) = (![θ, 0] : Fin 2 → C(closure Ω, ℝ)) i y) →
      (∀ i, ∀ X ∈ closure Ω ×ˢ Icc 0 T', 0 ≤ u i X ∧ u i X ≤ B) →
      ∀ X ∈ closure Ω ×ˢ Icc 0 1, Θ X = u 0 X)
    {μ : ℝ} (hμ : μ < 0) {ψ : EuclideanSpace ℝ (Fin N) × ℝ → ℝ}
    (hψ : LamLou.IsPeriodicParabolicStrongSolution Ω 1 (constA N (d 1)) 0
      (fun X => σ 1 * (m X - Θ X)) (fun X => -inwardUnitNormal Ω X.1) 0 ψ (fun X => μ * ψ X))
    (hψpos : ∀ X ∈ closure Ω ×ˢ Icc 0 1, 0 < ψ X)
    (hnoco : ∀ x ∈ P.D, P.pmap σ m x = x → x 0 = 0 ∨ x 1 = 0)
    {M : ℝ} (hM : 0 ≤ M) (hmM : ∀ X ∈ closure Ω ×ˢ (univ : Set ℝ), |m X| ≤ M)
    (hθM : ∀ y, θ y ≤ M) :
    ∃ k₀ : ℕ, ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ k, k₀ ≤ k → ∀ δ : ℝ, 0 < δ → δ ≤ δ₀ →
      ∃ z ∈ P.D, z 0 = (P.pmap σ m)^[k] ![ContinuousMap.const (closure Ω) M, 0] 0 ∧
        (∀ y : closure Ω, z 1 y = δ * ψ ((y : EuclideanSpace ℝ (Fin N)), 0)) ∧
        ∃ g : C(closure Ω, ℝ), (![0, g] : Fin 2 → C(closure Ω, ℝ)) ∈ P.D ∧
          P.pmap σ m ![0, g] = ![0, g] ∧
          Tendsto (fun n => (P.pmap σ m)^[n] z) atTop (𝓝 ![0, g]) ∧
          ∀ y : closure Ω, δ * ψ ((y : EuclideanSpace ℝ (Fin N)), 0) ≤ g y := by
  obtain ⟨ψ₀, hψ₀, -, hsub⟩ := P.snd_sub hc hθ hΘ hψ hψpos
  set xM : Fin 2 → C(closure Ω, ℝ) := ![ContinuousMap.const (closure Ω) M, 0] with hxM
  have hxMD : xM ∈ P.D := P.const_axis_mem_D hM
  have hxMR : ∀ i y, xM i y ≤ M := fun i y => by fin_cases i <;> simp [hxM, hM]
  have hθ0 : ∀ y, 0 ≤ θ y := fun y => by simpa using (P.mem_D.1 hθ 0).2 y
  -- the maximal axis state is `θ`
  obtain ⟨θp, hθpD, hθpfix, -, hθplim, hθple⟩ := P.exists_upper_fix hc hM hmM
  have hθθp := P.fix_le_upper hc hθ hθfix hM hθM hθplim
  have hθpne : θp ≠ 0 := by
    intro h
    apply hθne
    ext y
    have h1 := hθθp y
    rw [h, ContinuousMap.zero_apply] at h1
    simp only [ContinuousMap.zero_apply]
    linarith [hθ0 y]
  have hθp : θp = θ := P.fix_unique hΩ (hd 0) (hσ 0) hc hθpD hθ hθpfix hθfix hθpne hθne
  rw [hθp] at hθplim hθple
  -- the constants
  set R := M + 1 with hRdef
  have hR : 0 ≤ R := by linarith
  have hmR : ∀ X ∈ closure Ω ×ˢ (univ : Set ℝ), |m X| ≤ R := fun X hX =>
    (hmM X hX).trans (by linarith)
  have hσ1 := hσ 1
  set L := lipC σ R with hLdef
  have hL : 0 < L := lipC_pos σ R
  have hden : 0 < (σ 1 + 1) * L := by positivity
  set ρ := (-μ / 2) / ((σ 1 + 1) * L) with hρdef
  have hρ : 0 < ρ := div_pos (by linarith) hden
  have hρμ : σ 1 * (ρ * L) ≤ -μ / 2 := by
    have e : ρ * ((σ 1 + 1) * L) = -μ / 2 := div_mul_cancel₀ _ hden.ne'
    have h2 : 0 ≤ ρ * L := by positivity
    nlinarith
  obtain ⟨k₀, hk₀⟩ := (Metric.tendsto_atTop.1 hθplim) ρ hρ
  have hψc : ContinuousOn ψ (closure Ω ×ˢ Icc 0 1) := hψ.2.1.1
  obtain ⟨Cψ, hCψ⟩ := (P.isCompact_closure.prod isCompact_Icc).exists_bound_of_continuousOn hψc
  set C := max Cψ 1 with hCdef
  have hC1 : 0 < C := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hψC : ∀ X ∈ closure Ω ×ˢ Icc 0 1, ψ X ≤ C := fun X hX => by
    have := hCψ X hX
    rw [Real.norm_eq_abs] at this
    exact ((le_abs_self _).trans this).trans (le_max_left _ _)
  have hden' : 0 < (σ 1 + 1) * C := by positivity
  set δ₀ := min (1 / C) ((-μ / 2) / ((σ 1 + 1) * C)) with hδ₀def
  have hδ₀ : 0 < δ₀ := lt_min (div_pos one_pos hC1) (div_pos (by linarith) hden')
  have hδ₀C : δ₀ * C ≤ 1 := by
    have := min_le_left (1 / C) ((-μ / 2) / ((σ 1 + 1) * C))
    rw [← hδ₀def, le_div_iff₀ hC1] at this
    exact this
  have hδ₀C' : δ₀ * ((σ 1 + 1) * C) ≤ -μ / 2 := by
    have := min_le_right (1 / C) ((-μ / 2) / ((σ 1 + 1) * C))
    rw [← hδ₀def, le_div_iff₀ hden'] at this
    exact this
  refine ⟨k₀, δ₀, hδ₀, fun k hk δ hδ hδδ₀ => ?_⟩
  set a := (P.pmap σ m)^[k] xM 0 with hadef
  have hkD := P.iter_mem hc hxMD k
  have ha : a ∈ P.L 0 := (P.mem_D.1 hkD 0).1
  have hθa : ∀ y, θ y ≤ a y := fun y => hθple k y
  have haθ : ∀ y, a y - θ y ≤ ρ := fun y => by
    have h1 := abs_sub_le_dist_pi ((P.pmap σ m)^[k] xM) ![θ, 0] 0 y
    have h2 := (hk₀ k hk).le
    simp only [Matrix.cons_val_zero] at h1
    exact ((le_abs_self _).trans h1).trans h2
  have haR : ∀ y, a y ≤ R := fun y => (P.iter_le hc hxMD hM hmM hxMR k 0 y).trans (by linarith)
  have hδR : ∀ X ∈ closure Ω ×ˢ Icc 0 1, δ * ψ X ≤ R := fun X hX => by
    have h1 : δ * ψ X ≤ δ₀ * C :=
      mul_le_mul hδδ₀ (hψC X hX) (hψpos X hX).le hδ₀.le
    linarith
  have hδμ : ∀ X ∈ closure Ω ×ˢ Icc 0 1, σ 1 * (δ * ψ X) ≤ -μ / 2 := fun X hX => by
    have h1 : δ * ψ X ≤ δ₀ * C :=
      mul_le_mul hδδ₀ (hψC X hX) (hψpos X hX).le hδ₀.le
    have h2 : 0 ≤ δ * ψ X := mul_nonneg hδ.le (hψpos X hX).le
    have h3 : 0 ≤ δ₀ * C := by positivity
    nlinarith
  obtain ⟨hzD, hz1⟩ := hsub a R ρ δ ha hθa haθ hρ.le hδ hR hmR haR hδR hρμ hδμ
  set z : Fin 2 → C(closure Ω, ℝ) := ![a, δ • ψ₀] with hzdef
  have hzv : ∀ y : closure Ω, z 1 y = δ * ψ ((y : EuclideanSpace ℝ (Fin N)), 0) := fun y => by
    simp [hzdef, hψ₀]
  -- `z` is `K`-super
  have hka : (P.pmap σ m)^[k] xM = ![a, 0] := by
    funext i
    fin_cases i
    · rfl
    · exact P.iter_snd hc hxMD (by simp [hxM]) k
  have hcz := P.pmap_compete hc hkD hzD (fun y => le_rfl) (fun y => by
    rw [P.iter_snd hc hxMD (by simp [hxM]) k]
    exact (P.mem_D.1 hzD 1).2 y)
  have hz0 : ∀ y, P.pmap σ m z 0 y ≤ z 0 y := fun y => by
    have h1 := (hcz y).1
    rw [← Function.iterate_succ_apply' (P.pmap σ m) k xM] at h1
    exact h1.trans (P.iter_const_anti hc hM hmM k y)
  have hzR : ∀ i y, z i y ≤ R := fun i y => by
    fin_cases i
    · exact haR y
    · change z 1 y ≤ R
      rw [hzv y]
      exact hδR _ ⟨y.2, le_rfl, zero_le_one⟩
  obtain ⟨g, hgD, hgfix, hglim, hgle⟩ := P.exists_fix_of_kanti hc hR hmR hzD hzR hz0
    (fun y => by
      have e : z 1 y = δ * ψ₀ y := by simp [hzdef]
      rw [e]
      exact hz1 y)
  have hg1 : ∀ y : closure Ω, δ * ψ ((y : EuclideanSpace ℝ (Fin N)), 0) ≤ g 1 y := fun y => by
    have := hgle 0 y
    rw [Function.iterate_zero_apply, hzv y] at this
    exact this
  have hg1ne : g 1 ≠ 0 := ne_zero_of_pos hΩ (fun y : closure Ω => mul_pos hδ
    (hψpos ((y : EuclideanSpace ℝ (Fin N)), 0) ⟨y.2, le_rfl, zero_le_one⟩)) hg1
  have hg0 : g 0 = 0 := (hnoco g hgD hgfix).resolve_right hg1ne
  have hgv : g = ![0, g 1] := by
    funext i
    fin_cases i
    · exact hg0
    · rfl
  rw [hgv] at hgD hgfix hglim
  exact ⟨z, hzD, rfl, hzv, g 1, hgD, hgfix, hglim, hg1⟩

/-- **Existence of the semi-trivial state of the second species.** -/
theorem exists_snd_state (hΩ : IsSmoothConnectedDomain Ω) (hd : ∀ i, 0 < d i)
    (hσ : ∀ i, 0 < σ i) (hc : CompCoef Ω σ m) {θ : C(closure Ω, ℝ)}
    (hθ : (![θ, 0] : Fin 2 → C(closure Ω, ℝ)) ∈ P.D) (hθfix : P.pmap σ m ![θ, 0] = ![θ, 0])
    (hθne : θ ≠ 0) {Θ : EuclideanSpace ℝ (Fin N) × ℝ → ℝ}
    (hΘ : ∀ (T' : ℝ) (u : Fin 2 → EuclideanSpace ℝ (Fin N) × ℝ → ℝ) (B : ℝ), 1 ≤ T' →
      P.Sol σ m 0 T' u →
      (∀ i (y : closure Ω), u i (y, 0) = (![θ, 0] : Fin 2 → C(closure Ω, ℝ)) i y) →
      (∀ i, ∀ X ∈ closure Ω ×ˢ Icc 0 T', 0 ≤ u i X ∧ u i X ≤ B) →
      ∀ X ∈ closure Ω ×ˢ Icc 0 1, Θ X = u 0 X)
    {μ : ℝ} (hμ : μ < 0) {ψ : EuclideanSpace ℝ (Fin N) × ℝ → ℝ}
    (hψ : LamLou.IsPeriodicParabolicStrongSolution Ω 1 (constA N (d 1)) 0
      (fun X => σ 1 * (m X - Θ X)) (fun X => -inwardUnitNormal Ω X.1) 0 ψ (fun X => μ * ψ X))
    (hψpos : ∀ X ∈ closure Ω ×ˢ Icc 0 1, 0 < ψ X)
    (hnoco : ∀ x ∈ P.D, P.pmap σ m x = x → x 0 = 0 ∨ x 1 = 0) :
    ∃ θv : C(closure Ω, ℝ), (![0, θv] : Fin 2 → C(closure Ω, ℝ)) ∈ P.D ∧
      P.pmap σ m ![0, θv] = ![0, θv] ∧ ∀ y, 0 < θv y := by
  obtain ⟨R, hR0, hmR, hθR⟩ := P.exists_bound hc ![θ, 0]
  obtain ⟨k₀, δ₀, hδ₀, h⟩ := P.upper_point hΩ hd hσ hc hθ hθfix hθne hΘ hμ hψ hψpos hnoco hR0 hmR
    (fun y => (le_abs_self _).trans (by simpa using hθR 0 y))
  obtain ⟨-, -, -, -, g, hgD, hgfix, -, hgle⟩ := h k₀ le_rfl δ₀ hδ₀ le_rfl
  exact ⟨g, hgD, hgfix, fun y => lt_of_lt_of_le (mul_pos hδ₀
    (hψpos ((y : EuclideanSpace ℝ (Fin N)), 0) ⟨y.2, le_rfl, zero_le_one⟩)) (hgle y)⟩

/-- **The lower orbit of the sandwich converges.** -/
theorem tendsto_lower (hΩ : IsSmoothConnectedDomain Ω) (hd1 : 0 < d 1) (hσ1 : 0 < σ 1)
    (hc : CompCoef Ω σ m) {θv : C(closure Ω, ℝ)}
    (hθv : (![0, θv] : Fin 2 → C(closure Ω, ℝ)) ∈ P.D) (hfix : P.pmap σ m ![0, θv] = ![0, θv])
    (hne : θv ≠ 0) {M : ℝ} (hM : 0 ≤ M) (hmM : ∀ X ∈ closure Ω ×ˢ (univ : Set ℝ), |m X| ≤ M)
    (hθvM : ∀ y, θv y ≤ M) :
    Tendsto (fun n => (P.pmap σ m)^[n] ![0, ContinuousMap.const (closure Ω) M]) atTop
      (𝓝 ![0, θv]) := by
  obtain ⟨θp, hθpD, hθpfix, -, hθplim, -⟩ := P.exists_upper_fix_snd hc hM hmM
  have hle := P.fix_le_upper_snd hc hθv hfix hM hθvM hθplim
  have hθv0 : ∀ y, 0 ≤ θv y := fun y => by simpa using (P.mem_D.1 hθv 1).2 y
  have hpne : θp ≠ 0 := by
    intro h
    apply hne
    ext y
    have h1 := hle y
    rw [h, ContinuousMap.zero_apply] at h1
    simp only [ContinuousMap.zero_apply]
    linarith [hθv0 y]
  have e := P.fix_unique_snd hΩ hd1 hσ1 hc hθpD hθv hθpfix hfix hpne hne
  rw [e] at hθplim
  exact hθplim

/-- **The sandwich.** See the module docstring. `f n` plays the role of the values `u(·, n)` of a
solution: it is nonnegative, compared with the orbits of `(0, M)` and `(M, 0)`, has a positive
second component after one period, and is compared with every orbit from `D` as a solution is
(`hcmp`). Then `f n → (0, θ_v)` uniformly on `Ω̄`. -/
theorem eventually_close (hΩ : IsSmoothConnectedDomain Ω) (hd : ∀ i, 0 < d i)
    (hσ : ∀ i, 0 < σ i) (hc : CompCoef Ω σ m) {θ : C(closure Ω, ℝ)}
    (hθ : (![θ, 0] : Fin 2 → C(closure Ω, ℝ)) ∈ P.D) (hθfix : P.pmap σ m ![θ, 0] = ![θ, 0])
    (hθne : θ ≠ 0) {Θ : EuclideanSpace ℝ (Fin N) × ℝ → ℝ}
    (hΘ : ∀ (T' : ℝ) (u : Fin 2 → EuclideanSpace ℝ (Fin N) × ℝ → ℝ) (B : ℝ), 1 ≤ T' →
      P.Sol σ m 0 T' u →
      (∀ i (y : closure Ω), u i (y, 0) = (![θ, 0] : Fin 2 → C(closure Ω, ℝ)) i y) →
      (∀ i, ∀ X ∈ closure Ω ×ˢ Icc 0 T', 0 ≤ u i X ∧ u i X ≤ B) →
      ∀ X ∈ closure Ω ×ˢ Icc 0 1, Θ X = u 0 X)
    {μ : ℝ} (hμ : μ < 0) {ψ : EuclideanSpace ℝ (Fin N) × ℝ → ℝ}
    (hψ : LamLou.IsPeriodicParabolicStrongSolution Ω 1 (constA N (d 1)) 0
      (fun X => σ 1 * (m X - Θ X)) (fun X => -inwardUnitNormal Ω X.1) 0 ψ (fun X => μ * ψ X))
    (hψpos : ∀ X ∈ closure Ω ×ˢ Icc 0 1, 0 < ψ X)
    (hnoco : ∀ x ∈ P.D, P.pmap σ m x = x → x 0 = 0 ∨ x 1 = 0) {θv : C(closure Ω, ℝ)}
    (hθv : (![0, θv] : Fin 2 → C(closure Ω, ℝ)) ∈ P.D)
    (hθvfix : P.pmap σ m ![0, θv] = ![0, θv]) (hθvne : θv ≠ 0)
    {M : ℝ} (hM : 0 ≤ M) (hmM : ∀ X ∈ closure Ω ×ˢ (univ : Set ℝ), |m X| ≤ M)
    (hθM : ∀ y, θ y ≤ M) (hθvM : ∀ y, θv y ≤ M) (f : ℕ → Fin 2 → closure Ω → ℝ)
    (hf0 : ∀ n y, 0 ≤ f n 0 y)
    (hlow : ∀ n y, f n 1 y ≤ (P.pmap σ m)^[n] ![0, ContinuousMap.const (closure Ω) M] 1 y)
    (hup : ∀ n y, f n 0 y ≤ (P.pmap σ m)^[n] ![ContinuousMap.const (closure Ω) M, 0] 0 y)
    (hpos : ∀ k : ℕ, 1 ≤ k → ∃ c : ℝ, 0 < c ∧ ∀ y, c ≤ f k 1 y)
    (hcmp : ∀ z ∈ P.D, ∀ k : ℕ, (∀ y, f k 0 y ≤ z 0 y) → (∀ y, z 1 y ≤ f k 1 y) →
      ∀ n y, f (k + n) 0 y ≤ (P.pmap σ m)^[n] z 0 y ∧ (P.pmap σ m)^[n] z 1 y ≤ f (k + n) 1 y) :
    ∀ ε : ℝ, 0 < ε → ∃ n₀ : ℕ, ∀ n, n₀ ≤ n → ∀ y, |f n 0 y| < ε ∧ |f n 1 y - θv y| < ε := by
  obtain ⟨k₀, δ₀, hδ₀, hup'⟩ := P.upper_point hΩ hd hσ hc hθ hθfix hθne hΘ hμ hψ hψpos hnoco hM
    hmM hθM
  set k := max k₀ 1 with hkdef
  obtain ⟨c, hc0, hcle⟩ := hpos k (le_max_right _ _)
  have hψc : ContinuousOn ψ (closure Ω ×ˢ Icc 0 1) := hψ.2.1.1
  obtain ⟨Cψ, hCψ⟩ := (P.isCompact_closure.prod isCompact_Icc).exists_bound_of_continuousOn hψc
  set C := max Cψ 1 with hCdef
  have hC1 : 0 < C := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hψC : ∀ X ∈ closure Ω ×ˢ Icc 0 1, ψ X ≤ C := fun X hX => by
    have := hCψ X hX
    rw [Real.norm_eq_abs] at this
    exact ((le_abs_self _).trans this).trans (le_max_left _ _)
  set δ := min δ₀ (c / C) with hδdef
  have hδ : 0 < δ := lt_min hδ₀ (div_pos hc0 hC1)
  obtain ⟨z, hzD, hz0, hz1, g, hgD, hgfix, hglim, hgle⟩ :=
    hup' k (le_max_left _ _) δ hδ (min_le_left _ _)
  have hgne : g ≠ 0 := ne_zero_of_pos hΩ (fun y : closure Ω => mul_pos hδ
    (hψpos ((y : EuclideanSpace ℝ (Fin N)), 0) ⟨y.2, le_rfl, zero_le_one⟩)) hgle
  have hgθ : g = θv := P.fix_unique_snd hΩ (hd 1) (hσ 1) hc hgD hθv hgfix hθvfix hgne hθvne
  rw [hgθ] at hglim
  have hzk : ∀ y, z 1 y ≤ f k 1 y := fun y => by
    rw [hz1 y]
    have h1 : δ * ψ ((y : EuclideanSpace ℝ (Fin N)), 0) ≤ c / C * C :=
      mul_le_mul (min_le_right _ _) (hψC _ ⟨y.2, le_rfl, zero_le_one⟩)
        (hψpos _ ⟨y.2, le_rfl, zero_le_one⟩).le (div_pos hc0 hC1).le
    rw [div_mul_cancel₀ _ hC1.ne'] at h1
    exact h1.trans (hcle y)
  have hcz := hcmp z hzD k (fun y => by rw [hz0]; exact hup k y) hzk
  have hlowlim := P.tendsto_lower hΩ (hd 1) (hσ 1) hc hθv hθvfix hθvne hM hmM hθvM
  intro ε hε
  obtain ⟨N₁, hN₁⟩ := (Metric.tendsto_atTop.1 hglim) ε hε
  obtain ⟨N₂, hN₂⟩ := (Metric.tendsto_atTop.1 hlowlim) ε hε
  refine ⟨k + N₁ + N₂, fun n hn y => ?_⟩
  obtain ⟨j, rfl⟩ : ∃ j, n = k + j := ⟨n - k, by omega⟩
  have hj : N₁ ≤ j := by omega
  have hn2 : N₂ ≤ k + j := by omega
  have e1 := abs_sub_le_dist_pi ((P.pmap σ m)^[j] z) ![0, θv] 0 y
  have e2 := abs_sub_le_dist_pi ((P.pmap σ m)^[j] z) ![0, θv] 1 y
  have e3 := abs_sub_le_dist_pi ((P.pmap σ m)^[k + j] ![0, ContinuousMap.const (closure Ω) M])
    ![0, θv] 1 y
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    ContinuousMap.zero_apply, sub_zero] at e1 e2 e3
  have d1 := (hN₁ j hj)
  have d2 := (hN₂ (k + j) hn2)
  obtain ⟨c1, c2⟩ := hcz j y
  have l1 := hlow (k + j) y
  have f0 := hf0 (k + j) y
  obtain ⟨a1, a2⟩ := abs_lt.1 (e1.trans_lt d1)
  obtain ⟨b1, b2⟩ := abs_lt.1 (e2.trans_lt d1)
  obtain ⟨c3, c4⟩ := abs_lt.1 (e3.trans_lt d2)
  exact ⟨abs_lt.2 ⟨by linarith, by linarith⟩, abs_lt.2 ⟨by linarith, by linarith⟩⟩

/-- **Global attraction of the semi-trivial state `(0, θ_v)` by the period map.** Every
orbit of data in `D` with both components nonzero converges to `(0, θ_v)` in `C(Ω̄)²`. -/
theorem tendsto_snd_state (hΩ : IsSmoothConnectedDomain Ω) (hd : ∀ i, 0 < d i)
    (hσ : ∀ i, 0 < σ i) (hc : CompCoef Ω σ m) {θ : C(closure Ω, ℝ)}
    (hθ : (![θ, 0] : Fin 2 → C(closure Ω, ℝ)) ∈ P.D) (hθfix : P.pmap σ m ![θ, 0] = ![θ, 0])
    (hθne : θ ≠ 0) {Θ : EuclideanSpace ℝ (Fin N) × ℝ → ℝ}
    (hΘ : ∀ (T' : ℝ) (u : Fin 2 → EuclideanSpace ℝ (Fin N) × ℝ → ℝ) (B : ℝ), 1 ≤ T' →
      P.Sol σ m 0 T' u →
      (∀ i (y : closure Ω), u i (y, 0) = (![θ, 0] : Fin 2 → C(closure Ω, ℝ)) i y) →
      (∀ i, ∀ X ∈ closure Ω ×ˢ Icc 0 T', 0 ≤ u i X ∧ u i X ≤ B) →
      ∀ X ∈ closure Ω ×ˢ Icc 0 1, Θ X = u 0 X)
    {μ : ℝ} (hμ : μ < 0) {ψ : EuclideanSpace ℝ (Fin N) × ℝ → ℝ}
    (hψ : LamLou.IsPeriodicParabolicStrongSolution Ω 1 (constA N (d 1)) 0
      (fun X => σ 1 * (m X - Θ X)) (fun X => -inwardUnitNormal Ω X.1) 0 ψ (fun X => μ * ψ X))
    (hψpos : ∀ X ∈ closure Ω ×ˢ Icc 0 1, 0 < ψ X)
    (hnoco : ∀ x ∈ P.D, P.pmap σ m x = x → x 0 = 0 ∨ x 1 = 0) :
    ∃ θv : C(closure Ω, ℝ), (![0, θv] : Fin 2 → C(closure Ω, ℝ)) ∈ P.D ∧
      P.pmap σ m ![0, θv] = ![0, θv] ∧ (∀ y, 0 < θv y) ∧
      ∀ x ∈ P.D, x 0 ≠ 0 → x 1 ≠ 0 →
        Tendsto (fun n => (P.pmap σ m)^[n] x) atTop (𝓝 ![0, θv]) := by
  obtain ⟨θv, hθv, hθvfix, hθvpos⟩ :=
    P.exists_snd_state hΩ hd hσ hc hθ hθfix hθne hΘ hμ hψ hψpos hnoco
  have hθvne : θv ≠ 0 := ne_zero_of_pos hΩ hθvpos (fun y => le_rfl)
  refine ⟨θv, hθv, hθvfix, hθvpos, fun x hx hx0 hx1 => ?_⟩
  -- the bound
  obtain ⟨R₁, hR₁, hmR₁, hxR₁⟩ := P.exists_bound hc x
  obtain ⟨R₂, -, -, hθR₂⟩ := P.exists_bound hc ![θ, θv]
  set M := max R₁ R₂ with hMdef
  have hM : 0 ≤ M := le_max_of_le_left hR₁
  have hmM : ∀ X ∈ closure Ω ×ˢ (univ : Set ℝ), |m X| ≤ M := fun X hX =>
    (hmR₁ X hX).trans (le_max_left _ _)
  have hxM : ∀ i y, x i y ≤ M := fun i y =>
    ((le_abs_self _).trans (hxR₁ i y)).trans (le_max_left _ _)
  have hθM : ∀ y, θ y ≤ M := fun y =>
    ((le_abs_self _).trans (by simpa using hθR₂ 0 y)).trans (le_max_right _ _)
  have hθvM : ∀ y, θv y ≤ M := fun y =>
    ((le_abs_self _).trans (by simpa using hθR₂ 1 y)).trans (le_max_right _ _)
  set S := P.pmap σ m with hS
  have hlowD : (![0, ContinuousMap.const (closure Ω) M] : Fin 2 → C(closure Ω, ℝ)) ∈ P.D := by
    rw [← P.mem_swap_D, sw_vec]; exact P.swap.const_axis_mem_D hM
  have hupD := P.const_axis_mem_D hM
  -- the second component stays nonzero, hence positive
  have hne1 : ∀ j, S^[j] x 1 ≠ 0 := by
    intro j
    induction j with
    | zero => exact hx1
    | succ j ih =>
      rw [Function.iterate_succ_apply']
      exact ne_zero_of_pos hΩ (P.pmap_pos hΩ hc 1 (hd 1) (P.iter_mem hc hx j) ih)
        (fun y => le_rfl)
  have hε := P.eventually_close hΩ hd hσ hc hθ hθfix hθne hΘ hμ hψ hψpos hnoco hθv hθvfix hθvne
    hM hmM hθM hθvM (fun n i y => S^[n] x i y)
    (fun n y => (P.mem_D.1 (P.iter_mem hc hx n) 0).2 y)
    (fun n y => (P.iter_compete hc hx hlowD (fun y => (P.mem_D.1 hx 0).2 y)
      (fun y => by simpa using hxM 1 y) n y).2)
    (fun n y => (P.iter_compete hc hupD hx (fun y => by simpa using hxM 0 y)
      (fun y => (P.mem_D.1 hx 1).2 y) n y).1)
    (fun k hk => by
      obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
      refine exists_pos_le (g := S^[j + 1] x 1) fun y => ?_
      rw [Function.iterate_succ_apply']
      exact P.pmap_pos hΩ hc 1 (hd 1) (P.iter_mem hc hx j) (hne1 j) y)
    (fun z hz k h0 h1 n y => by
      have := P.iter_compete hc hz (P.iter_mem hc hx k) h0 h1 n y
      rw [← Function.iterate_add_apply, Nat.add_comm n k] at this
      exact this)
  refine Metric.tendsto_atTop.2 fun ε hε0 => ?_
  obtain ⟨n₀, hn₀⟩ := hε (ε / 2) (by positivity)
  refine ⟨n₀, fun n hn => lt_of_le_of_lt ((dist_pi_le_iff (by positivity)).2 fun i => ?_)
    (by linarith : ε / 2 < ε)⟩
  refine (ContinuousMap.dist_le (by positivity)).2 fun y => ?_
  rw [Real.dist_eq]
  obtain ⟨h0, h1⟩ := hn₀ n hn y
  fin_cases i
  · simpa using h0.le
  · simpa using h1.le

end NeuSys

end ReactionDiffusionLib.LamLou.Internal.Ch02Sys2

end
