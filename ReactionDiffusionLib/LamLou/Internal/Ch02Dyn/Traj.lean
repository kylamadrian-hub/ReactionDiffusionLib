/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.LamLou.Internal.Ch02Dyn.Sandwich

/-!
# The competitive sandwich along solutions: continuous-time attraction (internal)

Lam–Lou §2.3, system (2.35) divided by `τ`. A *trajectory* is a
solution `w` of the competition system on `[0, T]` for every `T ≥ 0`
(`∀ T, 0 ≤ T → P.Sol σ m 0 T w`), nonnegative and bounded on `Ω̄ × [0, ∞)`. Its data need not be
liftable: it is compared with the orbits of the period map from data in `D`.

* `IsSandwich P σ m θ_v M₀`: the conclusion of `eventually_close` for every bound `M ≥ M₀`;
  `exists_isSandwich` provides it, with the state `(0, θ_v)`, under the hypotheses of
  `tendsto_snd_state`;
* `iter_le_traj`, `traj_le_iter`: competitive comparison of a trajectory with orbits of `D`;
* `traj_shift`: integer time shifts of trajectories;
* `traj_close`: a trajectory whose second component is positive converges to `(0, θ_v)` at
  integer times, uniformly on `Ω̄`;
* `traj_close_cont`: if moreover `W` is a trajectory with `W(·, n) = (0, θ_v)` for all integers
  `n` (the periodic state), then `|w_0 − W_0| + |w_1 − W_1| → 0` uniformly on `Ω̄` as `t → ∞`
  (Lipschitz dependence over one period).

## Main statements

* `ReactionDiffusionLib.LamLou.Internal.Ch02Sys2.NeuSys.exists_isSandwich`
* `ReactionDiffusionLib.LamLou.Internal.Ch02Sys2.NeuSys.traj_close`
* `ReactionDiffusionLib.LamLou.Internal.Ch02Sys2.NeuSys.traj_close_cont`
-/

@[expose] public section

noncomputable section

namespace ReactionDiffusionLib.LamLou.Internal.Ch02Sys2

open MeasureTheory Set Filter Topology TauCeti TauCeti.PDE
open ReactionDiffusionLib.LamLou.Internal.Ch02Evol ReactionDiffusionLib.LamLou.Internal.Ch03Per
open ReactionDiffusionLib.LamLou.Internal.Ch02Param ReactionDiffusionLib.LamLou.Internal.Ch02Eig
open ReactionDiffusionLib.LamLou.Internal.Ch02Sys ReactionDiffusionLib.LamLou.Internal.Ch02Dyn

variable {N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin N))} {d : Fin 2 → ℝ} {hN : 0 < N}

namespace NeuSys

variable (P : NeuSys hN Ω d) {σ : Fin 2 → ℝ} {m : EuclideanSpace ℝ (Fin N) × ℝ → ℝ}

/-- **The sandwich property** (conclusion of `eventually_close` for all bounds `M ≥ M₀`). -/
def IsSandwich (σ : Fin 2 → ℝ) (m : EuclideanSpace ℝ (Fin N) × ℝ → ℝ) (θv : C(closure Ω, ℝ))
    (M₀ : ℝ) : Prop :=
  ∀ M : ℝ, M₀ ≤ M → ∀ f : ℕ → Fin 2 → closure Ω → ℝ, (∀ n y, 0 ≤ f n 0 y) →
    (∀ n y, f n 1 y ≤ (P.pmap σ m)^[n] ![0, ContinuousMap.const (closure Ω) M] 1 y) →
    (∀ n y, f n 0 y ≤ (P.pmap σ m)^[n] ![ContinuousMap.const (closure Ω) M, 0] 0 y) →
    (∀ k : ℕ, 1 ≤ k → ∃ c : ℝ, 0 < c ∧ ∀ y, c ≤ f k 1 y) →
    (∀ z ∈ P.D, ∀ k : ℕ, (∀ y, f k 0 y ≤ z 0 y) → (∀ y, z 1 y ≤ f k 1 y) →
      ∀ n y, f (k + n) 0 y ≤ (P.pmap σ m)^[n] z 0 y ∧
        (P.pmap σ m)^[n] z 1 y ≤ f (k + n) 1 y) →
    ∀ ε : ℝ, 0 < ε → ∃ n₀ : ℕ, ∀ n, n₀ ≤ n → ∀ y, |f n 0 y| < ε ∧ |f n 1 y - θv y| < ε

/-- **The sandwich property holds** under the hypotheses of `tendsto_snd_state`. -/
theorem exists_isSandwich [CompactSpace (closure Ω)] (hΩ : IsSmoothConnectedDomain Ω)
    (hd : ∀ i, 0 < d i) (hσ : ∀ i, 0 < σ i) (hc : CompCoef Ω σ m) {θ : C(closure Ω, ℝ)}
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
    ∃ (θv : C(closure Ω, ℝ)) (M₀ : ℝ), (![0, θv] : Fin 2 → C(closure Ω, ℝ)) ∈ P.D ∧
      P.pmap σ m ![0, θv] = ![0, θv] ∧ (∀ y, 0 < θv y) ∧ 0 ≤ M₀ ∧
      (∀ X ∈ closure Ω ×ˢ (univ : Set ℝ), |m X| ≤ M₀) ∧ (∀ y, θv y ≤ M₀) ∧
      P.IsSandwich σ m θv M₀ := by
  obtain ⟨θv, hθv, hθvfix, hθvpos⟩ :=
    P.exists_snd_state hΩ hd hσ hc hθ hθfix hθne hΘ hμ hψ hψpos hnoco
  have hθvne : θv ≠ 0 := ne_zero_of_pos hΩ hθvpos (fun y => le_rfl)
  obtain ⟨M₀, hM₀, hmM₀, hθM₀⟩ := P.exists_bound hc ![θ, θv]
  refine ⟨θv, M₀, hθv, hθvfix, hθvpos, hM₀, hmM₀, fun y => (le_abs_self _).trans
    (by simpa using hθM₀ 1 y), fun M hM f hf0 hlow hup hpos hcmp => ?_⟩
  exact P.eventually_close hΩ hd hσ hc hθ hθfix hθne hΘ hμ hψ hψpos hnoco hθv hθvfix hθvne
    (hM₀.trans hM) (fun X hX => (hmM₀ X hX).trans hM)
    (fun y => ((le_abs_self _).trans (by simpa using hθM₀ 0 y)).trans hM)
    (fun y => ((le_abs_self _).trans (by simpa using hθM₀ 1 y)).trans hM) f hf0 hlow hup hpos
    hcmp

include P in
/-- A common bound for `m`, the data `z` and a bound `B`. -/
theorem exists_bound_max (hc : CompCoef Ω σ m) (z : Fin 2 → C(closure Ω, ℝ)) (B : ℝ) :
    ∃ R, 0 ≤ R ∧ (∀ X ∈ closure Ω ×ˢ (univ : Set ℝ), |m X| ≤ R) ∧ (∀ i y, z i y ≤ R) ∧
      B ≤ R := by
  obtain ⟨R₀, hR₀, hmR₀, hzR₀⟩ := P.exists_bound hc z
  exact ⟨max R₀ B, le_max_of_le_left hR₀, fun X hX => (hmR₀ X hX).trans (le_max_left _ _),
    fun i y => ((le_abs_self _).trans (hzR₀ i y)).trans (le_max_left _ _), le_max_right _ _⟩

/-- **Orbits of `D` below a trajectory** (competitive order). -/
theorem iter_le_traj (hc : CompCoef Ω σ m) {w : Fin 2 → EuclideanSpace ℝ (Fin N) × ℝ → ℝ}
    (hw : ∀ T : ℝ, 0 ≤ T → P.Sol σ m 0 T w) {B : ℝ}
    (hB : ∀ i, ∀ X ∈ closure Ω ×ˢ Ici 0, 0 ≤ w i X ∧ w i X ≤ B)
    {z : Fin 2 → C(closure Ω, ℝ)} (hz : z ∈ P.D)
    (h0 : ∀ y : closure Ω, z 0 y ≤ w 0 ((y : EuclideanSpace ℝ (Fin N)), 0))
    (h1 : ∀ y : closure Ω, w 1 ((y : EuclideanSpace ℝ (Fin N)), 0) ≤ z 1 y) (n : ℕ) :
    ∀ y : closure Ω, (P.pmap σ m)^[n] z 0 y ≤ w 0 ((y : EuclideanSpace ℝ (Fin N)), (n : ℝ)) ∧
      w 1 ((y : EuclideanSpace ℝ (Fin N)), (n : ℝ)) ≤ (P.pmap σ m)^[n] z 1 y := by
  obtain ⟨R, hR, hmR, hzR, hBR⟩ := P.exists_bound_max hc z B
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  obtain ⟨U, hU, hU0, hUb⟩ := P.exists_sol' hc (T := n + 1) (by linarith) hR hmR hz hzR
  have hit := P.pmap_iter hc hU hz hU0 hUb n le_rfl
  have hwn := hw (n + 1) (by linarith)
  have hwb : ∀ i, ∀ X ∈ closure Ω ×ˢ Icc 0 ((n : ℝ) + 1), 0 ≤ w i X ∧ w i X ≤ R :=
    fun i X hX => ⟨(hB i X ⟨hX.1, hX.2.1⟩).1, (hB i X ⟨hX.1, hX.2.1⟩).2.trans hBR⟩
  have o1 := bound_open hmR hwb
  have o2 := bound_open hmR hUb
  have hcmp := IsCompSol.compete P.hyp hwn hU hc.hσ (fun X hX => ⟨(o1 X hX).1, (o1 X hX).2.1,
    (o2 X hX).2.1⟩) (fun X hX => ⟨(o2 X hX).2.2 0, (o1 X hX).2.2 1⟩) (fun x hx => by
      rw [hU0 0 ⟨x, hx⟩, hU0 1 ⟨x, hx⟩]
      exact ⟨h0 ⟨x, hx⟩, h1 ⟨x, hx⟩⟩)
  intro y
  rw [hit.2 0 y, hit.2 1 y]
  exact hcmp y y.2 n ⟨hn0, by linarith⟩

/-- **A trajectory below orbits of `D`** (competitive order). -/
theorem traj_le_iter (hc : CompCoef Ω σ m) {w : Fin 2 → EuclideanSpace ℝ (Fin N) × ℝ → ℝ}
    (hw : ∀ T : ℝ, 0 ≤ T → P.Sol σ m 0 T w) {B : ℝ}
    (hB : ∀ i, ∀ X ∈ closure Ω ×ˢ Ici 0, 0 ≤ w i X ∧ w i X ≤ B)
    {z : Fin 2 → C(closure Ω, ℝ)} (hz : z ∈ P.D)
    (h0 : ∀ y : closure Ω, w 0 ((y : EuclideanSpace ℝ (Fin N)), 0) ≤ z 0 y)
    (h1 : ∀ y : closure Ω, z 1 y ≤ w 1 ((y : EuclideanSpace ℝ (Fin N)), 0)) (n : ℕ) :
    ∀ y : closure Ω, w 0 ((y : EuclideanSpace ℝ (Fin N)), (n : ℝ)) ≤ (P.pmap σ m)^[n] z 0 y ∧
      (P.pmap σ m)^[n] z 1 y ≤ w 1 ((y : EuclideanSpace ℝ (Fin N)), (n : ℝ)) := by
  obtain ⟨R, hR, hmR, hzR, hBR⟩ := P.exists_bound_max hc z B
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  obtain ⟨U, hU, hU0, hUb⟩ := P.exists_sol' hc (T := n + 1) (by linarith) hR hmR hz hzR
  have hit := P.pmap_iter hc hU hz hU0 hUb n le_rfl
  have hwn := hw (n + 1) (by linarith)
  have hwb : ∀ i, ∀ X ∈ closure Ω ×ˢ Icc 0 ((n : ℝ) + 1), 0 ≤ w i X ∧ w i X ≤ R :=
    fun i X hX => ⟨(hB i X ⟨hX.1, hX.2.1⟩).1, (hB i X ⟨hX.1, hX.2.1⟩).2.trans hBR⟩
  have o1 := bound_open hmR hwb
  have o2 := bound_open hmR hUb
  have hcmp := IsCompSol.compete P.hyp hU hwn hc.hσ (fun X hX => ⟨(o2 X hX).1, (o2 X hX).2.1,
    (o1 X hX).2.1⟩) (fun X hX => ⟨(o1 X hX).2.2 0, (o2 X hX).2.2 1⟩) (fun x hx => by
      rw [hU0 0 ⟨x, hx⟩, hU0 1 ⟨x, hx⟩]
      exact ⟨h0 ⟨x, hx⟩, h1 ⟨x, hx⟩⟩)
  intro y
  rw [hit.2 0 y, hit.2 1 y]
  exact hcmp y y.2 n ⟨hn0, by linarith⟩

/-- **Integer time shifts of trajectories.** -/
theorem traj_shift (hc : CompCoef Ω σ m) {w : Fin 2 → EuclideanSpace ℝ (Fin N) × ℝ → ℝ}
    (hw : ∀ T : ℝ, 0 ≤ T → P.Sol σ m 0 T w) (k : ℕ) :
    ∀ T : ℝ, 0 ≤ T →
      P.Sol σ m 0 T (fun i X => w i (X + ((0 : EuclideanSpace ℝ (Fin N)), (k : ℝ)))) := by
  intro T hT
  have h := P.sol_shift hc k (hw (k + T) (by positivity))
  rwa [add_sub_cancel_left] at h

theorem shift_mem {X : EuclideanSpace ℝ (Fin N) × ℝ} (hX : X ∈ closure Ω ×ˢ Ici 0) (k : ℝ)
    (hk : 0 ≤ k) : X + ((0 : EuclideanSpace ℝ (Fin N)), k) ∈ closure Ω ×ˢ Ici 0 :=
  ⟨by simpa using hX.1, by simp only [Prod.snd_add, mem_Ici]; linarith [mem_Ici.1 hX.2]⟩

theorem shift_eq (y : EuclideanSpace ℝ (Fin N)) (k n : ℕ) :
    (y, ((k + n : ℕ) : ℝ)) = (y, (n : ℝ)) + ((0 : EuclideanSpace ℝ (Fin N)), (k : ℝ)) := by
  ext
  · simp
  · simp only [Nat.cast_add, Prod.snd_add]; ring

/-- A positive continuous function on `Ω̄` has a positive lower bound. -/
theorem exists_pos_le_on [CompactSpace (closure Ω)] {g : closure Ω → ℝ} (hg : Continuous g)
    (hpos : ∀ y, 0 < g y) : ∃ c : ℝ, 0 < c ∧ ∀ y, c ≤ g y :=
  exists_pos_le (g := ⟨g, hg⟩) hpos

/-- **Attraction at integer times.** See the module docstring. -/
theorem traj_close [CompactSpace (closure Ω)] {θv : C(closure Ω, ℝ)} {M₀ : ℝ}
    (hS : P.IsSandwich σ m θv M₀) (hM₀ : 0 ≤ M₀) (hc : CompCoef Ω σ m)
    {w : Fin 2 → EuclideanSpace ℝ (Fin N) × ℝ → ℝ} (hw : ∀ T : ℝ, 0 ≤ T → P.Sol σ m 0 T w)
    {B : ℝ} (hB : ∀ i, ∀ X ∈ closure Ω ×ˢ Ici 0, 0 ≤ w i X ∧ w i X ≤ B)
    (hpos : ∀ X ∈ closure Ω ×ˢ Ici 0, 0 < w 1 X) :
    ∀ ε : ℝ, 0 < ε → ∃ n₀ : ℕ, ∀ n, n₀ ≤ n → ∀ y : closure Ω,
      |w 0 ((y : EuclideanSpace ℝ (Fin N)), (n : ℝ))| < ε ∧
        |w 1 ((y : EuclideanSpace ℝ (Fin N)), (n : ℝ)) - θv y| < ε := by
  set M := max M₀ B with hMdef
  have hBM : B ≤ M := le_max_right _ _
  have hM : 0 ≤ M := le_max_of_le_left hM₀
  have hlowD : (![0, ContinuousMap.const (closure Ω) M] : Fin 2 → C(closure Ω, ℝ)) ∈ P.D := by
    rw [← P.mem_swap_D, sw_vec]; exact P.swap.const_axis_mem_D hM
  have hupD := P.const_axis_mem_D hM
  refine hS M (le_max_left _ _) (fun n i y => w i ((y : EuclideanSpace ℝ (Fin N)), (n : ℝ)))
    (fun n y => (hB 0 _ ⟨y.2, Nat.cast_nonneg n⟩).1) (fun n y => ?_) (fun n y => ?_)
    (fun k _ => ?_) (fun z hz k h0 h1 n y => ?_)
  · exact (P.iter_le_traj hc hw hB hlowD (fun y => by simpa using (hB 0 _ ⟨y.2, le_rfl⟩).1)
      (fun y => by simpa using (hB 1 _ ⟨y.2, le_rfl⟩).2.trans hBM) n y).2
  · exact (P.traj_le_iter hc hw hB hupD (fun y => by simpa using (hB 0 _ ⟨y.2, le_rfl⟩).2.trans hBM)
      (fun y => by simpa using (hB 1 _ ⟨y.2, le_rfl⟩).1) n y).1
  · exact exists_pos_le_on ((hw k (Nat.cast_nonneg k) 1).cont.comp_continuous
      (continuous_subtype_val.prodMk continuous_const) fun y => ⟨y.2, Nat.cast_nonneg k, le_rfl⟩)
      fun y => hpos _ ⟨y.2, Nat.cast_nonneg k⟩
  · have hw' := P.traj_shift hc hw k
    have hB' : ∀ i, ∀ X ∈ closure Ω ×ˢ Ici 0,
        0 ≤ w i (X + ((0 : EuclideanSpace ℝ (Fin N)), (k : ℝ))) ∧
          w i (X + ((0 : EuclideanSpace ℝ (Fin N)), (k : ℝ))) ≤ B :=
      fun i X hX => hB i _ (shift_mem hX k (Nat.cast_nonneg k))
    have e : ∀ y : closure Ω, ((y : EuclideanSpace ℝ (Fin N)), (0 : ℝ)) +
        ((0 : EuclideanSpace ℝ (Fin N)), (k : ℝ)) = ((y : EuclideanSpace ℝ (Fin N)), (k : ℝ)) :=
      fun y => by ext <;> simp
    have := P.traj_le_iter hc hw' hB' hz (fun y => by rw [e y]; exact h0 y)
      (fun y => by rw [e y]; exact h1 y) n y
    change w 0 ((y : EuclideanSpace ℝ (Fin N)), ((k + n : ℕ) : ℝ)) ≤ _ ∧
      _ ≤ w 1 ((y : EuclideanSpace ℝ (Fin N)), ((k + n : ℕ) : ℝ))
    rw [shift_eq]
    exact this

/-- **Attraction in continuous time.** See the module docstring. -/
theorem traj_close_cont [CompactSpace (closure Ω)] {θv : C(closure Ω, ℝ)} {M₀ : ℝ}
    (hS : P.IsSandwich σ m θv M₀) (hM₀ : 0 ≤ M₀) (hc : CompCoef Ω σ m)
    {w : Fin 2 → EuclideanSpace ℝ (Fin N) × ℝ → ℝ} (hw : ∀ T : ℝ, 0 ≤ T → P.Sol σ m 0 T w)
    {B : ℝ} (hB : ∀ i, ∀ X ∈ closure Ω ×ˢ Ici 0, 0 ≤ w i X ∧ w i X ≤ B)
    (hpos : ∀ X ∈ closure Ω ×ˢ Ici 0, 0 < w 1 X)
    {W : Fin 2 → EuclideanSpace ℝ (Fin N) × ℝ → ℝ} (hW : ∀ T : ℝ, 0 ≤ T → P.Sol σ m 0 T W)
    {BW : ℝ} (hBW : ∀ i, ∀ X ∈ closure Ω ×ˢ Ici 0, 0 ≤ W i X ∧ W i X ≤ BW)
    (hWn : ∀ (n : ℕ) (y : closure Ω), W 0 ((y : EuclideanSpace ℝ (Fin N)), (n : ℝ)) = 0 ∧
      W 1 ((y : EuclideanSpace ℝ (Fin N)), (n : ℝ)) = θv y) :
    ∀ ε : ℝ, 0 < ε → ∃ T : ℝ, ∀ t, T ≤ t → ∀ x ∈ closure Ω,
      |w 0 (x, t) - W 0 (x, t)| + |w 1 (x, t) - W 1 (x, t)| < ε := by
  obtain ⟨R, hR, hmR, -, hBR⟩ := P.exists_bound_max hc 0 (max B BW)
  have hC := lipC_pos σ R
  intro ε hε
  set ε' := ε / (4 * lipC σ R) with hε'def
  have hε' : 0 < ε' := by positivity
  obtain ⟨n₀, hn₀⟩ := P.traj_close hS hM₀ hc hw hB hpos ε' hε'
  refine ⟨n₀, fun t ht x hx => ?_⟩
  set n := ⌊t⌋₊ with hn
  have ht0 : 0 ≤ t := (Nat.cast_nonneg n₀).trans ht
  have hnt : (n : ℝ) ≤ t := Nat.floor_le ht0
  have htn : t < n + 1 := Nat.lt_floor_add_one t
  have hn₀n : n₀ ≤ n := Nat.le_floor ht
  have hw1 := P.traj_shift hc hw n 1 zero_le_one
  have hW1 := P.traj_shift hc hW n 1 zero_le_one
  have hb1 : ∀ i, ∀ X ∈ closure Ω ×ˢ Icc 0 1,
      0 ≤ w i (X + ((0 : EuclideanSpace ℝ (Fin N)), (n : ℝ))) ∧
        w i (X + ((0 : EuclideanSpace ℝ (Fin N)), (n : ℝ))) ≤ R := fun i X hX => by
    have h := hB i _ (shift_mem ⟨hX.1, hX.2.1⟩ n (Nat.cast_nonneg n))
    exact ⟨h.1, h.2.trans ((le_max_left _ _).trans hBR)⟩
  have hb2 : ∀ i, ∀ X ∈ closure Ω ×ˢ Icc 0 1,
      0 ≤ W i (X + ((0 : EuclideanSpace ℝ (Fin N)), (n : ℝ))) ∧
        W i (X + ((0 : EuclideanSpace ℝ (Fin N)), (n : ℝ))) ≤ R := fun i X hX => by
    have h := hBW i _ (shift_mem ⟨hX.1, hX.2.1⟩ n (Nat.cast_nonneg n))
    exact ⟨h.1, h.2.trans ((le_max_right _ _).trans hBR)⟩
  have o1 := bound_open hmR hb1
  have o2 := bound_open hmR hb2
  have hlip := IsCompSol.abs_sub_le P.hyp hw1 hW1 hc.hσ (fun X hX => ⟨(o1 X hX).1,
    (o1 X hX).2.1, (o2 X hX).2.1⟩) (fun X hX k => ⟨(o1 X hX).2.2 k, (o2 X hX).2.2 k⟩) hε'.le
    (fun k y hy => by
      have e : (y, (0 : ℝ)) + ((0 : EuclideanSpace ℝ (Fin N)), (n : ℝ)) = (y, (n : ℝ)) := by
        ext <;> simp
      change |w k ((y, (0 : ℝ)) + ((0 : EuclideanSpace ℝ (Fin N)), (n : ℝ))) -
        W k ((y, (0 : ℝ)) + ((0 : EuclideanSpace ℝ (Fin N)), (n : ℝ)))| ≤ ε'
      rw [e]
      obtain ⟨h0, h1⟩ := hn₀ n hn₀n ⟨y, hy⟩
      obtain ⟨e0, e1⟩ := hWn n ⟨y, hy⟩
      fin_cases k
      · change |w 0 (y, (n : ℝ)) - W 0 (y, (n : ℝ))| ≤ ε'
        rw [e0, sub_zero]; exact h0.le
      · change |w 1 (y, (n : ℝ)) - W 1 (y, (n : ℝ))| ≤ ε'
        rw [e1]; exact h1.le)
  have hr : t - n ∈ Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have e : (x, t - n) + ((0 : EuclideanSpace ℝ (Fin N)), (n : ℝ)) = (x, t) := by
    ext <;> simp
  have h0 := hlip 0 x hx (t - n) hr
  have h1 := hlip 1 x hx (t - n) hr
  simp only [e] at h0 h1
  have hcoef : 0 ≤ 2 * ((|σ 0| + |σ 1|) * (4 * |R|)) := by positivity
  have hexp := exp_mul_le_exp hcoef (by linarith : t - n - 0 ≤ 1)
  have h2 : ε' * Real.exp (2 * ((|σ 0| + |σ 1|) * (4 * |R|)) * (t - n - 0)) ≤
      ε' * lipC σ R := mul_le_mul_of_nonneg_left hexp hε'.le
  have h3 : ε' * lipC σ R = ε / 4 := by
    rw [hε'def]; field_simp
  linarith

end NeuSys

end ReactionDiffusionLib.LamLou.Internal.Ch02Sys2

end
