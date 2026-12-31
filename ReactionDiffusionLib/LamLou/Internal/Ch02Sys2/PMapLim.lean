/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.LamLou.Internal.Ch02Sys2.PMap
public import ReactionDiffusionLib.LamLou.Internal.Ch02Sys.LimComp
public import ReactionDiffusionLib.LamLou.Internal.Ch02Sys.CompCompact

/-!
# The period map of the competition system: continuity, extension, compactness (internal)

Lam–Lou §2.3. For `CompCoef Ω σ m` and data in `D`:

* `pmap_dist_le`: Lipschitz bound `dist (pmap x) (pmap x') ≤ dist x x' · lipC σ R` for data
  bounded by `R ≥ |m|` (`IsCompSol.abs_sub_le`);
* `pmap_tendsto`: continuity on `D`;
* `exists_lim`: **extension to the closure** — for `y_n ∈ D` converging in `C(Ω̄)²`, the images
  `pmap y_n` converge to some `z ∈ D` (Cauchy by the Lipschitz bound; the limit is liftable by
  `IsCompSol.mem_liftSet_of_tendsto`). So `S̄(lim y_n) := lim pmap y_n` maps `closure D` into `D`
  and agrees with `pmap` on `D` (`pmap_tendsto`);
* `pmap_holder`: values of bounded data lie in one Hölder ball (compact by
  `isCompact_holderBall`).

## Main statements

* `ReactionDiffusionLib.LamLou.Internal.Ch02Sys2.NeuSys.pmap_dist_le`
* `ReactionDiffusionLib.LamLou.Internal.Ch02Sys2.NeuSys.pmap_tendsto`
* `ReactionDiffusionLib.LamLou.Internal.Ch02Sys2.NeuSys.exists_lim`
* `ReactionDiffusionLib.LamLou.Internal.Ch02Sys2.NeuSys.pmap_holder`
-/

@[expose] public section

noncomputable section

namespace ReactionDiffusionLib.LamLou.Internal.Ch02Sys2

open Set Filter Topology TauCeti TauCeti.PDE
open ReactionDiffusionLib.LamLou.Internal.Ch02Evol ReactionDiffusionLib.LamLou.Internal.Ch03Per
open ReactionDiffusionLib.LamLou.Internal.Ch02Param ReactionDiffusionLib.LamLou.Internal.Ch02Eig
open ReactionDiffusionLib.LamLou.Internal.Ch02Sys

variable {N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin N))} {d : Fin 2 → ℝ} {hN : 0 < N}

/-- The Lipschitz constant of the period map on data bounded by `R`. -/
def lipC (σ : Fin 2 → ℝ) (R : ℝ) : ℝ := Real.exp (2 * ((|σ 0| + |σ 1|) * (4 * |R|)))

theorem lipC_pos (σ : Fin 2 → ℝ) (R : ℝ) : 0 < lipC σ R := Real.exp_pos _

namespace NeuSys

variable (P : NeuSys hN Ω d) {σ : Fin 2 → ℝ} {m : EuclideanSpace ℝ (Fin N) × ℝ → ℝ}

variable [CompactSpace (closure Ω)]

/-- **Lipschitz bound of the period map.** -/
theorem pmap_dist_le (hc : CompCoef Ω σ m) {x x' : Fin 2 → C(closure Ω, ℝ)} (hx : x ∈ P.D)
    (hx' : x' ∈ P.D) {R : ℝ} (hR : 0 ≤ R) (hmR : ∀ X ∈ closure Ω ×ˢ (univ : Set ℝ), |m X| ≤ R)
    (hxR : ∀ i y, x i y ≤ R) (hxR' : ∀ i y, x' i y ≤ R) :
    dist (P.pmap σ m x) (P.pmap σ m x') ≤ dist x x' * lipC σ R := by
  obtain ⟨u, hu, hu0, hb⟩ := P.exists_sol' hc le_rfl hR hmR hx hxR
  obtain ⟨u', hu', hu0', hb'⟩ := P.exists_sol' hc le_rfl hR hmR hx' hxR'
  have o1 := bound_open hmR hb
  have o2 := bound_open hmR hb'
  have hA := dist_nonneg (x := x) (y := x')
  have h := IsCompSol.abs_sub_le P.hyp hu hu' hc.hσ (fun X hX => ⟨(o1 X hX).1, (o1 X hX).2.1,
    (o2 X hX).2.1⟩) (fun X hX k => ⟨(o1 X hX).2.2 k, (o2 X hX).2.2 k⟩) hA (fun k z hz => by
      rw [hu0 k ⟨z, hz⟩, hu0' k ⟨z, hz⟩, ← Real.dist_eq]
      exact (ContinuousMap.dist_apply_le_dist _).trans (dist_le_pi_dist x x' k))
  have hL := (lipC_pos σ R).le
  refine (dist_pi_le_iff (mul_nonneg hA hL)).2 fun i => ?_
  refine (ContinuousMap.dist_le (mul_nonneg hA hL)).2 fun y => ?_
  rw [Real.dist_eq, P.pmap_eq hc hx le_rfl hu hu0 hb, P.pmap_eq hc hx' le_rfl hu' hu0' hb']
  have h1 := h i y y.2 1 ⟨zero_le_one, le_rfl⟩
  simpa [lipC] using h1

/-- A convergent sequence of data is uniformly bounded. -/
theorem exists_bound_seq {y : ℕ → Fin 2 → C(closure Ω, ℝ)} {y₀ : Fin 2 → C(closure Ω, ℝ)}
    (h : Tendsto y atTop (𝓝 y₀)) : ∃ C, 0 ≤ C ∧ ∀ n i z, |y n i z| ≤ C := by
  obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.1 (Metric.isBounded_range_of_tendsto y h)
  refine ⟨max C 0, le_max_right _ _, fun n i z => ?_⟩
  have h1 := ContinuousMap.norm_coe_le_norm (y n i) z
  rw [Real.norm_eq_abs] at h1
  exact (h1.trans ((norm_le_pi_norm (y n) i).trans (hC _ ⟨n, rfl⟩))).trans (le_max_left _ _)

include P in
/-- A bound for `|m|` and a convergent sequence of data together. -/
theorem exists_bound_seq' (hc : CompCoef Ω σ m) {y : ℕ → Fin 2 → C(closure Ω, ℝ)}
    {y₀ : Fin 2 → C(closure Ω, ℝ)} (h : Tendsto y atTop (𝓝 y₀)) :
    ∃ R, 0 ≤ R ∧ (∀ X ∈ closure Ω ×ˢ (univ : Set ℝ), |m X| ≤ R) ∧ (∀ i z, |y₀ i z| ≤ R) ∧
      ∀ n i z, |y n i z| ≤ R := by
  obtain ⟨R, hR0, hmR, hyR⟩ := P.exists_bound hc y₀
  obtain ⟨C, hC0, hC⟩ := exists_bound_seq h
  exact ⟨max R C, le_max_of_le_left hR0, fun X hX => (hmR X hX).trans (le_max_left _ _),
    fun i z => (hyR i z).trans (le_max_left _ _),
    fun n i z => (hC n i z).trans (le_max_right _ _)⟩

/-- **Continuity of the period map on `D`.** -/
theorem pmap_tendsto (hc : CompCoef Ω σ m) {y : ℕ → Fin 2 → C(closure Ω, ℝ)}
    (hy : ∀ n, y n ∈ P.D) {y₀ : Fin 2 → C(closure Ω, ℝ)} (hy₀ : y₀ ∈ P.D)
    (h : Tendsto y atTop (𝓝 y₀)) :
    Tendsto (fun n => P.pmap σ m (y n)) atTop (𝓝 (P.pmap σ m y₀)) := by
  obtain ⟨R, hR0, hmR, hy₀R, hyR⟩ := P.exists_bound_seq' hc h
  have hb : ∀ n, dist (P.pmap σ m (y n)) (P.pmap σ m y₀) ≤ dist (y n) y₀ * lipC σ R :=
    fun n => P.pmap_dist_le hc (hy n) hy₀ hR0 hmR (fun i z => (le_abs_self _).trans (hyR n i z))
      (fun i z => (le_abs_self _).trans (hy₀R i z))
  have h0 : Tendsto (fun n => dist (y n) y₀ * lipC σ R) atTop (𝓝 0) := by
    simpa using (tendsto_iff_dist_tendsto_zero.1 h).mul_const (lipC σ R)
  exact tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun n => dist_nonneg) hb h0)

/-- **Extension of the period map to the closure of `D`, with values in `D`.** -/
theorem exists_lim (hc : CompCoef Ω σ m) {y : ℕ → Fin 2 → C(closure Ω, ℝ)}
    (hy : ∀ n, y n ∈ P.D) {y₀ : Fin 2 → C(closure Ω, ℝ)} (h : Tendsto y atTop (𝓝 y₀)) :
    ∃ z ∈ P.D, Tendsto (fun n => P.pmap σ m (y n)) atTop (𝓝 z) := by
  obtain ⟨R, hR0, hmR, -, hyR⟩ := P.exists_bound_seq' hc h
  have hL := lipC_pos σ R
  -- Cauchy
  have hcs : CauchySeq fun n => P.pmap σ m (y n) := by
    refine Metric.cauchySeq_iff'.2 fun ε hε => ?_
    obtain ⟨M, hM⟩ := Metric.cauchySeq_iff'.1 h.cauchySeq (ε / lipC σ R) (div_pos hε hL)
    refine ⟨M, fun n hn => ?_⟩
    refine (P.pmap_dist_le hc (hy n) (hy M) hR0 hmR (fun i z => (le_abs_self _).trans
      (hyR n i z)) (fun i z => (le_abs_self _).trans (hyR M i z))).trans_lt ?_
    have := hM n hn
    rw [lt_div_iff₀ hL] at this
    exact this
  obtain ⟨z, hz⟩ := cauchySeq_tendsto_of_complete hcs
  refine ⟨z, ?_, hz⟩
  -- solutions on `[0, 2]`
  choose u hu hu0 hb using fun n => P.exists_sol' hc (T := 2 * 1) (by norm_num) hR0 hmR (hy n)
    (fun i x => (le_abs_self _).trans (hyR n i x))
  have hm : ContinuousOn m (closure Ω ×ˢ Icc 0 (2 * 1)) :=
    hc.cont.mono (prod_mono subset_rfl (subset_univ _))
  have hB : ∀ n, ∀ X ∈ closure Ω ×ˢ Icc 0 (2 * 1), |m X| ≤ R ∧ ∀ l, 0 ≤ u n l X ∧ u n l X ≤ R :=
    fun n X hX => ⟨hmR X ⟨hX.1, mem_univ _⟩, fun l => hb n l X hX⟩
  have hylim : ∀ l, Tendsto (fun n => y n l) atTop (𝓝 (y₀ l)) := fun l =>
    ((continuous_apply l).tendsto y₀).comp h
  obtain ⟨u₀, -, hconv, hv⟩ := IsCompSol.mem_liftSet_of_tendsto (α := fun _ => 1)
    (aK := fun i => aKOf (constA N (d i))) (bK := fun _ => bKOf 0)
    (cK := fun _ => cKOf fun _ => 0) (fun i => P.set i one_pos)
    (fun i => P.set i (by norm_num)) P.hβ P.hγ P.hyp hc.hσ hm hu hB
    (fun n i => (P.mem_D.1 (hy n) i).1) hu0 hylim
  refine P.mem_D.2 fun i => ?_
  obtain ⟨v, hvL, hv⟩ := hv i
  have t1 : ∀ x : closure Ω, Tendsto (fun n => P.pmap σ m (y n) i x) atTop (𝓝 (z i x)) :=
    fun x => ((continuous_eval_const x).tendsto _).comp
      (((continuous_apply i).tendsto z).comp hz)
  have e : z i = v := by
    ext x
    have t2 : Tendsto (fun n => P.pmap σ m (y n) i x) atTop (𝓝 (u₀ i (x, 1))) := by
      have e' : ∀ n, P.pmap σ m (y n) i x = u n i (x, 1) := fun n =>
        P.pmap_eq hc (hy n) (by norm_num) (hu n) (hu0 n) (hb n) i x
      simp_rw [e']
      exact hconv i _ ⟨x.2, by norm_num, by norm_num⟩
    rw [tendsto_nhds_unique (t1 x) t2, hv x]
  refine ⟨e ▸ hvL, fun x => ge_of_tendsto' (t1 x) fun n => ?_⟩
  exact (P.mem_D.1 (P.pmap_mem hc (hy n)) i).2 x

/-- **Compactness of the period map**: values of data bounded by `R ≥ |m|` lie in one Hölder
ball. -/
theorem pmap_holder (i : Fin 2) :
    ∃ Kc : ℝ, 0 ≤ Kc ∧ ∀ (σ : Fin 2 → ℝ) (m : EuclideanSpace ℝ (Fin N) × ℝ → ℝ),
      CompCoef Ω σ m → ∀ R : ℝ, 0 ≤ R → (∀ X ∈ closure Ω ×ˢ (univ : Set ℝ), |m X| ≤ R) →
      ∀ x ∈ P.D, (∀ j y, x j y ≤ R) →
        P.pmap σ m x i ∈ holderBall (closure Ω)
          (Real.exp (P.k i * 1) * (|R| + |σ i| * (3 * R ^ 2) * 1))
          (Kc * (|R| + |σ i| * (3 * R ^ 2))) (2 / 3) := by
  obtain ⟨Kc, hKc, hK⟩ := IsCompSol.holderBall_at (a := fun i => constA N (d i))
    (b := fun _ => 0) (p := fun i => ptOf (P.β i)) (p0 := fun i => p0Of (P.γ i)) i
    (P.set i one_pos)
  refine ⟨Kc, hKc, fun σ m hc R hR hmR x hx hxR => ?_⟩
  obtain ⟨u, hu, hu0, hb⟩ := P.exists_sol' hc le_rfl hR hmR hx hxR
  refine hK σ m u (x i) R (hc.cont.mono (prod_mono subset_rfl (subset_univ _))) hu
    (fun X hX => ⟨hmR X ⟨hX.1, mem_univ _⟩, fun l => ?_⟩) (P.mem_D.1 hx i).1 (hu0 i) _
    (P.pmap_eq hc hx le_rfl hu hu0 hb i)
  rw [abs_of_nonneg (hb l X hX).1]
  exact (hb l X hX).2

end NeuSys

end ReactionDiffusionLib.LamLou.Internal.Ch02Sys2

end
