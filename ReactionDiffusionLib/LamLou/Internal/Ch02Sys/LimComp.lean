/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.LamLou.Internal.Ch02Sys.LimLift
public import ReactionDiffusionLib.LamLou.Internal.Ch02Sys.CompCompare

/-!
# Extension of the period map of (2.35) to the closure of `liftSet` (internal)

Lam–Lou §2.3. `IsCompSol.exists_tendsto`: solutions `u_n` of the competition
system on `[0, T']` with values in `[0, B]` (`|m| ≤ B`) and data `y_n → y₀` in `C(Ω̄)²` converge
uniformly on `Ω̄ × [0, T']` to a continuous limit, with the rate
`|u_n − u| ≤ E (‖y_{n,0} − y₀,0‖ + ‖y_{n,1} − y₀,1‖)` (Lipschitz dependence
`IsCompSol.abs_sub_le`, passed to the limit).

`IsCompSol.mem_liftSet_of_tendsto`: if moreover the data are liftable and the solutions live on
`[0, 2T]` (periodic boundary coefficients), the time-`T` values of the limit are liftable
(`mem_liftSet_of_tendsto`, with the sources `σ_i u_i (m − u_0 − u_1)` converging uniformly). So
the period map extends from nonnegative bounded liftable data to their closure, with values in
`liftSet`: the route "liftSet data + uniform continuity".

## Main statements

* `ReactionDiffusionLib.LamLou.Internal.Ch02Sys.IsCompSol.exists_tendsto`
* `ReactionDiffusionLib.LamLou.Internal.Ch02Sys.IsCompSol.mem_liftSet_of_tendsto`
-/

public section

noncomputable section

namespace ReactionDiffusionLib.LamLou.Internal.Ch02Sys

open MeasureTheory Set Filter Topology TauCeti TauCeti.PDE
open ReactionDiffusionLib.LamLou.Internal.Ch02Evol ReactionDiffusionLib.LamLou.Internal.Ch03Per
open scoped NNReal

variable {N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin N))}
  {a : Fin 2 → EuclideanSpace ℝ (Fin N) × ℝ → Matrix (Fin N) (Fin N) ℝ}
  {b p : Fin 2 → EuclideanSpace ℝ (Fin N) × ℝ → EuclideanSpace ℝ (Fin N)}
  {p0 : Fin 2 → EuclideanSpace ℝ (Fin N) × ℝ → ℝ} {σ : Fin 2 → ℝ}
  {m : EuclideanSpace ℝ (Fin N) × ℝ → ℝ}

variable [CompactSpace (closure Ω)]

/-- **Uniform limits of solutions with converging data.** See the module docstring. -/
theorem IsCompSol.exists_tendsto {lam Λ T' B : ℝ}
    (hH : ∀ k, EvolHyp Ω lam Λ 0 (a k) (b k) (p k) (fun _ => 0) (p0 k)) (hσ : ∀ k, 0 ≤ σ k)
    {u : ℕ → Fin 2 → EuclideanSpace ℝ (Fin N) × ℝ → ℝ}
    (hu : ∀ n, IsCompSol Ω a b p p0 σ m 0 T' (u n))
    (hB : ∀ n, ∀ X ∈ closure Ω ×ˢ Icc 0 T', |m X| ≤ B ∧ ∀ k, 0 ≤ u n k X ∧ u n k X ≤ B)
    {y : ℕ → Fin 2 → C(closure Ω, ℝ)} (hy0 : ∀ n k (x : closure Ω), u n k (x, 0) = y n k x)
    {y₀ : Fin 2 → C(closure Ω, ℝ)} (hylim : ∀ k, Tendsto (fun n => y n k) atTop (𝓝 (y₀ k))) :
    ∃ u₀ : Fin 2 → EuclideanSpace ℝ (Fin N) × ℝ → ℝ,
      (∀ k, ContinuousOn (u₀ k) (closure Ω ×ˢ Icc 0 T')) ∧ ∃ E : ℝ, 0 ≤ E ∧
      ∀ n k, ∀ X ∈ closure Ω ×ˢ Icc 0 T',
        |u n k X - u₀ k X| ≤ E * (dist (y n 0) (y₀ 0) + dist (y n 1) (y₀ 1)) := by
  set S := closure Ω ×ˢ Icc (0 : ℝ) T' with hS
  set E : ℝ := Real.exp (2 * ((|σ 0| + |σ 1|) * (4 * |B|)) * T') with hE
  have hE0 : 0 ≤ E := (Real.exp_pos _).le
  set D : ℕ → ℝ := fun n => dist (y n 0) (y₀ 0) + dist (y n 1) (y₀ 1) with hD
  have hD0 : ∀ n, 0 ≤ D n := fun n => by positivity
  have hDlim : Tendsto D atTop (𝓝 0) := by
    have h0 := (tendsto_iff_dist_tendsto_zero.1 (hylim 0))
    have h1 := (tendsto_iff_dist_tendsto_zero.1 (hylim 1))
    simpa using h0.add h1
  -- the pairwise Lipschitz bound
  have hpair : ∀ n n' k, ∀ X ∈ S, |u n k X - u n' k X| ≤ (D n + D n') * E := by
    intro n n' k X hX
    have hA : ∀ l, ∀ x ∈ closure Ω, |u n l (x, 0) - u n' l (x, 0)| ≤ D n + D n' := by
      intro l x hx
      rw [hy0 n l ⟨x, hx⟩, hy0 n' l ⟨x, hx⟩, ← Real.dist_eq]
      refine (ContinuousMap.dist_apply_le_dist _).trans ?_
      refine (dist_triangle_right _ _ (y₀ l)).trans ?_
      obtain rfl | rfl : l = 0 ∨ l = 1 := by fin_cases l <;> simp
      · simp only [hD]; linarith [dist_nonneg (x := y n 1) (y := y₀ 1),
          dist_nonneg (x := y n' 1) (y := y₀ 1)]
      · simp only [hD]; linarith [dist_nonneg (x := y n 0) (y := y₀ 0),
          dist_nonneg (x := y n' 0) (y := y₀ 0)]
    have hmem : ∀ Y ∈ Ω ×ˢ Ioo (0 : ℝ) T', Y ∈ S := fun Y hY =>
      ⟨subset_closure hY.1, Ioo_subset_Icc_self hY.2⟩
    have h := IsCompSol.abs_sub_le hH (hu n) (hu n') hσ (B := B) (fun Y hY => by
        obtain ⟨h1, h2⟩ := hB n Y (hmem Y hY)
        obtain ⟨-, h3⟩ := hB n' Y (hmem Y hY)
        refine ⟨h1, fun l => ?_, fun l => ?_⟩
        · rw [abs_of_nonneg (h2 l).1]; exact (h2 l).2
        · rw [abs_of_nonneg (h3 l).1]; exact (h3 l).2)
      (fun Y hY l => ⟨(hB n Y (hmem Y hY)).2 l |>.1, (hB n' Y (hmem Y hY)).2 l |>.1⟩)
      (by positivity) hA k X.1 hX.1 X.2 hX.2
    refine h.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by positivity))
    rw [sub_zero]
    exact mul_le_mul_of_nonneg_left hX.2.2 (by positivity)
  -- pointwise Cauchy sequences and the limit
  have hcauchy : ∀ k, ∀ X ∈ S, CauchySeq (fun n => u n k X) := by
    intro k X hX
    rw [Metric.cauchySeq_iff']
    intro ε hε
    obtain ⟨n₀, hn₀⟩ := eventually_atTop.1 ((hDlim.eventually (gt_mem_nhds
      (show (0 : ℝ) < ε / (2 * (E + 1)) by positivity))))
    refine ⟨n₀, fun n hn => ?_⟩
    rw [Real.dist_eq]
    refine (hpair n n₀ k X hX).trans_lt ?_
    have h1 := hn₀ n hn
    have h2 := hn₀ n₀ le_rfl
    calc (D n + D n₀) * E ≤ (D n + D n₀) * (E + 1) := by
          have := hD0 n; have := hD0 n₀; nlinarith
      _ < (ε / (2 * (E + 1)) + ε / (2 * (E + 1))) * (E + 1) := by gcongr
      _ = ε := by field_simp; ring
  set u₀ : Fin 2 → EuclideanSpace ℝ (Fin N) × ℝ → ℝ :=
    fun k X => limUnder atTop (fun n => u n k X) with hu₀
  have hlim : ∀ k, ∀ X ∈ S, Tendsto (fun n => u n k X) atTop (𝓝 (u₀ k X)) :=
    fun k X hX => (hcauchy k X hX).tendsto_limUnder
  have hbd : ∀ n k, ∀ X ∈ S, |u n k X - u₀ k X| ≤ E * D n := by
    intro n k X hX
    have h1 : Tendsto (fun n' => |u n k X - u n' k X|) atTop (𝓝 (|u n k X - u₀ k X|)) :=
      ((continuous_abs.tendsto _).comp ((tendsto_const_nhds).sub (hlim k X hX)))
    have h2 : Tendsto (fun n' => (D n + D n') * E) atTop (𝓝 ((D n + 0) * E)) :=
      ((tendsto_const_nhds.add hDlim).mul tendsto_const_nhds)
    have h3 := le_of_tendsto_of_tendsto' h1 h2 fun n' => hpair n n' k X hX
    linarith
  refine ⟨u₀, fun k => ?_, E, hE0, fun n k X hX => hbd n k X hX⟩
  refine TendstoUniformlyOn.continuousOn (F := fun n => u n k) (p := atTop) ?_
    (Eventually.frequently (Eventually.of_forall fun n => (hu n k).cont))
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  filter_upwards [hDlim.eventually (gt_mem_nhds (show (0 : ℝ) < ε / (E + 1) by positivity))]
    with n hn X hX
  rw [Real.dist_eq, abs_sub_comm]
  refine (hbd n k X hX).trans_lt ?_
  calc E * D n ≤ (E + 1) * D n := by have := hD0 n; nlinarith
    _ < (E + 1) * (ε / (E + 1)) := by gcongr
    _ = ε := by field_simp

/-- **The extended period map takes values in `liftSet`.** See the module docstring. -/
theorem IsCompSol.mem_liftSet_of_tendsto {hN : 0 < N} {α : Fin 2 → ℝ≥0}
    {κ K δ θ lam Λ k : Fin 2 → ℝ} {q T : ℝ}
    {aK : Fin 2 → ℝ × (Fin N → ℝ) → Matrix (Fin N) (Fin N) ℝ}
    {bK : Fin 2 → Fin N → ℝ × (Fin N → ℝ) → ℝ} {cK : Fin 2 → ℝ × (Fin N → ℝ) → ℝ}
    {β : Fin 2 → Fin N → ℝ × (Fin N → ℝ) → ℝ} {γ : Fin 2 → ℝ × (Fin N → ℝ) → ℝ}
    (S : ∀ i, EvolSetting hN Ω (α i) (κ i) (K i) (δ i) (θ i) (aK i) (bK i) (cK i) (β i) (γ i) q T
      (lam i) (Λ i) (k i) (a i) (b i) (p i) (fun _ => 0) (p0 i))
    (S₂ : ∀ i, EvolSetting hN Ω (α i) (κ i) (K i) (δ i) (θ i) (aK i) (bK i) (cK i) (β i) (γ i) q
      (2 * T) (lam i) (Λ i) (k i) (a i) (b i) (p i) (fun _ => 0) (p0 i))
    (hβper : ∀ i j (s : ℝ) (y : Fin N → ℝ), β i j (s + T, y) = β i j (s, y))
    (hγper : ∀ i (s : ℝ) (y : Fin N → ℝ), γ i (s + T, y) = γ i (s, y))
    {lc Λc B : ℝ} (hH : ∀ i, EvolHyp Ω lc Λc 0 (a i) (b i) (p i) (fun _ => 0) (p0 i))
    (hσ : ∀ i, 0 ≤ σ i) (hm : ContinuousOn m (closure Ω ×ˢ Icc 0 (2 * T)))
    {u : ℕ → Fin 2 → EuclideanSpace ℝ (Fin N) × ℝ → ℝ}
    (hu : ∀ n, IsCompSol Ω a b p p0 σ m 0 (2 * T) (u n))
    (hB : ∀ n, ∀ X ∈ closure Ω ×ˢ Icc 0 (2 * T), |m X| ≤ B ∧ ∀ l, 0 ≤ u n l X ∧ u n l X ≤ B)
    {y : ℕ → Fin 2 → C(closure Ω, ℝ)} (hyL : ∀ n i, y n i ∈ liftSet Ω (β i) (γ i) q T)
    (hy0 : ∀ n l (x : closure Ω), u n l (x, 0) = y n l x)
    {y₀ : Fin 2 → C(closure Ω, ℝ)} (hylim : ∀ l, Tendsto (fun n => y n l) atTop (𝓝 (y₀ l))) :
    ∃ u₀ : Fin 2 → EuclideanSpace ℝ (Fin N) × ℝ → ℝ,
      (∀ l, ContinuousOn (u₀ l) (closure Ω ×ˢ Icc 0 (2 * T))) ∧
      (∀ l, ∀ X ∈ closure Ω ×ˢ Icc 0 (2 * T), Tendsto (fun n => u n l X) atTop (𝓝 (u₀ l X))) ∧
      ∀ i, ∃ v ∈ liftSet Ω (β i) (γ i) q T, ∀ x : closure Ω, v x = u₀ i (x, T) := by
  have hT := (S 0).hT
  set Sc := closure Ω ×ˢ Icc (0 : ℝ) (2 * T) with hSc
  obtain ⟨u₀, hu₀c, E, hE0, hbd⟩ := IsCompSol.exists_tendsto hH hσ hu hB hy0 hylim
  set D : ℕ → ℝ := fun n => dist (y n 0) (y₀ 0) + dist (y n 1) (y₀ 1) with hD
  have hDlim : Tendsto D atTop (𝓝 0) := by
    have h0 := (tendsto_iff_dist_tendsto_zero.1 (hylim 0))
    have h1 := (tendsto_iff_dist_tendsto_zero.1 (hylim 1))
    simpa using h0.add h1
  have hD0 : ∀ n, 0 ≤ D n := fun n => by positivity
  have hpt : ∀ l, ∀ X ∈ Sc, Tendsto (fun n => u n l X) atTop (𝓝 (u₀ l X)) := by
    intro l X hX
    rw [tendsto_iff_dist_tendsto_zero]
    refine squeeze_zero (fun n => dist_nonneg) (fun n => ?_) (by
      simpa using hDlim.const_mul E)
    rw [Real.dist_eq]
    exact hbd n l X hX
  -- the limit takes values in `[0, B]`
  have hu₀B : ∀ l, ∀ X ∈ Sc, 0 ≤ u₀ l X ∧ u₀ l X ≤ B := fun l X hX =>
    ⟨ge_of_tendsto' (hpt l X hX) fun n => ((hB n X hX).2 l).1,
      le_of_tendsto' (hpt l X hX) fun n => ((hB n X hX).2 l).2⟩
  refine ⟨u₀, hu₀c, hpt, fun i => ?_⟩
  -- the limit value at time `T`
  have hvc : Continuous fun x : closure Ω => u₀ i ((x : EuclideanSpace ℝ (Fin N)), T) := by
    have hmaps : MapsTo (fun x : closure Ω => ((x : EuclideanSpace ℝ (Fin N)), T)) univ Sc :=
      fun x _ => ⟨x.2, by linarith, by linarith⟩
    rw [← continuousOn_univ]
    exact (hu₀c i).comp (continuous_subtype_val.prodMk continuous_const).continuousOn hmaps
  refine ⟨⟨fun x => u₀ i ((x : EuclideanSpace ℝ (Fin N)), T), hvc⟩, ?_, fun x => rfl⟩
  have hF₀ : ContinuousOn (fun X => compSrc σ m i X (fun l => u₀ l X)) Sc :=
    (continuousOn_const.mul (hu₀c i)).mul ((hm.sub (hu₀c 0)).sub (hu₀c 1))
  refine Ch02Sys.mem_liftSet_of_tendsto (S i) (S₂ i) (hβper i) (hγper i) (fun n => hyL n i)
    (hylim i) hF₀ (fun ε hε => ?_) (fun n => hu n i) (fun n x => hy0 n i x)
    (fun x => hpt i _ ⟨x.2, by linarith, by linarith⟩)
  -- uniform convergence of the sources
  have hB0 : ∀ X ∈ Sc, 0 ≤ B := fun X hX => (abs_nonneg _).trans (hB 0 X hX).1
  set L : ℝ := |σ i| * (|B| + 4 * |B|) with hL
  filter_upwards [hDlim.eventually (gt_mem_nhds
    (show (0 : ℝ) < ε / ((L + 1) * (E + 1)) by positivity))] with n hn X hX
  have hR := hB0 X hX
  have hlip := compSrcClip_lip (R := |B|) (M := |B|) (abs_nonneg B) (σ := σ) (m := m) i (X := X)
    ((hB n X hX).1.trans (le_abs_self B)) (fun l => u n l X) (fun l => u₀ l X) (E * D n)
    (fun l => hbd n l X hX)
  rw [compSrcClip_eq (fun l => ⟨((hB n X hX).2 l).1, ((hB n X hX).2 l).2.trans (le_abs_self B)⟩),
    compSrcClip_eq (fun l => ⟨(hu₀B l X hX).1, (hu₀B l X hX).2.trans (le_abs_self B)⟩)] at hlip
  refine hlip.trans ?_
  have hL0 : 0 ≤ L := by positivity
  calc |σ i| * (|B| + 4 * |B|) * (E * D n) = L * E * D n := by ring
    _ ≤ (L + 1) * (E + 1) * D n := by
        have := hD0 n
        have : L * E ≤ (L + 1) * (E + 1) := by nlinarith
        nlinarith
    _ ≤ (L + 1) * (E + 1) * (ε / ((L + 1) * (E + 1))) := by gcongr
    _ = ε := by field_simp

end ReactionDiffusionLib.LamLou.Internal.Ch02Sys

end
