/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.MetricSpace.Holder
public import PaperLib.Analysis.NonlinearParabolicRegularity.SmoothDomain
public import Mathlib.Topology.Connected.PathConnected
import Mathlib.Topology.Algebra.Order.Floor
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.Normed.Module.Connected
import ReactionDiffusionLib.LamLou.Internal.Ch02Qual.Rem224

/-!
# Lam–Lou, Remark 2.2.3: the path characterization (2.9) (internal)

For `c` `α`-Hölder on `Ω̄ × ℝ`, `Ω` a bounded smooth connected domain:
`∫_0^1 max_{Ω̄} c(·, t) dt` is the least upper bound of `∫_0^1 c(x(t), t) dt` over continuous
`1`-periodic paths `x` in `Ω̄`.

* `≥`: `c(x(t), t) ≤ max c(·, t)`.
* `≤` (`exists_path_integral_ge`): for `ε > 0` take `n` with `L n^{-α} ≤ ε` (`L` the Hölder
  constant), points `y_k ∈ Ω` with `c(y_k, k/n) > max c(·, k/n) − ε`, and a curve `Γ` in `Ω`
  through all `y_k` (`Ω` is path-connected). The path stays at `y_k` on
  `[k/n, (k+1)/n − η]` and moves along `Γ` on `[(k+1)/n − η, (k+1)/n]`; its parameter on `Γ`
  is the telescoping sum `σ(t) = s_0 + ∑_k (s_{k+1} − s_k) r_k(t)` of ramps `r_k`, so that
  continuity and periodicity are automatic. On the stationary parts the integrand is
  `≥ max c(·, t) − 3ε`; on the moving parts (total length `nη`) it is `≥ max c(·, t) − 3ε − 2C`.
-/

public section

namespace ReactionDiffusionLib.LamLou.Internal.Ch02Qual

open Set MeasureTheory Filter Topology TauCeti.PDE
open scoped NNReal

variable {N : ℕ}

set_option hygiene false in
local notation "E" => EuclideanSpace ℝ (Fin N)

/-- A path through all points of a finite set of a path-connected space. -/
theorem exists_path_through {X : Type*} [TopologicalSpace X] [PathConnectedSpace X]
    (F : Finset X) : ∃ (x y : X) (γ : Path x y), ∀ z ∈ F, z ∈ range γ := by
  classical
  induction F using Finset.induction_on with
  | empty =>
    obtain ⟨x⟩ := PathConnectedSpace.nonempty (X := X)
    exact ⟨x, x, Path.refl x, by simp⟩
  | insert a F _ ih =>
    obtain ⟨x, y, γ, hγ⟩ := ih
    refine ⟨x, a, γ.trans (PathConnectedSpace.somePath y a), fun z hz => ?_⟩
    rw [Path.trans_range]
    rcases Finset.mem_insert.1 hz with rfl | hz
    · exact Or.inr ⟨1, by simp⟩
    · exact Or.inl (hγ z hz)

/-- A continuous curve `ℝ → Ω` through all points of a finite subset of a connected open set. -/
theorem exists_curve_through {Ω : Set E} (hΩo : IsOpen Ω) (hΩc : IsConnected Ω) (F : Finset E)
    (hF : ∀ y ∈ F, y ∈ Ω) :
    ∃ Γ : ℝ → E, Continuous Γ ∧ (∀ s, Γ s ∈ Ω) ∧ ∀ y ∈ F, ∃ s : ℝ, Γ s = y := by
  have : PathConnectedSpace Ω :=
    isPathConnected_iff_pathConnectedSpace.1 (hΩo.isConnected_iff_isPathConnected.1 hΩc)
  classical
  obtain ⟨x, y, γ, hγ⟩ := exists_path_through (F.subtype (· ∈ Ω))
  refine ⟨fun s => (γ.extend s : E), continuous_subtype_val.comp γ.continuous_extend,
    fun s => (γ.extend s).2, fun z hz => ?_⟩
  obtain ⟨s, hs⟩ := hγ ⟨z, hF z hz⟩ (Finset.mem_subtype.2 hz)
  refine ⟨s, ?_⟩
  simp only [Path.extend_extends', hs]

/-- The ramp `0` before `(k+1)/n − η`, `1` after `(k+1)/n`, linear in between. -/
noncomputable def ramp (n η : ℝ) (k : ℕ) (t : ℝ) : ℝ :=
  max 0 (min 1 ((t - ((k + 1) / n - η)) / η))

theorem continuous_ramp (n η : ℝ) (k : ℕ) : Continuous (ramp n η k) := by
  unfold ramp
  fun_prop

theorem ramp_eq_one {n η : ℝ} (hη : 0 < η) {k : ℕ} {t : ℝ} (ht : (k + 1) / n ≤ t) :
    ramp n η k t = 1 := by
  have h : 1 ≤ (t - ((k + 1) / n - η)) / η := by rw [le_div_iff₀ hη]; linarith
  simp [ramp, min_eq_left h]

theorem ramp_eq_zero {n η : ℝ} (hη : 0 < η) {k : ℕ} {t : ℝ} (ht : t ≤ (k + 1) / n - η) :
    ramp n η k t = 0 := by
  have h : (t - ((k + 1) / n - η)) / η ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hη.le
  exact max_eq_left ((min_le_right _ _).trans h)

/-- The telescoping parameter equals `s_k` when the first `k` ramps are `1` and the others `0`. -/
theorem telescope_eq {s r : ℕ → ℝ} {n k : ℕ} (hk : k ≤ n) (h1 : ∀ j < k, r j = 1)
    (h0 : ∀ j, k ≤ j → j < n → r j = 0) :
    s 0 + ∑ j ∈ Finset.range n, (s (j + 1) - s j) * r j = s k := by
  rw [← Finset.sum_range_add_sum_Ico _ hk]
  have e1 : ∑ j ∈ Finset.range k, (s (j + 1) - s j) * r j = s k - s 0 := by
    rw [← Finset.sum_range_sub]
    exact Finset.sum_congr rfl fun j hj => by rw [h1 j (Finset.mem_range.1 hj), mul_one]
  have e2 : ∑ j ∈ Finset.Ico k n, (s (j + 1) - s j) * r j = 0 :=
    Finset.sum_eq_zero fun j hj => by
      rw [h0 j (Finset.mem_Ico.1 hj).1 (Finset.mem_Ico.1 hj).2, mul_zero]
  rw [e1, e2]
  ring

/-- A positive `n` with `L (1/n)^α < ε`. -/
theorem exists_nat_holder_lt {L α ε : ℝ} (hα : 0 < α) (hε : 0 < ε) :
    ∃ n : ℕ, 0 < n ∧ L * (1 / (n : ℝ)) ^ α < ε := by
  have h2 : Tendsto (fun r : ℝ => L * r ^ α) (𝓝 0) (𝓝 (L * 0 ^ α)) :=
    ((Real.continuousAt_rpow_const 0 α (Or.inr hα.le)).const_mul L).tendsto
  rw [Real.zero_rpow hα.ne', mul_zero] at h2
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.1
    ((h2.comp tendsto_one_div_atTop_nhds_zero_nat).eventually (gt_mem_nhds hε))
  exact ⟨n₀ + 1, Nat.succ_pos _, hn₀ _ (Nat.le_succ _)⟩

/-- **The lower bound in (2.9).** For every `ε > 0` there is a continuous `1`-periodic path `x`
in `Ω` with `∫_0^1 c(x(t), t) dt ≥ ∫_0^1 max c(·, t) dt − 4ε`. -/
theorem exists_path_integral_ge {Ω : Set E} (hΩo : IsOpen Ω) (hΩc : IsConnected Ω)
    (hK : IsCompact (closure Ω)) {c : E × ℝ → ℝ} {L α : ℝ≥0} (hα : 0 < α)
    (hL : HolderOnWith L α c (closure Ω ×ˢ univ)) {ε : ℝ} (hε : 0 < ε) :
    ∃ x : ℝ → E, Continuous x ∧ (∀ t, x (t + 1) = x t) ∧ (∀ t, x t ∈ Ω) ∧
      (∫ t in (0 : ℝ)..1, sSup ((fun y => c (y, t)) '' Ω)) - 4 * ε ≤
        ∫ t in (0 : ℝ)..1, c (x t, t) := by
  have hne : Ω.Nonempty := hΩc.nonempty
  obtain ⟨x₀, hx₀⟩ := hne
  have hα' : (0 : ℝ) < α := hα
  set M : ℝ → ℝ := fun t => sSup ((fun y => c (y, t)) '' Ω) with hM
  have hcont : ContinuousOn c (closure Ω ×ˢ univ) := hL.continuousOn hα
  have hMH := holderWith_sSup_slice hK ⟨x₀, hx₀⟩ hα hL
  have hMc : Continuous M := continuousOn_univ.1 (hMH.continuousOn hα)
  have hMd : ∀ t s, |M t - M s| ≤ L * |t - s| ^ (α : ℝ) := fun t s => by
    have h := hMH.dist_le (mem_univ t) (mem_univ s)
    rwa [Real.dist_eq, Real.dist_eq] at h
  have hcd : ∀ y ∈ closure Ω, ∀ t s, |c (y, t) - c (y, s)| ≤ L * |t - s| ^ (α : ℝ) :=
    fun y hy t s => by
      have h := hL.dist_le (x := (y, t)) (y := (y, s)) ⟨hy, mem_univ _⟩ ⟨hy, mem_univ _⟩
      rwa [Real.dist_eq, Prod.dist_eq, dist_self, max_eq_right dist_nonneg, Real.dist_eq] at h
  -- a bound `C` of `|c|` on `Ω̄ × [0, 1]`
  obtain ⟨C, hC⟩ := (hK.prod isCompact_Icc).exists_bound_of_continuousOn
    (hcont.mono (prod_mono subset_rfl (subset_univ (Icc (0 : ℝ) 1))))
  have hCabs : ∀ y ∈ closure Ω, ∀ t ∈ Icc (0 : ℝ) 1, |c (y, t)| ≤ C := fun y hy t ht => by
    simpa [Real.norm_eq_abs] using hC (y, t) ⟨hy, ht⟩
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hCabs x₀ (subset_closure hx₀) 0 ⟨le_rfl, zero_le_one⟩)
  have hMC : ∀ t ∈ Icc (0 : ℝ) 1, M t ≤ C := fun t ht =>
    csSup_le (Set.Nonempty.image _ ⟨x₀, hx₀⟩) fun r ⟨y, hy, hr⟩ => hr ▸
      (le_abs_self _).trans (hCabs y (subset_closure hy) t ht)
  -- the mesh
  obtain ⟨n, hn0, hn⟩ := exists_nat_holder_lt (L := (L : ℝ)) hα' hε
  have hnR : (0 : ℝ) < n := Nat.cast_pos.2 hn0
  have hstep : ∀ t s : ℝ, |t - s| ≤ 1 / n → (L : ℝ) * |t - s| ^ (α : ℝ) ≤ ε := fun t s h =>
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (abs_nonneg _) h hα'.le) L.2).trans hn.le
  -- near-maximizers at the nodes
  have hpt : ∀ k : ℕ, ∃ y ∈ Ω, M (k / n) - ε < c (y, k / n) := by
    intro k
    obtain ⟨_, ⟨y, hy, rfl⟩, hlt⟩ :=
      exists_lt_of_lt_csSup (Set.Nonempty.image _ ⟨x₀, hx₀⟩) (sub_lt_self (M (k / n)) hε)
    exact ⟨y, hy, hlt⟩
  choose y hyΩ hy using hpt
  -- a curve through them
  obtain ⟨Γ, hΓc, hΓΩ, hΓy⟩ := exists_curve_through hΩo hΩc ((Finset.range n).image y)
    fun z hz => by
      obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hz
      exact hyΩ k
  have hs : ∀ k, k < n → ∃ s, Γ s = y k := fun k hk =>
    hΓy _ (Finset.mem_image.2 ⟨k, Finset.mem_range.2 hk, rfl⟩)
  choose! s hs using hs
  set s' : ℕ → ℝ := fun k => s (k % n) with hs'
  have hs'y : ∀ k < n, Γ (s' k) = y k := fun k hk => by
    simp only [hs', Nat.mod_eq_of_lt hk]
    exact hs k hk
  have hs'n : s' n = s' 0 := by simp [hs']
  -- the transition length
  set η : ℝ := min (1 / (2 * n)) (ε / ((2 * C + 1) * n)) with hηdef
  have hη : 0 < η := lt_min (by positivity) (by positivity)
  have hη1 : η ≤ 1 / (2 * n) := min_le_left _ _
  have hη2 : η ≤ ε / ((2 * C + 1) * n) := min_le_right _ _
  have hηn : η ≤ 1 / n := hη1.trans (by
    rw [div_le_div_iff₀ (by positivity) hnR]; linarith)
  have hηC : (n : ℝ) * (2 * C * η) ≤ ε := by
    have h1 : (n : ℝ) * ((2 * C + 1) * η) ≤ ε := by
      have := mul_le_mul_of_nonneg_left hη2 (by positivity : (0 : ℝ) ≤ n * (2 * C + 1))
      rw [show (n : ℝ) * (2 * C + 1) * (ε / ((2 * C + 1) * n)) = ε by field_simp] at this
      linarith
    nlinarith
  -- the path
  set σ : ℝ → ℝ := fun t => s' 0 + ∑ j ∈ Finset.range n, (s' (j + 1) - s' j) * ramp n η j t
    with hσ
  have hσc : Continuous σ := continuous_const.add
    (continuous_finsetSum _ fun j _ => continuous_const.mul (continuous_ramp n η j))
  have hσ0 : σ 0 = s' 0 := by
    refine telescope_eq (Nat.zero_le n) (fun j hj => absurd hj (Nat.not_lt_zero j))
      fun j _ _ => ramp_eq_zero hη ?_
    have : (1 : ℝ) / n ≤ (j + 1) / n := div_le_div_of_nonneg_right (by linarith) hnR.le
    linarith
  have hσ1 : σ 1 = s' 0 := by
    rw [← hs'n]
    refine telescope_eq le_rfl (fun j hj => ramp_eq_one hη ?_) fun j h1 h2 => absurd h2 (by omega)
    rw [div_le_one hnR]
    exact_mod_cast hj
  set x : ℝ → E := fun t => Γ (σ (Int.fract t)) with hx
  have hxc : Continuous x := by
    change Continuous ((Γ ∘ σ) ∘ Int.fract)
    exact (hΓc.comp hσc).continuousOn.comp_fract'' (by simp [hσ0, hσ1])
  have hxper : ∀ t, x (t + 1) = x t := fun t => by simp [hx, Int.fract_add_one]
  have hxΩ : ∀ t, x t ∈ Ω := fun t => hΓΩ _
  refine ⟨x, hxc, hxper, hxΩ, ?_⟩
  -- the integrand
  set g : ℝ → ℝ := fun t => c (x t, t) with hg
  have hgc : Continuous g :=
    hcont.comp_continuous (hxc.prodMk continuous_id) fun t => ⟨subset_closure (hxΩ t), mem_univ _⟩
  set φ : ℝ → ℝ := fun t => M t - 3 * ε with hφ
  have hφc : Continuous φ := hMc.sub continuous_const
  have hall : ∀ t ∈ Icc (0 : ℝ) 1, φ t - 2 * C ≤ g t := fun t ht => by
    have h1 := hMC t ht
    have h2 := neg_abs_le (c (x t, t))
    have h3 := hCabs (x t) (subset_closure (hxΩ t)) t ht
    simp only [hφ, hg]
    linarith
  have hgood : ∀ k < n, ∀ t ∈ Icc ((k : ℝ) / n) ((k + 1) / n - η), φ t ≤ g t := by
    intro k hk t ht
    have hkn : ((k : ℝ) + 1) / n ≤ 1 := by
      rw [div_le_one hnR]; exact_mod_cast hk
    have ht0 : 0 ≤ t := (div_nonneg (Nat.cast_nonneg k) hnR.le).trans ht.1
    have ht1 : t < 1 := by linarith [ht.2]
    have hfr : Int.fract t = t := Int.fract_eq_self.2 ⟨ht0, ht1⟩
    have hσt : σ t = s' k := by
      refine telescope_eq hk.le (fun j hj => ramp_eq_one hη ?_) fun j hj _ => ramp_eq_zero hη ?_
      · have : ((j : ℝ) + 1) / n ≤ k / n :=
          div_le_div_of_nonneg_right (by exact_mod_cast hj) hnR.le
        linarith [ht.1]
      · have : ((k : ℝ) + 1) / n ≤ (j + 1) / n :=
          div_le_div_of_nonneg_right (by exact_mod_cast Nat.succ_le_succ hj) hnR.le
        linarith [ht.2]
    have hxt : x t = y k := by simp only [hx, hfr, hσt, hs'y k hk]
    have hdist : |t - k / n| ≤ 1 / n := by
      rw [abs_of_nonneg (by linarith [ht.1])]
      have : ((k : ℝ) + 1) / n = k / n + 1 / n := by ring
      linarith [ht.2]
    have h1 := hcd (y k) (subset_closure (hyΩ k)) t (k / n)
    have h2 := hMd t (k / n)
    have h3 := hstep t (k / n) hdist
    have h4 := hy k
    simp only [hφ, hg, hxt]
    have := abs_le.1 h1
    have := abs_le.1 h2
    linarith
  -- each mesh interval
  set a : ℕ → ℝ := fun k => (k : ℝ) / n with ha
  have hint : ∀ u v : ℝ, IntervalIntegrable g volume u v := fun u v => hgc.intervalIntegrable u v
  have hintφ : ∀ u v : ℝ, IntervalIntegrable φ volume u v := fun u v => hφc.intervalIntegrable u v
  have hpiece : ∀ k < n, (∫ t in a k..a (k + 1), φ t) - 2 * C * η ≤ ∫ t in a k..a (k + 1), g t := by
    intro k hk
    have hak : a (k + 1) = (k + 1) / n := by simp [ha]
    have hkn : ((k : ℝ) + 1) / n ≤ 1 := by
      rw [div_le_one hnR]; exact_mod_cast hk
    set b := a (k + 1) - η with hb
    have hab : a k ≤ b := by
      have : ((k : ℝ) + 1) / n = k / n + 1 / n := by ring
      simp only [hb, ha]; linarith
    have hbe : b ≤ a (k + 1) := by simp only [hb]; linarith
    have hak0 : 0 ≤ a k := div_nonneg (Nat.cast_nonneg k) hnR.le
    have e1 := intervalIntegral.integral_add_adjacent_intervals (hint (a k) b) (hint b (a (k + 1)))
    have e2 := intervalIntegral.integral_add_adjacent_intervals (hintφ (a k) b)
      (hintφ b (a (k + 1)))
    have m1 : ∫ t in a k..b, φ t ≤ ∫ t in a k..b, g t :=
      intervalIntegral.integral_mono_on hab (hintφ _ _) (hint _ _) fun t ht =>
        hgood k hk t (by simpa [hb, ha] using ht)
    have m2 : ∫ t in b..a (k + 1), (φ t - 2 * C) ≤ ∫ t in b..a (k + 1), g t :=
      intervalIntegral.integral_mono_on hbe ((hintφ _ _).sub intervalIntegrable_const) (hint _ _)
        fun t ht => hall t ⟨hak0.trans (hab.trans ht.1), ht.2.trans (hak ▸ hkn)⟩
    rw [intervalIntegral.integral_sub (hintφ _ _) intervalIntegrable_const,
      intervalIntegral.integral_const, smul_eq_mul, show a (k + 1) - b = η by simp [hb]] at m2
    linarith
  have hsum := intervalIntegral.sum_integral_adjacent_intervals (a := a) (n := n) (μ := volume)
    (f := g) fun k _ => hint _ _
  have hsumφ := intervalIntegral.sum_integral_adjacent_intervals (a := a) (n := n) (μ := volume)
    (f := φ) fun k _ => hintφ _ _
  have ha0 : a 0 = 0 := by simp [ha]
  have han : a n = 1 := by simp [ha, hnR.ne']
  rw [ha0, han] at hsum hsumφ
  have hle : ∑ k ∈ Finset.range n, ((∫ t in a k..a (k + 1), φ t) - 2 * C * η) ≤
      ∑ k ∈ Finset.range n, ∫ t in a k..a (k + 1), g t :=
    Finset.sum_le_sum fun k hk => hpiece k (Finset.mem_range.1 hk)
  rw [Finset.sum_sub_distrib, hsum, hsumφ, Finset.sum_const, Finset.card_range,
    nsmul_eq_mul] at hle
  have hφi : ∫ t in (0 : ℝ)..1, φ t = (∫ t in (0 : ℝ)..1, M t) - 3 * ε := by
    simp only [hφ]
    rw [intervalIntegral.integral_sub (hMc.intervalIntegrable 0 1) intervalIntegrable_const,
      intervalIntegral.integral_const, smul_eq_mul, sub_zero, one_mul]
  rw [hφi] at hle
  simp only [hg] at hle
  linarith

/-- **Lam–Lou, Remark 2.2.3** (internal form of `lamlou_rem_2_2_3`). -/
theorem rem_2_2_3 {Ω : Set E} (hΩ : IsSmoothConnectedDomain Ω) {c : E × ℝ → ℝ} {α : ℝ≥0}
    (hα : 0 < α) (hc : ∃ K : ℝ≥0, HolderOnWith K α c (closure Ω ×ˢ Set.univ)) :
    IsLUB {r : ℝ | ∃ x : ℝ → E, ContinuousOn x (Set.Ici 0) ∧
        (∀ t : ℝ, 0 ≤ t → x (t + 1) = x t) ∧ (∀ t : ℝ, 0 ≤ t → x t ∈ closure Ω) ∧
        r = ∫ t in (0 : ℝ)..1, c (x t, t)}
      (∫ t in (0 : ℝ)..1, sSup ((fun x => c (x, t)) '' Ω)) := by
  obtain ⟨L, hL⟩ := hc
  have hK : IsCompact (closure Ω) := hΩ.isBounded.isCompact_closure
  have hΩo : IsOpen Ω := hΩ.isOpen
  have hΩc : IsConnected Ω := hΩ.isConnected
  have hcont : ContinuousOn c (closure Ω ×ˢ univ) := hL.continuousOn hα
  have hMc : Continuous fun t => sSup ((fun x => c (x, t)) '' Ω) :=
    continuousOn_univ.1 ((holderWith_sSup_slice hK hΩ.nonempty hα hL).continuousOn hα)
  have hsl : ∀ t, ContinuousOn (fun x => c (x, t)) (closure Ω) := fun t =>
    hcont.comp (continuous_id.prodMk continuous_const).continuousOn
      fun x hx => ⟨hx, mem_univ _⟩
  refine ⟨?_, fun b hb => ?_⟩
  · rintro r ⟨x, hx, -, hxΩ, rfl⟩
    have hgc : ContinuousOn (fun t => c (x t, t)) (Icc 0 1) :=
      hcont.comp ((hx.mono Icc_subset_Ici_self).prodMk continuousOn_id)
        fun t ht => ⟨hxΩ t ht.1, mem_univ _⟩
    exact intervalIntegral.integral_mono_on zero_le_one
      (hgc.intervalIntegrable_of_Icc zero_le_one) (hMc.intervalIntegrable 0 1)
      fun t ht => le_sSup_image_of_mem_closure hK (hsl t) (hxΩ t ht.1)
  · refine le_of_forall_pos_le_add fun ε hε => ?_
    obtain ⟨x, hxc, hxper, hxΩ, hge⟩ :=
      exists_path_integral_ge hΩo hΩc hK hα hL (ε := ε / 4) (by positivity)
    have hmem := hb ⟨x, hxc.continuousOn, fun t _ => hxper t,
      fun t _ => subset_closure (hxΩ t), rfl⟩
    linarith

end ReactionDiffusionLib.LamLou.Internal.Ch02Qual

end
