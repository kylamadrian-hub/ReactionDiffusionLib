/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.LamLou.Internal.AppC.LemC12

/-!
# Lam–Lou, Theorem C.1.3 (proof)

The threshold dichotomy for a strictly subhomogeneous, strongly monotone map `S : C → C`
satisfying (S1)–(S4) (with `f` continuous):

1. if `r̃_C(f) ≤ 1`, then `Sⁿ(x) → 0` for every `x ∈ C`;
2. if `r̃_C(f) > 1`, then `S` has a unique fixed point `x* ∈ C ∩ Int K`, and `Sⁿ(x) → x*` for
   every `x ∈ C \ {0}`.

Convergence of order-bounded orbits is obtained from the precompactness (S2) of the orbits (the
cone `K` need not be normal).

## Main results

* `ReactionDiffusionLib.LamLou.AppC.fixed_sub_mem_of_fixed`
* `ReactionDiffusionLib.LamLou.AppC.tendsto_zero_of_le_one`
* `ReactionDiffusionLib.LamLou.AppC.exists_fixed_of_one_lt`
* `ReactionDiffusionLib.LamLou.AppC.thm_C_1_3`

## References

* K.-Y. Lam and Y. Lou, *Introduction to Reaction-Diffusion Equations*, Springer 2022,
  Appendix C, Theorem C.1.3 and Problem C.3.1.
-/

public section

namespace ReactionDiffusionLib.LamLou.AppC

open Set Filter Topology

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {K C : Set X} {S : X → X}

/-- Iterates of a map that is monotone on `C` are monotone on `C`. -/
theorem iterate_sub_mem (hK : IsCone K) (hSC : MapsTo S C C)
    (hS1 : ∀ x₁ ∈ C, ∀ x₂ ∈ C, x₂ - x₁ ∈ K \ {0} → S x₂ - S x₁ ∈ interior K)
    {x y : X} (hx : x ∈ C) (hy : y ∈ C) (hxy : y - x ∈ K) (n : ℕ) :
    S^[n] y - S^[n] x ∈ K := by
  induction n with
  | zero => simpa using hxy
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact monotone_of_S1 hS1 hK (hSC.iterate n hx) (hSC.iterate n hy) ih

omit [NormedSpace ℝ X] in
/-- (S2) gives precompactness of the whole orbit `{Sⁿ(x)}_{n ≥ 0}`. -/
theorem isCompact_closure_orbit
    (hS2 : ∀ x ∈ C, IsCompact (closure (range fun n : ℕ => S^[n + 1] x))) {x : X}
    (hx : x ∈ C) : IsCompact (closure (range fun n : ℕ => S^[n] x)) := by
  have hc := (hS2 x hx).insert x
  refine hc.of_isClosed_subset isClosed_closure (closure_minimal ?_ hc.isClosed)
  rintro _ ⟨n, rfl⟩
  cases n with
  | zero => exact mem_insert _ _
  | succ n => exact mem_insert_of_mem _ (subset_closure ⟨n, rfl⟩)

/-- A limit of an orbit is a fixed point in `C`. -/
theorem fixed_of_tendsto (hC : IsCone C) (hSC : MapsTo S C C) (hScont : ContinuousOn S C)
    {x z : X} (hx : x ∈ C) (hz : Tendsto (fun n : ℕ => S^[n] x) atTop (𝓝 z)) :
    z ∈ C ∧ S z = z := by
  have hzC : z ∈ C :=
    (isClosed hC).mem_of_tendsto hz (Eventually.of_forall fun n => hSC.iterate n hx)
  refine ⟨hzC, ?_⟩
  have h1 : Tendsto (fun n : ℕ => S^[n + 1] x) atTop (𝓝 z) := hz.comp (tendsto_add_atTop_nat 1)
  have h2 : Tendsto (fun n : ℕ => S (S^[n] x)) atTop (𝓝 (S z)) :=
    (hScont z hzC).tendsto.comp
      (tendsto_nhdsWithin_iff.mpr ⟨hz, Eventually.of_forall fun n => hSC.iterate n hx⟩)
  refine tendsto_nhds_unique h2 (h1.congr fun n => ?_)
  rw [Function.iterate_succ_apply']

/-- Two fixed points of `S` in `C ∩ Int K` are ordered: `a ≤_K b` (hence equal). -/
theorem fixed_sub_mem_of_fixed (hK : IsCone K) (hC : IsCone C)
    (hS1 : ∀ x₁ ∈ C, ∀ x₂ ∈ C, x₂ - x₁ ∈ K \ {0} → S x₂ - S x₁ ∈ interior K)
    (hS3 : ∀ x ∈ C ∩ interior K, ∀ lam : ℝ, 0 < lam → lam < 1 →
      S (lam • x) - lam • S x ∈ K \ {0})
    {a b : X} (ha : a ∈ C ∩ interior K) (hb : b ∈ C ∩ interior K) (hSa : S a = a)
    (hSb : S b = b) : b - a ∈ K := by
  by_contra hba
  set T := {t : ℝ | t ∈ Icc (0 : ℝ) 1 ∧ b - t • a ∈ K} with hTdef
  have hTclosed : IsClosed T :=
    isClosed_Icc.inter ((isClosed hK).preimage (continuous_const.sub
      (continuous_id.smul continuous_const)))
  have h0T : (0 : ℝ) ∈ T := ⟨⟨le_rfl, zero_le_one⟩, by simpa using interior_subset hb.2⟩
  have hbdd : BddAbove T := ⟨1, fun t ht => ht.1.2⟩
  set t₀ := sSup T
  have ht₀ : t₀ ∈ T := hTclosed.csSup_mem ⟨0, h0T⟩ hbdd
  have ht₀1 : t₀ < 1 := by
    rcases ht₀.1.2.lt_or_eq with h | h
    · exact h
    · have h2 := ht₀.2
      rw [h, one_smul] at h2
      exact absurd h2 hba
  obtain ⟨s, hs, hsK⟩ := exists_sub_smul_mem_of_mem_interior hb.2 a
  have ht₀pos : 0 < t₀ := by
    have hmem : min s (1 / 2) ∈ T :=
      ⟨⟨by positivity, (min_le_right _ _).trans (by norm_num)⟩,
        hsK _ (by positivity) (min_le_left _ _)⟩
    exact (lt_min hs (by norm_num)).trans_le (le_csSup hbdd hmem)
  have hta : t₀ • a ∈ C := smul_mem hC ht₀pos.le ha.1
  have hS3a := hS3 a ha t₀ ht₀pos ht₀1
  rw [hSa] at hS3a
  have hne : b - t₀ • a ≠ 0 := by
    intro h
    have hb' : b = t₀ • a := sub_eq_zero.mp h
    apply hS3a.2
    rw [← hb', hSb] at *
    simp
  have hint : b - t₀ • a ∈ interior K := by
    have h1 := hS1 _ hta _ hb.1 ⟨ht₀.2, hne⟩
    rw [hSb] at h1
    have := add_mem_interior hK hS3a.1 h1
    simpa using this
  obtain ⟨s', hs', hs'K⟩ := exists_sub_smul_mem_of_mem_interior hint a
  set δ := min s' (1 - t₀)
  have hδ : 0 < δ := lt_min hs' (by linarith)
  have hmem : t₀ + δ ∈ T := by
    refine ⟨⟨by linarith, by linarith [min_le_right s' (1 - t₀)]⟩, ?_⟩
    have := hs'K δ hδ.le (min_le_left _ _)
    rwa [sub_sub, ← add_smul] at this
  linarith [le_csSup hbdd hmem]

/-- If `t x̃ − S(t x̃) ∈ K \ {0}` for all `t > 0`, with `x̃ ∈ C ∩ Int K`, then `S` has no fixed
point in `C \ {0}`. -/
theorem eq_zero_of_fixed (hK : IsCone K) (hC : IsCone C) (hCK : C ⊆ K)
    (hS1 : ∀ x₁ ∈ C, ∀ x₂ ∈ C, x₂ - x₁ ∈ K \ {0} → S x₂ - S x₁ ∈ interior K)
    {xt : X} (hxt : xt ∈ C ∩ interior K)
    (hdec : ∀ t : ℝ, 0 < t → t • xt - S (t • xt) ∈ K \ {0})
    {x₀ : X} (hx₀ : x₀ ∈ C) (hfix : S x₀ = x₀) : x₀ = 0 := by
  by_contra hx0
  set T := {t : ℝ | 0 ≤ t ∧ t • xt - x₀ ∈ K}
  have hTclosed : IsClosed T :=
    (isClosed_le continuous_const continuous_id).inter ((isClosed hK).preimage
      ((continuous_id.smul continuous_const).sub continuous_const))
  obtain ⟨T₀, hT₀, hT₀K⟩ := exists_smul_sub_mem_of_mem_interior hK hxt.2 x₀
  have hTne : T.Nonempty := ⟨T₀, hT₀.le, hT₀K T₀ le_rfl⟩
  have hbdd : BddBelow T := ⟨0, fun t ht => ht.1⟩
  set t₀ := sInf T
  have ht₀ : t₀ ∈ T := hTclosed.csInf_mem hTne hbdd
  have ht₀pos : 0 < t₀ := by
    rcases ht₀.1.lt_or_eq with h | h
    · exact h
    · have h2 := ht₀.2
      rw [← h, zero_smul, zero_sub] at h2
      exact absurd (eq_zero_of_neg_mem hK (hCK hx₀) h2) hx0
  have htx : t₀ • xt ∈ C := smul_mem hC ht₀pos.le hxt.1
  have hne : t₀ • xt - x₀ ≠ 0 := by
    intro h
    have h' : t₀ • xt = x₀ := sub_eq_zero.mp h
    have := (hdec t₀ ht₀pos).2
    rw [h', hfix, sub_self] at this
    exact this rfl
  have hint : t₀ • xt - x₀ ∈ interior K := by
    have h1 := hS1 _ hx₀ _ htx ⟨ht₀.2, hne⟩
    rw [hfix] at h1
    have := add_mem_interior hK (hdec t₀ ht₀pos).1 h1
    simpa using this
  obtain ⟨s, hs, hsK⟩ := exists_sub_smul_mem_of_mem_interior hint xt
  set δ := min s t₀
  have hδ : 0 < δ := lt_min hs ht₀pos
  have hmem : t₀ - δ ∈ T := by
    refine ⟨by linarith [min_le_right s t₀], ?_⟩
    have := hsK δ hδ.le (min_le_left _ _)
    rw [sub_smul]
    convert this using 1
    abel
  linarith [csInf_le hbdd hmem]

/-- **Theorem C.1.3(1)**, given an eigenvector `f(x̃) = μ x̃`, `x̃ ∈ C ∩ Int K`, `μ ≤ 1`. -/
theorem tendsto_zero_of_le_one (hK : IsCone K) (hC : IsCone C) (hCK : C ⊆ K)
    (hSC : MapsTo S C C) (hScont : ContinuousOn S C)
    (hS1 : S 0 = 0 ∧ ∀ x₁ ∈ C, ∀ x₂ ∈ C, x₂ - x₁ ∈ K \ {0} → S x₂ - S x₁ ∈ interior K)
    (hS2 : ∀ x ∈ C, IsCompact (closure (range fun n : ℕ => S^[n + 1] x)))
    (hS3 : ∀ x ∈ C ∩ interior K, ∀ lam : ℝ, 0 < lam → lam < 1 →
      S (lam • x) - lam • S x ∈ K \ {0})
    {f : X → X}
    (hS4 : ∀ x ∈ C, Tendsto (fun lam : ℝ => lam⁻¹ • S (lam • x)) (𝓝[>] 0) (𝓝 (f x)))
    {xt : X} (hxt : xt ∈ C ∩ interior K) {μ : ℝ} (hμ1 : μ ≤ 1) (heig : f xt = μ • xt) :
    ∀ x ∈ C, Tendsto (fun n : ℕ => S^[n] x) atTop (𝓝 0) := by
  have hhom := limitMap_smul hC hS1.1 hS4
  have hdec : ∀ t : ℝ, 0 < t → t • xt - S (t • xt) ∈ K \ {0} := by
    intro t ht
    have hmem : t • xt ∈ C ∩ interior K := ⟨smul_mem hC ht.le hxt.1, smul_mem_interior hK ht hxt.2⟩
    have h1 := limitMap_sub_mem_of_mem_interior hK hC hS3 hS4 _ hmem
    rw [hhom xt hxt.1 t ht.le, heig, smul_smul] at h1
    have h2 : t • xt - (t * μ) • xt ∈ K := by
      rw [← sub_smul]
      exact smul_mem hK (by nlinarith) (interior_subset hxt.2)
    have := add_mem_diff_zero hK h2 h1
    convert this using 1
    abel
  have hnofix : ∀ x₀ ∈ C, S x₀ = x₀ → x₀ = 0 := fun x₀ hx₀ hfix =>
    eq_zero_of_fixed hK hC hCK hS1.2 hxt hdec hx₀ hfix
  -- the orbits of `t x̃` decrease to `0`
  have hdown : ∀ t : ℝ, 0 < t → Tendsto (fun n : ℕ => S^[n] (t • xt)) atTop (𝓝 0) := by
    intro t ht
    have htC : t • xt ∈ C := smul_mem hC ht.le hxt.1
    have hmono : ∀ n, S^[n] (t • xt) - S^[n + 1] (t • xt) ∈ K := by
      intro n
      rw [Function.iterate_succ_apply]
      exact iterate_sub_mem hK hSC hS1.2 (hSC htC) htC (hdec t ht).1 n
    obtain ⟨z, hz, -⟩ := exists_tendsto_of_antitone hK hmono (isCompact_closure_orbit hS2 htC)
    obtain ⟨hzC, hSz⟩ := fixed_of_tendsto hC hSC hScont htC hz
    rwa [hnofix z hzC hSz] at hz
  intro x hx
  obtain ⟨T, hT, hTK⟩ := exists_smul_sub_mem_of_mem_interior hK hxt.2 x
  have hTC : T • xt ∈ C := smul_mem hC hT.le hxt.1
  have hle : ∀ n, S^[n] (T • xt) - S^[n] x ∈ K := iterate_sub_mem hK hSC hS1.2 hx hTC (hTK T le_rfl)
  refine tendsto_of_isCompact_of_unique (isCompact_closure_orbit hS2 hx)
    (fun n => subset_closure ⟨n, rfl⟩) 0 fun ψ hψ w hw => ?_
  have hwK : w ∈ K := (isClosed hK).mem_of_tendsto hw
    (Eventually.of_forall fun k => hCK (hSC.iterate _ hx))
  have hlim : Tendsto (fun k => S^[ψ k] (T • xt) - (fun n => S^[n] x) (ψ k)) atTop (𝓝 (0 - w)) :=
    ((hdown T hT).comp hψ).sub hw
  have hnw : -w ∈ K := by
    rw [zero_sub] at hlim
    exact (isClosed hK).mem_of_tendsto hlim (Eventually.of_forall fun k => hle (ψ k))
  exact eq_zero_of_neg_mem hK hwK hnw

/-- Convergence to the fixed point `x*` from `C ∩ Int K` (proof of Theorem C.1.3(2)). -/
theorem tendsto_fixed_of_mem_interior (hK : IsCone K) (hC : IsCone C) (hCK : C ⊆ K)
    (hSC : MapsTo S C C) (hScont : ContinuousOn S C)
    (hS1 : ∀ x₁ ∈ C, ∀ x₂ ∈ C, x₂ - x₁ ∈ K \ {0} → S x₂ - S x₁ ∈ interior K)
    (hS2 : ∀ x ∈ C, IsCompact (closure (range fun n : ℕ => S^[n + 1] x)))
    (hS3 : ∀ x ∈ C ∩ interior K, ∀ lam : ℝ, 0 < lam → lam < 1 →
      S (lam • x) - lam • S x ∈ K \ {0})
    {xs : X} (hxs : xs ∈ C ∩ interior K) (hfix : S xs = xs)
    {x : X} (hx : x ∈ C ∩ interior K) : Tendsto (fun n : ℕ => S^[n] x) atTop (𝓝 xs) := by
  have huniq : ∀ y ∈ C ∩ interior K, S y = y → y = xs := fun y hy hSy =>
    eq_of_sub_mem_of_sub_mem hK (fixed_sub_mem_of_fixed hK hC hS1 hS3 hy hxs hSy hfix)
      (fixed_sub_mem_of_fixed hK hC hS1 hS3 hxs hy hfix hSy)
  -- lower and upper multiples of `x*`
  obtain ⟨s, hs, hsK⟩ := exists_sub_smul_mem_of_mem_interior hx.2 xs
  set c := min s (1 / 2)
  have hc0 : 0 < c := lt_min hs (by norm_num)
  have hc1 : c < 1 := (min_le_right _ _).trans_lt (by norm_num)
  have hcx : x - c • xs ∈ K := hsK c hc0.le (min_le_left _ _)
  obtain ⟨T, hT, hTK⟩ := exists_smul_sub_mem_of_mem_interior hK hxs.2 x
  set c' := max T 2
  have hc'1 : 1 < c' := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
  have hc'x : c' • xs - x ∈ K := hTK c' (le_max_left _ _)
  have hcC : c • xs ∈ C := smul_mem hC hc0.le hxs.1
  have hc'C : c' • xs ∈ C := smul_mem hC (by linarith) hxs.1
  -- the lower orbit increases to `x*`
  have hinc : ∀ n, S^[n + 1] (c • xs) - S^[n] (c • xs) ∈ K := by
    intro n
    rw [Function.iterate_succ_apply]
    have h0 : S (c • xs) - c • xs ∈ K := by
      have := (hS3 xs hxs c hc0 hc1).1
      rwa [hfix] at this
    exact iterate_sub_mem hK hSC hS1 hcC (hSC hcC) h0 n
  obtain ⟨z₁, hz₁, hz₁up⟩ := exists_tendsto_of_monotone hK hinc (isCompact_closure_orbit hS2 hcC)
  -- the upper orbit decreases
  have hdec : ∀ n, S^[n] (c' • xs) - S^[n + 1] (c' • xs) ∈ K := by
    intro n
    rw [Function.iterate_succ_apply]
    have h0 : c' • xs - S (c' • xs) ∈ K := by
      have hmem : c' • xs ∈ C ∩ interior K :=
        ⟨hc'C, smul_mem_interior hK (by linarith) hxs.2⟩
      have h3 := (hS3 _ hmem c'⁻¹ (by positivity) (inv_lt_one_of_one_lt₀ hc'1)).1
      rw [smul_smul, inv_mul_cancel₀ (by positivity), one_smul, hfix] at h3
      have := smul_mem hK (by linarith : (0 : ℝ) ≤ c') h3
      rwa [smul_sub, smul_smul, mul_inv_cancel₀ (by positivity), one_smul] at this
    exact iterate_sub_mem hK hSC hS1 (hSC hc'C) hc'C h0 n
  obtain ⟨z₂, hz₂, -⟩ := exists_tendsto_of_antitone hK hdec (isCompact_closure_orbit hS2 hc'C)
  have hcc' : ∀ n, S^[n] (c' • xs) - S^[n] (c • xs) ∈ K := by
    have h : c' • xs - c • xs ∈ K := by
      rw [← sub_smul]; exact smul_mem hK (by linarith) (hCK hxs.1)
    exact iterate_sub_mem hK hSC hS1 hcC hc'C h
  obtain ⟨hz₁C, hSz₁⟩ := fixed_of_tendsto hC hSC hScont hcC hz₁
  obtain ⟨hz₂C, hSz₂⟩ := fixed_of_tendsto hC hSC hScont hc'C hz₂
  have hz₁int : z₁ ∈ interior K := by
    have := add_mem_interior hK (by simpa using hz₁up 0) (smul_mem_interior hK hc0 hxs.2)
    simpa using this
  have hz₁eq : z₁ = xs := huniq z₁ ⟨hz₁C, hz₁int⟩ hSz₁
  have hz₂z₁ : z₂ - z₁ ∈ K := sub_mem_of_tendsto hK hz₁ hz₂ hcc'
  have hz₂int : z₂ ∈ interior K := by
    have := add_mem_interior hK hz₂z₁ hz₁int
    simpa using this
  have hz₂eq : z₂ = xs := huniq z₂ ⟨hz₂C, hz₂int⟩ hSz₂
  -- squeeze
  have hlo : ∀ n, S^[n] x - S^[n] (c • xs) ∈ K := iterate_sub_mem hK hSC hS1 hcC hx.1 hcx
  have hhi : ∀ n, S^[n] (c' • xs) - S^[n] x ∈ K := iterate_sub_mem hK hSC hS1 hx.1 hc'C hc'x
  refine tendsto_of_isCompact_of_unique (isCompact_closure_orbit hS2 hx.1)
    (fun n => subset_closure ⟨n, rfl⟩) xs fun ψ hψ w hw => ?_
  have h1 : w - z₁ ∈ K := sub_mem_of_tendsto hK (hz₁.comp hψ) hw fun k => hlo (ψ k)
  have h2 : z₂ - w ∈ K := sub_mem_of_tendsto hK hw (hz₂.comp hψ) fun k => hhi (ψ k)
  rw [hz₁eq] at h1
  rw [hz₂eq] at h2
  exact eq_of_sub_mem_of_sub_mem hK h2 h1

/-- **Theorem C.1.3(2)**, given an eigenvector `f(x̃) = μ x̃`, `x̃ ∈ C ∩ Int K`, `μ > 1`. -/
theorem exists_fixed_of_one_lt (hK : IsCone K) (hC : IsCone C) (hCK : C ⊆ K)
    (hSC : MapsTo S C C) (hScont : ContinuousOn S C)
    (hS1 : S 0 = 0 ∧ ∀ x₁ ∈ C, ∀ x₂ ∈ C, x₂ - x₁ ∈ K \ {0} → S x₂ - S x₁ ∈ interior K)
    (hS2 : ∀ x ∈ C, IsCompact (closure (range fun n : ℕ => S^[n + 1] x)))
    (hS3 : ∀ x ∈ C ∩ interior K, ∀ lam : ℝ, 0 < lam → lam < 1 →
      S (lam • x) - lam • S x ∈ K \ {0})
    {f : X → X}
    (hS4 : ∀ x ∈ C, Tendsto (fun lam : ℝ => lam⁻¹ • S (lam • x)) (𝓝[>] 0) (𝓝 (f x)))
    {xt : X} (hxt : xt ∈ C ∩ interior K) {μ : ℝ} (hμ1 : 1 < μ) (heig : f xt = μ • xt) :
    ∃ xs ∈ C ∩ interior K, S xs = xs ∧ (∀ y ∈ C ∩ interior K, S y = y → y = xs) ∧
      ∀ x ∈ C \ {0}, Tendsto (fun n : ℕ => S^[n] x) atTop (𝓝 xs) := by
  -- a small multiple `λ̃ x̃` with `S(λ̃ x̃) ≥_K λ̃ x̃`, (C.3)
  have hopen : IsOpen {v : X | v - xt ∈ interior K} :=
    isOpen_interior.preimage (continuous_id.sub continuous_const)
  have hmemμ : f xt ∈ {v : X | v - xt ∈ interior K} := by
    change f xt - xt ∈ interior K
    rw [heig, show μ • xt - xt = (μ - 1) • xt by rw [sub_smul, one_smul]]
    exact smul_mem_interior hK (by linarith) hxt.2
  have hev := (hS4 xt hxt.1).eventually (hopen.mem_nhds hmemμ)
  have hev1 : ∀ᶠ lam in 𝓝[>] (0 : ℝ), lam < 1 :=
    nhdsWithin_le_nhds (eventually_lt_nhds zero_lt_one)
  obtain ⟨lam, hlam, hlam1, hlamK⟩ := (eventually_mem_nhdsWithin.and (hev1.and hev)).exists
  have hlam0 : (0 : ℝ) < lam := hlam
  have hy0 : S (lam • xt) - lam • xt ∈ K := by
    have := smul_mem hK hlam0.le (interior_subset hlamK)
    rwa [smul_sub, smul_smul, mul_inv_cancel₀ hlam0.ne', one_smul] at this
  have hy0C : lam • xt ∈ C := smul_mem hC hlam0.le hxt.1
  have hinc : ∀ n, S^[n + 1] (lam • xt) - S^[n] (lam • xt) ∈ K := by
    intro n
    rw [Function.iterate_succ_apply]
    exact iterate_sub_mem hK hSC hS1.2 hy0C (hSC hy0C) hy0 n
  obtain ⟨xs, hxs, hxsup⟩ := exists_tendsto_of_monotone hK hinc (isCompact_closure_orbit hS2 hy0C)
  obtain ⟨hxsC, hSxs⟩ := fixed_of_tendsto hC hSC hScont hy0C hxs
  have hxsint : xs ∈ interior K := by
    have := add_mem_interior hK (by simpa using hxsup 0) (smul_mem_interior hK hlam0 hxt.2)
    simpa using this
  have hxsmem : xs ∈ C ∩ interior K := ⟨hxsC, hxsint⟩
  refine ⟨xs, hxsmem, hSxs, fun y hy hSy => ?_, fun x hx => ?_⟩
  · exact eq_of_sub_mem_of_sub_mem hK (fixed_sub_mem_of_fixed hK hC hS1.2 hS3 hy hxsmem hSy hSxs)
      (fixed_sub_mem_of_fixed hK hC hS1.2 hS3 hxsmem hy hSxs hSy)
  · have hSx : S x ∈ C ∩ interior K := ⟨hSC hx.1, mem_interior_of_S1 hCK hC hS1.1 hS1.2 hx⟩
    have := tendsto_fixed_of_mem_interior hK hC hCK hSC hScont hS1.2 hS2 hS3 hxsmem hSxs hSx
    refine (tendsto_add_atTop_iff_nat 1).mp (this.congr fun n => ?_)
    rw [Function.iterate_succ_apply]

omit [NormedSpace ℝ X] in
/-- For `C = {0}` the Bonsall cone spectral radius of a map fixing `0` vanishes. -/
theorem bonsallConeSpectralRadius_singleton_zero {f : X → X} (hf0 : f 0 = 0) :
    bonsallConeSpectralRadius {0} f = 0 := by
  unfold bonsallConeSpectralRadius
  refine le_antisymm (limsup_le_of_le (by isBoundedDefault) ?_) zero_le
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hsup : (⨆ x ∈ ({0} : Set X), ⨆ (_ : ‖x‖ ≤ 1), ‖f^[n] x‖ₑ) = 0 := by
    refine le_antisymm (iSup₂_le fun x hx => iSup_le fun _ => ?_) zero_le
    rw [mem_singleton_iff.mp hx, Function.iterate_fixed hf0, eNorm_zero]
  rw [hsup, ENNReal.zero_rpow_of_pos (by positivity)]

/-- **Lam–Lou, Theorem C.1.3** (statement of `lamlou_thm_C_1_3`). -/
theorem thm_C_1_3
    {K C : Set X} (hK : IsSolidCone K) (hC : IsCone C) (hCK : C ⊆ K)
    {S : X → X} (hSC : MapsTo S C C) (hScont : ContinuousOn S C)
    (hS1 : S 0 = 0 ∧
      ∀ x₁ ∈ C, ∀ x₂ ∈ C, x₂ - x₁ ∈ K \ {0} → S x₂ - S x₁ ∈ interior K)
    (hS2 : ∀ x ∈ C, IsCompact (closure (range fun n : ℕ => S^[n + 1] x)))
    (hS3 : ∀ x ∈ C ∩ interior K, ∀ lam : ℝ, 0 < lam → lam < 1 →
      S (lam • x) - lam • S x ∈ K \ {0})
    {f : X → X} (hfC : MapsTo f C C) (hfc : IsCompactMapOn C f) (hfcont : ContinuousOn f C)
    (hS4 : ∀ x ∈ C, Tendsto (fun lam : ℝ => lam⁻¹ • S (lam • x)) (𝓝[>] 0) (𝓝 (f x))) :
    (C ≠ {0} → 0 < bonsallConeSpectralRadius C f) ∧
    (bonsallConeSpectralRadius C f ≤ 1 →
      ∀ x ∈ C, Tendsto (fun n : ℕ => S^[n] x) atTop (𝓝 0)) ∧
    (1 < bonsallConeSpectralRadius C f →
      ∃ xs ∈ C ∩ interior K, S xs = xs ∧ (∀ y ∈ C ∩ interior K, S y = y → y = xs) ∧
        ∀ x ∈ C \ {0}, Tendsto (fun n : ℕ => S^[n] x) atTop (𝓝 xs)) := by
  have hzero : C = {0} → bonsallConeSpectralRadius C f = 0 := fun h => by
    subst h; exact bonsallConeSpectralRadius_singleton_zero (limitMap_zero hC hS1.1 hS4)
  refine ⟨fun hne => ?_, fun hr => ?_, fun hr => ?_⟩
  · obtain ⟨xt, hxt, -, μ, hμ, heig, hrμ⟩ :=
      exists_eigenvector_bonsall hK hC hCK hSC hScont hS1 hS3 hfC hfc hfcont hS4 hne
    rw [hrμ]; exact ENNReal.ofReal_pos.mpr hμ
  · by_cases hne : C = {0}
    · intro x hx
      rw [hne, mem_singleton_iff] at hx
      subst hx
      simp only [Function.iterate_fixed hS1.1]
      exact tendsto_const_nhds
    obtain ⟨xt, hxt, -, μ, hμ, heig, hrμ⟩ :=
      exists_eigenvector_bonsall hK hC hCK hSC hScont hS1 hS3 hfC hfc hfcont hS4 hne
    rw [hrμ, ENNReal.ofReal_le_one] at hr
    exact tendsto_zero_of_le_one hK.1 hC hCK hSC hScont hS1 hS2 hS3 hS4 hxt hr heig
  · by_cases hne : C = {0}
    · rw [hzero hne] at hr; exact absurd hr (not_lt.mpr zero_le)
    obtain ⟨xt, hxt, -, μ, hμ, heig, hrμ⟩ :=
      exists_eigenvector_bonsall hK hC hCK hSC hScont hS1 hS3 hfC hfc hfcont hS4 hne
    rw [hrμ, ENNReal.one_lt_ofReal] at hr
    exact exists_fixed_of_one_lt hK.1 hC hCK hSC hScont hS1 hS2 hS3 hS4 hxt hr heig

end ReactionDiffusionLib.LamLou.AppC

end
