/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.LamLou.AppC.IsCompactMapOn
public import ReactionDiffusionLib.LamLou.Internal.AppC.ConeOrder
import Mathlib.Analysis.Normed.Module.Convex
import PaperLib.Topology.FixedPoint.Himmelberg

/-!
# A positive eigenvector of a strongly positive homogeneous compact map

Let `C ⊆ K` be cones (Lam–Lou, Definition B.2.1(1)) and `f : C → C` compact, continuous,
positively homogeneous of degree one, monotone with respect to `K`, with `f(x) ≫_K 0` for
`x ∈ C \ {0}`. If `C ≠ {0}`, then `f` has an eigenvector `x̃ ∈ C ∩ Int K` with a positive
eigenvalue `μ`. This is the case of Lam–Lou, Corollary B.4.4, used in the proof of Lemma C.1.2(5).

The proof applies the Schauder fixed point theorem (PaperLib's single-valued Himmelberg theorem)
to `x ↦ (f(x) + εu)/‖f(x) + εu‖` on `C ∩ B̄(0, 1)` and lets `ε → 0`; the eigenvalues of the
approximations stay above a positive constant because `f(u) ≥_K c u` for some `c > 0`.

## Main results

* `ReactionDiffusionLib.LamLou.AppC.exists_eigenvector_of_strongly_positive`

## References

* K.-Y. Lam and Y. Lou, *Introduction to Reaction-Diffusion Equations*, Springer 2022,
  Appendix B, Corollary B.4.4, and Appendix C, Lemma C.1.2.
* M. A. Krasnosel'skii, *Positive solutions of operator equations*, Noordhoff, 1964.
-/

public section

namespace ReactionDiffusionLib.LamLou.AppC

open Set Filter Topology Metric

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {K C : Set X} {f : X → X}

/-- If `X` has a nonzero vector, `0` is not an interior point of a cone. -/
theorem zero_notMem_interior (hK : IsCone K) {e : X} (he : e ≠ 0) : (0 : X) ∉ interior K := by
  intro h0
  obtain ⟨s, hs, h1⟩ := exists_sub_smul_mem_of_mem_interior h0 e
  obtain ⟨s', hs', h2⟩ := exists_sub_smul_mem_of_mem_interior h0 (-e)
  have ha : -(s • e) ∈ K := by simpa using h1 s hs.le le_rfl
  have hb : s' • e ∈ K := by simpa using h2 s' hs'.le le_rfl
  have hc : s • e ∈ K := by
    have := smul_mem hK (div_nonneg hs.le hs'.le) hb
    rwa [smul_smul, div_mul_cancel₀ s hs'.ne'] at this
  have := eq_zero_of_neg_mem hK hc ha
  exact he ((smul_eq_zero.mp this).resolve_left hs.ne')

/-- An interior point dominates the unit ball up to a multiple. -/
theorem exists_smul_sub_mem_of_norm_le_one {x : X} (hK : IsCone K) (hx : x ∈ interior K) :
    ∃ T : ℝ, 0 < T ∧ ∀ y : X, ‖y‖ ≤ 1 → T • x - y ∈ K := by
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hx)
  refine ⟨2 / δ, by positivity, fun y hy => ?_⟩
  have hmem : x - (δ / 2) • y ∈ K := by
    refine hball ?_
    rw [mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul,
      Real.norm_of_nonneg (by positivity)]
    nlinarith [norm_nonneg y]
  have := smul_mem hK (by positivity : (0 : ℝ) ≤ 2 / δ) hmem
  convert this using 1
  rw [smul_sub, smul_smul]
  field_simp
  simp

/-- `f` is bounded on the unit ball of `C`, hence `‖f x‖ ≤ M ‖x‖` on `C`. -/
theorem exists_norm_le_of_isCompactMapOn (hC : IsCone C) (hfc : IsCompactMapOn C f)
    (hhom : ∀ x ∈ C, ∀ lam : ℝ, 0 ≤ lam → f (lam • x) = lam • f x) :
    ∃ M ≥ 0, ∀ x ∈ C, ‖f x‖ ≤ M * ‖x‖ := by
  have hB : Bornology.IsBounded (C ∩ closedBall 0 1) :=
    isBounded_closedBall.subset inter_subset_right
  obtain ⟨M, hM⟩ := isBounded_iff_forall_norm_le.mp
    ((hfc _ inter_subset_left hB).isBounded.subset subset_closure)
  refine ⟨max M 0, le_max_right _ _, fun x hx => ?_⟩
  by_cases hx0 : x = 0
  · have h0 : f 0 = 0 := by
      have := hhom 0 (zero_mem hC) 0 le_rfl
      simpa using this
    subst hx0; simp [h0]
  have hn : 0 < ‖x‖ := norm_pos_iff.mpr hx0
  have hy : ‖x‖⁻¹ • x ∈ C ∩ closedBall 0 1 := by
    refine ⟨smul_mem hC (inv_nonneg.mpr hn.le) hx, ?_⟩
    rw [mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hn.le),
      inv_mul_cancel₀ hn.ne']
  have h1 := hM _ ⟨_, hy, rfl⟩
  have h2 : f x = ‖x‖ • f (‖x‖⁻¹ • x) := by
    rw [hhom x hx _ (inv_nonneg.mpr hn.le), smul_smul, mul_inv_cancel₀ hn.ne', one_smul]
  rw [h2, norm_smul, Real.norm_of_nonneg hn.le, mul_comm]
  exact mul_le_mul_of_nonneg_right (h1.trans (le_max_left _ _)) hn.le

/-- `y + εu ≠ 0` for `y ∈ C`, `u ∈ C \ {0}`, `ε > 0`. -/
theorem add_smul_ne_zero (hK : IsCone K) (hC : IsCone C) (hCK : C ⊆ K) {u : X} (hu : u ∈ C)
    (hu0 : u ≠ 0) {ε : ℝ} (hε : 0 < ε) {y : X} (hy : y ∈ C) : y + ε • u ≠ 0 := by
  intro h
  have h1 : ε • u ∈ K := hCK (smul_mem hC hε.le hu)
  have h2 : -(ε • u) ∈ K := by
    rw [show -(ε • u) = y from (eq_neg_of_add_eq_zero_left h).symm]; exact hCK hy
  have := eq_zero_of_neg_mem hK h1 h2
  exact hu0 ((smul_eq_zero.mp this).resolve_left hε.ne')

/-- The Schauder step: for `ε > 0` and `u ∈ C \ {0}`, there is `x ∈ C` with `‖x‖ = 1` and
`f(x) + εu = ‖f(x) + εu‖ x`. -/
theorem exists_schauder_step (hK : IsCone K) (hC : IsCone C) (hCK : C ⊆ K)
    (hfC : MapsTo f C C) (hfc : IsCompactMapOn C f) (hfcont : ContinuousOn f C)
    {u : X} (hu : u ∈ C) (hu0 : u ≠ 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ x ∈ C, ‖x‖ = 1 ∧ f x + ε • u = ‖f x + ε • u‖ • x := by
  set B := C ∩ closedBall (0 : X) 1 with hBdef
  have hBC : B ⊆ C := inter_subset_left
  have hne : ∀ y ∈ C, y + ε • u ≠ 0 := fun y hy => add_smul_ne_zero hK hC hCK hu hu0 hε hy
  have hcl : closure (f '' B) ⊆ C :=
    closure_minimal (image_subset_iff.mpr fun x hx => hfC (hBC hx)) (isClosed hC)
  have hcpt : IsCompact (closure (f '' B)) :=
    hfc B hBC (isBounded_closedBall.subset inter_subset_right)
  set N : X → X := fun z => ‖z‖⁻¹ • z
  set T := N '' ((fun y => y + ε • u) '' closure (f '' B))
  have hNcont : ContinuousOn N {z | z ≠ 0} :=
    ((continuous_norm.continuousOn).inv₀ fun z hz => norm_ne_zero_iff.mpr hz).smul
      continuousOn_id
  have hTcpt : IsCompact T := by
    refine (hcpt.image (continuous_id.add continuous_const)).image_of_continuousOn (hNcont.mono ?_)
    rintro _ ⟨y, hy, rfl⟩
    exact hne y (hcl hy)
  have hNmem : ∀ y ∈ C, N (y + ε • u) ∈ B ∧ ‖N (y + ε • u)‖ = 1 := by
    intro y hy
    have hz := hne y hy
    have hn : 0 < ‖y + ε • u‖ := norm_pos_iff.mpr hz
    have hnorm : ‖N (y + ε • u)‖ = 1 := by
      simp only [N]
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hn.le), inv_mul_cancel₀ hn.ne']
    refine ⟨⟨smul_mem hC (inv_nonneg.mpr hn.le) (add_mem hC hy (smul_mem hC hε.le hu)), ?_⟩,
      hnorm⟩
    rw [mem_closedBall, dist_zero_right, hnorm]
  have hTB : T ⊆ B := by
    rintro _ ⟨_, ⟨y, hy, rfl⟩, rfl⟩
    exact (hNmem y (hcl hy)).1
  have hgcont : ContinuousOn (fun x => N (f x + ε • u)) B := by
    refine hNcont.comp ((hfcont.mono hBC).add continuousOn_const) ?_
    intro x hx
    exact hne (f x) (hfC (hBC hx))
  have hgmaps : MapsTo (fun x => N (f x + ε • u)) B T := by
    intro x hx
    exact ⟨_, ⟨f x, subset_closure ⟨x, hx, rfl⟩, rfl⟩, rfl⟩
  have hBne : B.Nonempty := ⟨0, zero_mem hC, by simp⟩
  have hBconv : Convex ℝ B := hC.1.2.inter (convex_closedBall 0 1)
  obtain ⟨x, hxT, hfix⟩ :=
    PaperLib.exists_isFixedPt_of_mapsTo_isCompact hBne hBconv hTcpt hTB hgcont hgmaps
  have hxC : x ∈ C := hBC (hTB hxT)
  have hfix' : N (f x + ε • u) = x := hfix
  have hnorm1 : ‖x‖ = 1 := by rw [← hfix']; exact (hNmem (f x) (hfC hxC)).2
  refine ⟨x, hxC, hnorm1, ?_⟩
  have hn : 0 < ‖f x + ε • u‖ := norm_pos_iff.mpr (hne _ (hfC hxC))
  have h2 : ‖f x + ε • u‖ • N (f x + ε • u) = f x + ε • u := by
    simp only [N]; rw [smul_smul, mul_inv_cancel₀ hn.ne', one_smul]
  rw [hfix'] at h2
  exact h2.symm

/-- The eigenvalues of the Schauder approximations are bounded below: if `f(u) ≥_K c u`,
`u ∈ C \ {0}`, and `f(x) + εu = μx` with `x ∈ C`, `ε, μ > 0`, then `c < μ`. -/
theorem lt_of_schauder_step (hK : IsCone K) (hC : IsCone C) (hCK : C ⊆ K)
    (hhom : ∀ x ∈ C, ∀ lam : ℝ, 0 ≤ lam → f (lam • x) = lam • f x)
    (hmono : ∀ x ∈ C, ∀ y ∈ C, y - x ∈ K → f y - f x ∈ K)
    {u : X} (hu : u ∈ C) (hu0 : u ≠ 0) {c : ℝ} (hc : f u - c • u ∈ K)
    {x : X} (hx : x ∈ C) {ε μ : ℝ} (hε : 0 < ε) (hμ : 0 < μ) (heq : f x + ε • u = μ • x) :
    c < μ := by
  by_contra hcμ
  rw [not_lt] at hcμ
  set a : ℝ := ε / μ with ha
  have ha0 : 0 < a := div_pos hε hμ
  have hind : ∀ n : ℕ, x - ((n : ℝ) * a) • u ∈ K := by
    intro n
    induction n with
    | zero => simpa using hCK hx
    | succ n ih =>
      set b : ℝ := (n : ℝ) * a
      have hb : 0 ≤ b := by positivity
      have h1 : f x - f (b • u) ∈ K := hmono _ (smul_mem hC hb hu) _ hx ih
      rw [hhom u hu b hb] at h1
      have h2 : b • f u - (b * μ) • u ∈ K := by
        have e1 := smul_mem hK hb hc
        have e2 := smul_mem hK (mul_nonneg hb (sub_nonneg.mpr hcμ)) (hCK hu)
        have := add_mem hK e1 e2
        convert this using 1
        rw [smul_sub, smul_smul, mul_sub, sub_smul]; abel
      have h3 : μ • x - (b * μ + ε) • u ∈ K := by
        have := add_mem hK h1 h2
        rw [← heq]
        convert this using 1
        rw [add_smul]; abel
      have h4 := smul_mem hK (inv_nonneg.mpr hμ.le) h3
      convert h4 using 1
      rw [smul_sub, smul_smul, inv_mul_cancel₀ hμ.ne', one_smul, smul_smul]
      congr 2
      simp only [b, a, Nat.cast_succ]
      field_simp
  have hlim : Tendsto (fun n : ℕ => ((n : ℝ) * a)⁻¹ • x - u) atTop (𝓝 ((0 : ℝ) • x - u)) := by
    refine Tendsto.sub (Tendsto.smul_const ?_ x) tendsto_const_nhds
    exact tendsto_inv_atTop_zero.comp (Tendsto.atTop_mul_const ha0 tendsto_natCast_atTop_atTop)
  rw [zero_smul, zero_sub] at hlim
  have hev : ∀ᶠ n : ℕ in atTop, ((n : ℝ) * a)⁻¹ • x - u ∈ K := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hpos : 0 < (n : ℝ) * a := mul_pos (by exact_mod_cast hn) ha0
    have := smul_mem hK (inv_nonneg.mpr hpos.le) (hind n)
    rwa [smul_sub, smul_smul, inv_mul_cancel₀ hpos.ne', one_smul] at this
  have hneg : -u ∈ K := (isClosed hK).mem_of_tendsto hlim hev
  exact hu0 (eq_zero_of_neg_mem hK (hCK hu) hneg)

/-- **Eigenvector** (case of Lam–Lou, Corollary B.4.4): a compact, continuous, positively
homogeneous, monotone map `f : C → C` with `f(C \ {0}) ⊆ Int K` and `C ≠ {0}` has an
eigenvector in `C ∩ Int K` with a positive eigenvalue. -/
theorem exists_eigenvector_of_strongly_positive (hK : IsCone K) (hC : IsCone C) (hCK : C ⊆ K)
    (hfC : MapsTo f C C) (hfc : IsCompactMapOn C f) (hfcont : ContinuousOn f C)
    (hhom : ∀ x ∈ C, ∀ lam : ℝ, 0 ≤ lam → f (lam • x) = lam • f x)
    (hmono : ∀ x ∈ C, ∀ y ∈ C, y - x ∈ K → f y - f x ∈ K)
    (hpos : ∀ x ∈ C \ {0}, f x ∈ interior K) {e : X} (he : e ∈ C) (he0 : e ≠ 0) :
    ∃ x ∈ C ∩ interior K, x ≠ 0 ∧ ∃ μ : ℝ, 0 < μ ∧ f x = μ • x := by
  -- the perturbation direction `u = f(e)` and the constant `c`
  set u := f e with hudef
  have huC : u ∈ C := hfC he
  have huK : u ∈ interior K := hpos e ⟨he, he0⟩
  have hu0 : u ≠ 0 := fun h => zero_notMem_interior hK he0 (h ▸ huK)
  obtain ⟨c, hc0, hcK⟩ := exists_sub_smul_mem_of_mem_interior (hpos u ⟨huC, hu0⟩) u
  have hc : f u - c • u ∈ K := hcK c hc0.le le_rfl
  obtain ⟨M, hM0, hM⟩ := exists_norm_le_of_isCompactMapOn hC hfc hhom
  -- the approximations
  have hstep := fun k : ℕ => exists_schauder_step hK hC hCK hfC hfc hfcont huC hu0
    (by positivity : (0 : ℝ) < 1 / ((k : ℝ) + 1))
  choose x hxC hx1 hxeq using hstep
  set ε : ℕ → ℝ := fun k => 1 / ((k : ℝ) + 1)
  set μ : ℕ → ℝ := fun k => ‖f (x k) + ε k • u‖
  have hε0 : ∀ k, 0 < ε k := fun k => by positivity
  have hε1 : ∀ k, ε k ≤ 1 := fun k => by
    simp only [ε]; rw [div_le_one (by positivity)]; linarith [(k.cast_nonneg : (0 : ℝ) ≤ k)]
  have hμpos : ∀ k, 0 < μ k := fun k =>
    norm_pos_iff.mpr (add_smul_ne_zero hK hC hCK huC hu0 (hε0 k) (hfC (hxC k)))
  have hμc : ∀ k, c ≤ μ k := fun k =>
    (lt_of_schauder_step hK hC hCK hhom hmono huC hu0 hc (hxC k) (hε0 k) (hμpos k)
      (hxeq k)).le
  have hμM : ∀ k, μ k ≤ M + ‖u‖ := fun k => by
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, Real.norm_of_nonneg (hε0 k).le]
    have h1 := hM (x k) (hxC k)
    rw [hx1 k, mul_one] at h1
    nlinarith [norm_nonneg u, hε1 k]
  -- compactness of `(f(x_k), μ_k)`
  set B := C ∩ closedBall (0 : X) 1
  have hcpt : IsCompact (closure (f '' B)) :=
    hfc B inter_subset_left (isBounded_closedBall.subset inter_subset_right)
  have hxB : ∀ k, x k ∈ B := fun k => ⟨hxC k, by simp [hx1 k]⟩
  have hpair : ∀ k, (f (x k), μ k) ∈ closure (f '' B) ×ˢ Icc c (M + ‖u‖) :=
    fun k => ⟨subset_closure ⟨x k, hxB k, rfl⟩, hμc k, hμM k⟩
  obtain ⟨⟨v, μ₀⟩, ⟨-, hμ₀⟩, φ, hφ, hlim⟩ := (hcpt.prod isCompact_Icc).tendsto_subseq hpair
  have hfv : Tendsto (fun k => f (x (φ k))) atTop (𝓝 v) := (continuous_fst.tendsto _).comp hlim
  have hμv : Tendsto (fun k => μ (φ k)) atTop (𝓝 μ₀) := (continuous_snd.tendsto _).comp hlim
  have hμ₀pos : 0 < μ₀ := hc0.trans_le hμ₀.1
  have hεv : Tendsto (fun k => ε (φ k)) atTop (𝓝 0) :=
    (tendsto_one_div_add_atTop_nhds_zero_nat).comp hφ.tendsto_atTop
  have hxk : ∀ k, x k = (μ k)⁻¹ • (f (x k) + ε k • u) := fun k => by
    rw [hxeq k, smul_smul, inv_mul_cancel₀ (hμpos k).ne', one_smul]
  have hxlim : Tendsto (fun k => x (φ k)) atTop (𝓝 (μ₀⁻¹ • v)) := by
    have := (hμv.inv₀ hμ₀pos.ne').smul (hfv.add (hεv.smul_const u))
    rw [zero_smul, add_zero] at this
    exact this.congr fun k => (hxk (φ k)).symm
  set xt := μ₀⁻¹ • v
  have hxtC : xt ∈ C := (isClosed hC).mem_of_tendsto hxlim (Eventually.of_forall fun k => hxC _)
  have hxt1 : ‖xt‖ = 1 := by
    have := (continuous_norm.tendsto _).comp hxlim
    exact tendsto_nhds_unique this (by simp [Function.comp_def, hx1])
  have hxt0 : xt ≠ 0 := by intro h; simp [h] at hxt1
  have hfxt : f xt = v := by
    have hw : Tendsto (fun k => x (φ k)) atTop (𝓝[C] xt) :=
      tendsto_nhdsWithin_iff.mpr ⟨hxlim, Eventually.of_forall fun k => hxC _⟩
    exact tendsto_nhds_unique ((hfcont xt hxtC).tendsto.comp hw) hfv
  have heig : f xt = μ₀ • xt := by
    rw [hfxt]; simp only [xt]; rw [smul_smul, mul_inv_cancel₀ hμ₀pos.ne', one_smul]
  have hxtK : xt ∈ interior K := by
    have h1 := smul_mem_interior hK (inv_pos.mpr hμ₀pos) (hpos xt ⟨hxtC, hxt0⟩)
    rwa [heig, smul_smul, inv_mul_cancel₀ hμ₀pos.ne', one_smul] at h1
  exact ⟨xt, ⟨hxtC, hxtK⟩, hxt0, μ₀, hμ₀pos, heig⟩

end ReactionDiffusionLib.LamLou.AppC

end
