/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.LamLou.Internal.PrincipalEigen.Abstract

/-!
# The uniform spectral gap (abstract form of Lam–Lou, Theorem 1.3.6, item 2)

Lam–Lou, Theorem 1.3.6, item 2: "`μ₁ < inf Re μ`, where the infimum is taken over all eigenvalues
`μ` of (1.23) which are distinct from `μ₁`", read here as: some `δ > 0` has
`μ₁ + δ ≤ Re μ` for all of them.

The book's argument (pp. 17–18, (1.26)–(1.30)) shows that an eigenvalue `μ` with `Re μ ≤ μ₁`
equals `μ₁` (hypothesis `hd` below). This file adds the uniformity: if moreover the eigenvalues
with `μ₁ < Re μ ≤ μ₁ + 1` have bounded imaginary parts (hypothesis `hb`, proved for the PDE
problem in `PrincipalEigen.ImagBound`), then compactness of `T = (L + k)⁻¹` and the
Krein–Rutman gap `‖(μ + k)⁻¹‖ < r(T) − ε` (Theorem 1.3.4(2)) give a uniform `δ`.

## Main statements

* `ReactionDiffusionLib.LamLou.Internal.PrincipalEigen.exists_uniform_gap_of_resolvent`

## References

* K.-Y. Lam and Y. Lou, *Introduction to Reaction-Diffusion Equations*, Springer 2022,
  Theorem 1.3.4, Theorem 1.3.6 and its proof.
-/

public section

open Filter Topology Set Metric

namespace ReactionDiffusionLib.LamLou.Internal.PrincipalEigen

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- A resolvent eigenpair can be normalised: `‖(u, v)‖ = 1` in `X × X` (max norm). -/
theorem IsResolventEigen.exists_normalized {T : X →L[ℝ] X} {k : ℝ} {μ : ℂ} {u v : X}
    (h : IsResolventEigen T k μ u v) :
    ∃ u' v' : X, IsResolventEigen T k μ u' v' ∧ ‖((u', v') : X × X)‖ = 1 := by
  have hpos : 0 < ‖((u, v) : X × X)‖ := by
    rcases h.1 with hu | hv
    · exact norm_pos_iff.mpr fun h0 => hu (congrArg Prod.fst h0)
    · exact norm_pos_iff.mpr fun h0 => hv (congrArg Prod.snd h0)
  set s := ‖((u, v) : X × X)‖ with hs
  refine ⟨s⁻¹ • u, s⁻¹ • v, h.smul (inv_ne_zero hpos.ne'), ?_⟩
  have : ((s⁻¹ • u, s⁻¹ • v) : X × X) = s⁻¹ • ((u, v) : X × X) := rfl
  rw [this, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le), ← hs,
    inv_mul_cancel₀ hpos.ne']

/-- Norm bound for `a • u - b • v` in terms of the max norm of `(u, v)`. -/
theorem norm_smul_sub_smul_le (a b : ℝ) (u v : X) :
    ‖a • u - b • v‖ ≤ (|a| + |b|) * ‖((u, v) : X × X)‖ := by
  have hu : ‖u‖ ≤ ‖((u, v) : X × X)‖ := norm_fst_le ((u, v) : X × X)
  have hv : ‖v‖ ≤ ‖((u, v) : X × X)‖ := norm_snd_le ((u, v) : X × X)
  calc ‖a • u - b • v‖ ≤ ‖a • u‖ + ‖b • v‖ := norm_sub_le _ _
    _ = |a| * ‖u‖ + |b| * ‖v‖ := by rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
    _ ≤ |a| * ‖((u, v) : X × X)‖ + |b| * ‖((u, v) : X × X)‖ := by gcongr
    _ = _ := by ring

/-- **Uniform spectral gap, abstract form.** Let `T` be compact, `k, μ₁ ∈ ℝ` with
`0 < μ₁ + k`, and `ε > 0` with `‖(μ + k)⁻¹‖ < (μ₁ + k)⁻¹ − ε` for every resolvent eigenpair with
`μ ≠ μ₁` (Krein–Rutman gap for `T`, `r(T) = (μ₁ + k)⁻¹`). Assume
* (`hd`, book (1.26)–(1.30)) every eigenvalue `μ` with `Re μ ≤ μ₁` equals `μ₁`;
* (`hb`) the eigenvalues with `μ₁ < Re μ ≤ μ₁ + 1` have `|Im μ| ≤ M`.
Then some `δ > 0` has `μ₁ + δ ≤ Re μ` for every eigenvalue `μ ≠ μ₁`. -/
theorem exists_uniform_gap_of_resolvent [CompleteSpace X] {T : X →L[ℝ] X}
    (hT : IsCompactOperator T) {k μ₁ ε : ℝ} (hμk : 0 < μ₁ + k) (hε : 0 < ε)
    (hgap : ∀ (μ : ℂ) (u v : X), IsResolventEigen T k μ u v → μ ≠ (μ₁ : ℂ) →
      ‖((μ + k : ℂ))⁻¹‖ < (μ₁ + k)⁻¹ - ε)
    (hd : ∀ (μ : ℂ) (u v : X), IsResolventEigen T k μ u v → μ.re ≤ μ₁ → μ = μ₁)
    (hb : ∃ M : ℝ, ∀ (μ : ℂ) (u v : X), IsResolventEigen T k μ u v → μ₁ < μ.re →
      μ.re ≤ μ₁ + 1 → |μ.im| ≤ M) :
    ∃ δ > 0, ∀ (μ : ℂ) (u v : X), IsResolventEigen T k μ u v → μ ≠ (μ₁ : ℂ) →
      μ₁ + δ ≤ μ.re := by
  obtain ⟨M, hM⟩ := hb
  by_contra hcon
  push Not at hcon
  have hseq : ∀ n : ℕ, ∃ (μ : ℂ) (u v : X), IsResolventEigen T k μ u v ∧ μ ≠ (μ₁ : ℂ) ∧
      μ.re < μ₁ + 1 / ((n : ℝ) + 1) ∧ ‖((u, v) : X × X)‖ = 1 := by
    intro n
    obtain ⟨μ, u, v, hμ, hne, hlt⟩ := hcon (1 / ((n : ℝ) + 1)) (by positivity)
    obtain ⟨u', v', hμ', hn⟩ := hμ.exists_normalized
    exact ⟨μ, u', v', hμ', hne, hlt, hn⟩
  choose μ u v hμ hne hlt hnorm using hseq
  have hinv_le : ∀ n : ℕ, 1 / ((n : ℝ) + 1) ≤ 1 := fun n => by
    rw [div_le_one (by positivity)]; linarith [n.cast_nonneg (α := ℝ)]
  -- `μ₁ < Re μₙ < μ₁ + 1` and `|Im μₙ| ≤ M`
  have hre_gt : ∀ n, μ₁ < (μ n).re := fun n => by
    by_contra h
    exact hne n (hd _ _ _ (hμ n) (not_lt.mp h))
  have hre_lt : ∀ n, (μ n).re ≤ μ₁ + 1 := fun n => by linarith [hlt n, hinv_le n]
  have him : ∀ n, |(μ n).im| ≤ M := fun n => hM _ _ _ (hμ n) (hre_gt n) (hre_lt n)
  -- the bounded set of eigenvalues and the compact set of eigenvectors
  set B : ℝ := |μ₁| + 1 + M with hB
  have hμB : ∀ n, ‖μ n‖ ≤ B := fun n => by
    have h1 : |(μ n).re| ≤ |μ₁| + 1 := by
      rw [abs_le]; constructor <;> [linarith [hre_gt n, neg_abs_le μ₁];
        linarith [hre_lt n, le_abs_self μ₁]]
    calc ‖μ n‖ ≤ |(μ n).re| + |(μ n).im| := Complex.norm_le_abs_re_add_abs_im _
      _ ≤ _ := by linarith [him n]
  set R : ℝ := (B + |k|) + B with hR
  obtain ⟨C, hC, hCsub⟩ := hT.image_closedBall_subset_compact R
  have hcoef : ∀ n, |(μ n).re + k| + |(μ n).im| ≤ R := fun n => by
    have h1 : |(μ n).re| ≤ B := (Complex.abs_re_le_norm _).trans (hμB n)
    have h2 : |(μ n).im| ≤ B := (Complex.abs_im_le_norm _).trans (hμB n)
    have h3 : |(μ n).re + k| ≤ |(μ n).re| + |k| := abs_add_le _ _
    linarith
  have huC : ∀ n, u n ∈ C := fun n => by
    refine hCsub ⟨_, ?_, ((hμ n).2.1).symm⟩
    rw [mem_closedBall, dist_zero_right]
    calc _ ≤ (|(μ n).re + k| + |(μ n).im|) * ‖((u n, v n) : X × X)‖ :=
          norm_smul_sub_smul_le _ _ _ _
      _ ≤ R := by rw [hnorm n, mul_one]; exact hcoef n
  have hvC : ∀ n, v n ∈ C := fun n => by
    refine hCsub ⟨_, ?_, ((hμ n).2.2).symm⟩
    rw [mem_closedBall, dist_zero_right]
    have : (μ n).im • u n + ((μ n).re + k) • v n =
        (μ n).im • u n - (-((μ n).re + k)) • v n := by rw [neg_smul, sub_neg_eq_add]
    rw [this]
    calc _ ≤ (|(μ n).im| + |-((μ n).re + k)|) * ‖((u n, v n) : X × X)‖ :=
          norm_smul_sub_smul_le _ _ _ _
      _ ≤ R := by rw [hnorm n, mul_one, abs_neg, add_comm]; exact hcoef n
  -- extract a convergent subsequence
  have hcpt : IsCompact (closedBall (0 : ℂ) B ×ˢ (C ×ˢ C)) :=
    (isCompact_closedBall _ _).prod (hC.prod hC)
  obtain ⟨⟨μs, us, vs⟩, -, φ, hφ, hlim⟩ := hcpt.tendsto_subseq (x := fun n => (μ n, u n, v n))
    fun n => ⟨by simpa [mem_closedBall, dist_zero_right] using hμB n, huC n, hvC n⟩
  have hμlim : Tendsto (fun n => μ (φ n)) atTop (𝓝 μs) :=
    (continuous_fst.tendsto _).comp hlim
  have hulim : Tendsto (fun n => u (φ n)) atTop (𝓝 us) :=
    ((continuous_fst.comp continuous_snd).tendsto _).comp hlim
  have hvlim : Tendsto (fun n => v (φ n)) atTop (𝓝 vs) :=
    ((continuous_snd.comp continuous_snd).tendsto _).comp hlim
  have hre_lim : Tendsto (fun n => (μ (φ n)).re) atTop (𝓝 μs.re) :=
    (Complex.continuous_re.tendsto _).comp hμlim
  have him_lim : Tendsto (fun n => (μ (φ n)).im) atTop (𝓝 μs.im) :=
    (Complex.continuous_im.tendsto _).comp hμlim
  -- the limit is an eigenpair
  have hlimeig : IsResolventEigen T k μs us vs := by
    refine ⟨?_, ?_, ?_⟩
    · have hn : Tendsto (fun n => ‖((u (φ n), v (φ n)) : X × X)‖) atTop
          (𝓝 ‖((us, vs) : X × X)‖) := (hulim.prodMk_nhds hvlim).norm
      have h1 : ‖((us, vs) : X × X)‖ = 1 := by
        refine tendsto_nhds_unique hn ?_
        simp only [hnorm]
        exact tendsto_const_nhds
      by_contra h0
      push Not at h0
      rw [h0.1, h0.2] at h1
      simp at h1
    · have h1 : Tendsto (fun n => T (((μ (φ n)).re + k) • u (φ n) - (μ (φ n)).im • v (φ n)))
          atTop (𝓝 (T ((μs.re + k) • us - μs.im • vs))) :=
        (T.continuous.tendsto _).comp
          (((hre_lim.add_const k).smul hulim).sub (him_lim.smul hvlim))
      have h2 : (fun n => T (((μ (φ n)).re + k) • u (φ n) - (μ (φ n)).im • v (φ n))) =
          fun n => u (φ n) := funext fun n => ((hμ (φ n)).2.1).symm
      rw [h2] at h1
      exact tendsto_nhds_unique hulim h1
    · have h1 : Tendsto (fun n => T ((μ (φ n)).im • u (φ n) + ((μ (φ n)).re + k) • v (φ n)))
          atTop (𝓝 (T (μs.im • us + (μs.re + k) • vs))) :=
        (T.continuous.tendsto _).comp
          ((him_lim.smul hulim).add ((hre_lim.add_const k).smul hvlim))
      have h2 : (fun n => T ((μ (φ n)).im • u (φ n) + ((μ (φ n)).re + k) • v (φ n))) =
          fun n => v (φ n) := funext fun n => ((hμ (φ n)).2.2).symm
      rw [h2] at h1
      exact tendsto_nhds_unique hvlim h1
  -- `Re μ* ≤ μ₁`, hence `μ* = μ₁`
  have hφn : Tendsto (fun n => μ₁ + 1 / ((φ n : ℝ) + 1)) atTop (𝓝 μ₁) := by
    have h0 : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    simpa using tendsto_const_nhds.add (h0.comp hφ.tendsto_atTop)
  have hres : μs.re ≤ μ₁ :=
    le_of_tendsto_of_tendsto' hre_lim hφn fun n => (hlt (φ n)).le
  have hμs : μs = μ₁ := hd _ _ _ hlimeig hres
  -- contradiction with the Krein–Rutman gap
  have hk0 : ((μ₁ : ℂ) + k) ≠ 0 := by
    intro h0
    have := congrArg Complex.re h0
    simp at this
    linarith
  have hinvlim : Tendsto (fun n => ‖((μ (φ n) + k : ℂ))⁻¹‖) atTop (𝓝 ‖((μ₁ + k : ℂ))⁻¹‖) := by
    have : Tendsto (fun n => (μ (φ n) + k : ℂ)) atTop (𝓝 ((μ₁ : ℂ) + k)) := by
      rw [← hμs]; exact hμlim.add_const _
    exact ((this.inv₀ hk0)).norm
  have hle : ‖((μ₁ + k : ℂ))⁻¹‖ ≤ (μ₁ + k)⁻¹ - ε :=
    le_of_tendsto' hinvlim fun n => (hgap _ _ _ (hμ (φ n)) (hne (φ n))).le
  have hval : ‖((μ₁ + k : ℂ))⁻¹‖ = (μ₁ + k)⁻¹ := by
    rw [norm_inv]
    have : ((μ₁ : ℂ) + k) = ((μ₁ + k : ℝ) : ℂ) := by push_cast; ring
    rw [this, Complex.norm_real, Real.norm_of_nonneg hμk.le]
  rw [hval] at hle
  linarith

/-- **Abstract form of Lam–Lou, Theorem 1.3.6 (items 1–4).** Let `K` be a solid cone in a
nontrivial real Banach space, `T` compact with `T(K \ {0}) ⊆ int K` (`T = (L + k)⁻¹`). Assume
* (`hd`, book (1.26)–(1.30)) for every `μ₁ ∈ ℝ` with an eigenvector `φ₁ ∈ int K`, every
  eigenvalue `μ` with `Re μ ≤ μ₁` equals `μ₁`;
* (`hb`) eigenvalues with real part in a bounded band `[a, b]` have bounded imaginary part.
Then there is `μ₁ ∈ ℝ` with `μ₁ + k > 0` and an eigenvector `φ₁ ∈ int K` such that every
eigenvector for `μ₁` is a multiple of `φ₁`, there is no generalized eigenvector
`ψ = T((μ₁ + k) ψ + φ₁)`, some `δ > 0` has `μ₁ + δ ≤ Re μ` for every eigenvalue `μ ≠ μ₁`, and
`μ₁` is the only real eigenvalue with an eigenvector in `K \ {0}`. -/
theorem exists_principal_of_resolvent_of_gap [CompleteSpace X] [Nontrivial X] {K : Set X}
    (hK : IsSolidCone K) {T : X →L[ℝ] X} (hT : IsCompactOperator T)
    (hTK : T '' (K \ {0}) ⊆ interior K) (k : ℝ)
    (hd : ∀ (μ₁ : ℝ) (φ₁ : X), φ₁ ∈ interior K → φ₁ = T ((μ₁ + k) • φ₁) →
      ∀ (μ : ℂ) (u v : X), IsResolventEigen T k μ u v → μ.re ≤ μ₁ → μ = μ₁)
    (hb : ∀ a b : ℝ, ∃ M : ℝ, ∀ (μ : ℂ) (u v : X), IsResolventEigen T k μ u v → a ≤ μ.re →
      μ.re ≤ b → |μ.im| ≤ M) :
    ∃ μ₁ : ℝ, 0 < μ₁ + k ∧ ∃ φ₁ ∈ interior K, φ₁ = T ((μ₁ + k) • φ₁) ∧
      (∀ φ : X, φ = T ((μ₁ + k) • φ) → ∃ s : ℝ, φ = s • φ₁) ∧
      (¬ ∃ ψ : X, ψ = T ((μ₁ + k) • ψ + φ₁)) ∧
      (∃ δ > 0, ∀ (μ : ℂ) (u v : X), IsResolventEigen T k μ u v → μ ≠ (μ₁ : ℂ) →
        μ₁ + δ ≤ μ.re) ∧
      ∀ μ : ℝ, ∀ φ ∈ K \ {0}, φ = T ((μ + k) • φ) → μ = μ₁ := by
  obtain ⟨hr, ⟨φ₁, hφ₁K, hφ₁, hgeom, halg⟩, huniq, ε, hε, hgap⟩ :=
    exists_principal_of_resolvent hK hT hTK k
  set r := gelfandRadius T with hr_def
  have hμk : 0 < r⁻¹ - k + k := by rw [sub_add_cancel]; exact inv_pos.mpr hr
  have hgap' : ∀ (μ : ℂ) (u v : X), IsResolventEigen T k μ u v → μ ≠ ((r⁻¹ - k : ℝ) : ℂ) →
      ‖((μ + k : ℂ))⁻¹‖ < (r⁻¹ - k + k)⁻¹ - ε := by
    intro μ u v hμ hne
    rw [sub_add_cancel, inv_inv]
    exact hgap μ u v hμ hne
  obtain ⟨M, hM⟩ := hb (r⁻¹ - k) (r⁻¹ - k + 1)
  obtain ⟨δ, hδ, hδgap⟩ := exists_uniform_gap_of_resolvent hT hμk hε hgap'
    (hd _ φ₁ hφ₁K hφ₁) ⟨M, fun μ u v hμ h1 h2 => hM μ u v hμ h1.le h2⟩
  exact ⟨r⁻¹ - k, hμk, φ₁, hφ₁K, hφ₁, hgeom, halg, ⟨δ, hδ, hδgap⟩, huniq⟩

end ReactionDiffusionLib.LamLou.Internal.PrincipalEigen

end
