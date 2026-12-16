/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.Krylov.Internal.Ch02.HigherKMolClass

/-!
# Mollification in `x` of Sobolev functions; limits in `W^{1,k+2}_2`

* For `u ∈ W^{1,2}_2(ℝ^{d+1}_T)` and a kernel family `K`, `xmol u (K ·) ∈ W^{1,k+2}_2` for every
  `k` (`isW1k2pSobolev_xmol`), and derivatives move from the kernel to `u` up to order two.
* For `f ∈ W^{0,k}_2`, `xmol f (K α) = xmol (D^α f) (K 0)` a.e. for `|α| ≤ k`.
* `W^{1,k+2}_2` is closed under limits of all derivatives (`IsW1k2pSobolev.of_tendsto`), and
  sequences that are Cauchy in `L_2` converge (`exists_limit_of_bound`).
-/

@[expose] public section

namespace ReactionDiffusionLib.Krylov.HigherK

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

variable {d : ℕ} {T : WithBot ℝ}

/-- Convergence of mollifications under convergence of the functions (Young's inequality). -/
theorem tendsto_eLpNorm_xmol {g : ℝ × (Fin d → ℝ) → ℂ} {gm : ℕ → ℝ × (Fin d → ℝ) → ℂ}
    (hgm : ∀ m, MemLp (gm m) 2 (volume.restrict (halfSpace d T)))
    (hg : MemLp g 2 (volume.restrict (halfSpace d T)))
    (hl : Tendsto (fun m => eLpNorm (gm m - g) 2 (volume.restrict (halfSpace d T))) atTop (𝓝 0))
    {k : (Fin d → ℝ) → ℝ} (hk : Continuous k) (hks : HasCompactSupport k) :
    Tendsto (fun m => eLpNorm (xmol (gm m) k - xmol g k) 2 (volume.restrict (halfSpace d T)))
      atTop (𝓝 0) := by
  have hT := ENNReal.Tendsto.const_mul hl (Or.inr (lintegral_kernel_lt_top hk hks).ne)
  rw [mul_zero] at hT
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hT (fun _ => zero_le)
    fun m => ?_
  rw [← eLpNorm_congr_ae (xmol_sub_ae (hgm m) hg hk hks)]
  exact eLpNorm_xmol_le ((hgm m).aestronglyMeasurable.sub hg.aestronglyMeasurable) hk.measurable

/-- **Mollification in `x` of `u ∈ W^{1,2}_2` is in `W^{1,k+2}_2`** for every `k`, with
`D^β = xmol u (K β)`, `∂_t D^β = xmol u_t (K β)`. -/
theorem isW1k2pSobolev_xmol {u ut : ℝ × (Fin d → ℝ) → ℂ} {ux : Fin d → ℝ × (Fin d → ℝ) → ℂ}
    {uxx : Fin d → Fin d → ℝ × (Fin d → ℝ) → ℂ}
    (hu : IsW12pSobolev 2 (halfSpace d T) u ut ux uxx) {K : (Fin d → ℕ) → (Fin d → ℝ) → ℝ}
    (hK : IsKernelFamily K) (k : ℕ) :
    IsW1k2pSobolev 2 k (halfSpace d T) (fun β => xmol u (K β)) (fun β => xmol ut (K β)) := by
  obtain ⟨h1, h2, -, -, v, vt, vx, vxx, hv, hvL, hc, hct, -, -⟩ := hu
  exact ⟨fun β _ => memLp_xmol h1 (hK β).1 (hK β).2.1,
    fun β _ => memLp_xmol h2 (hK β).1 (hK β).2.1,
    fun n β => xmol (v n) (K β), fun n β => xmol (vt n) (K β),
    fun n => isC1k2BarWitness_xmol (hv n) hK k,
    fun n β _ => memLp_xmol (hvL n).1 (hK β).1 (hK β).2.1,
    fun n β _ => memLp_xmol (hvL n).2.1 (hK β).1 (hK β).2.1,
    fun β _ => tendsto_eLpNorm_xmol (fun n => (hvL n).1) h1 hc (hK β).1 (hK β).2.1,
    fun β _ => tendsto_eLpNorm_xmol (fun n => (hvL n).2.1) h2 hct (hK β).1 (hK β).2.1⟩

/-- Derivatives move from the kernel to `u ∈ W^{1,2}_2`: `xmol u (K (β + e_i)) = xmol u_{x^i} (K β)`
and `xmol u_{x^i} (K (β + e_j)) = xmol u_{x^i x^j} (K β)` a.e. -/
theorem IsW12pSobolev.xmol_kernel_deriv {u ut : ℝ × (Fin d → ℝ) → ℂ}
    {ux : Fin d → ℝ × (Fin d → ℝ) → ℂ} {uxx : Fin d → Fin d → ℝ × (Fin d → ℝ) → ℂ}
    (hu : IsW12pSobolev 2 (halfSpace d T) u ut ux uxx) {K : (Fin d → ℕ) → (Fin d → ℝ) → ℝ}
    (hK : IsKernelFamily K) (β : Fin d → ℕ) (i j : Fin d) :
    xmol u (K (β + Pi.single i 1)) =ᵐ[volume.restrict (halfSpace d T)] xmol (ux i) (K β) ∧
      xmol (ux i) (K (β + Pi.single j 1)) =ᵐ[volume.restrict (halfSpace d T)]
        xmol (uxx i j) (K β) := by
  obtain ⟨h1, -, h3, h4, v, vt, vx, vxx, hv, hvL, hc, -, hcx, hcxx⟩ := hu
  refine ⟨xmol_ae_eq_of_tendsto (fun n => (hvL n).1) (fun n => (hvL n).2.2.1 i) h1 (h3 i) hc
    (hcx i) (hK _).1 (hK _).2.1 (hK _).1 (hK _).2.1 fun n z hz => ?_,
    xmol_ae_eq_of_tendsto (fun n => (hvL n).2.2.1 i) (fun n => (hvL n).2.2.2 i j) (h3 i)
    (h4 i j) (hcx i) (hcxx i j) (hK _).1 (hK _).2.1 (hK _).1 (hK _).2.1 fun n z hz => ?_⟩
  · obtain ⟨-, hdx, -, ⟨⟨C, hC⟩, hvc, -⟩, -, hbx, -⟩ := hv n
    obtain ⟨⟨Cx, hCx⟩, hvxc, -⟩ := hbx i
    exact xmol_kernel_deriv_eq hvc hC hvxc hCx (hdx i) hK β hz
  · obtain ⟨-, -, hdxx, -, -, hbx, hbxx⟩ := hv n
    obtain ⟨⟨Cx, hCx⟩, hvxc, -⟩ := hbx i
    obtain ⟨⟨Cxx, hCxx⟩, hvxxc, -⟩ := hbxx i j
    exact xmol_kernel_deriv_eq hvxc hCx hvxxc hCxx (hdxx i j) hK β hz

/-- Derivatives move from the kernel to `f ∈ W^{0,k}_2`: `xmol f (K α) = xmol (D^α f) (K 0)`
a.e. for `|α| ≤ k`. -/
theorem _root_.ReactionDiffusionLib.Krylov.IsW0kpSobolev.xmol_kernel_deriv
    {k : ℕ} {F : (Fin d → ℕ) → ℝ × (Fin d → ℝ) → ℂ}
    (hF : IsW0kpSobolev 2 k (halfSpace d T) F) {K : (Fin d → ℕ) → (Fin d → ℝ) → ℝ}
    (hK : IsKernelFamily K) {α : Fin d → ℕ} (hα : ∑ i, α i ≤ k) :
    xmol (F 0) (K α) =ᵐ[volume.restrict (halfSpace d T)] xmol (F α) (K 0) := by
  obtain ⟨h1, w, hw, hwL, hc⟩ := hF
  refine xmol_ae_eq_of_tendsto (fun n => hwL n 0 (by simp)) (fun n => hwL n α hα) (h1 0 (by simp))
    (h1 α hα) (hc 0 (by simp)) (hc α hα) (hK _).1 (hK _).2.1 (hK _).1 (hK _).2.1
    fun n z hz => ?_
  -- the classical identity, by induction on `|α|`
  suffices H : ∀ m, ∀ α γ : Fin d → ℕ, ∑ i, α i = m → ∑ i, α i + ∑ i, γ i ≤ k →
      xmol (w n γ) (K α) z = xmol (w n (γ + α)) (K 0) z by
    simpa using H _ α 0 rfl (by simpa using hα)
  intro m
  induction m with
  | zero =>
    intro α γ hα0 _
    have : α = 0 := funext fun i => by
      have := (Finset.sum_eq_zero_iff.1 hα0) i (Finset.mem_univ i); simpa using this
    subst this
    simp
  | succ m ih =>
    intro α γ hαm hk
    obtain ⟨j, -, hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero (by omega : ∑ i, α i ≠ 0)
    set β : Fin d → ℕ := α - Pi.single j 1
    have hβ : β + Pi.single j 1 = α := funext fun i => by
      by_cases hi : i = j
      · subst hi; simp [β]; omega
      · simp [β, hi]
    have hβs : ∑ i, β i = m := by
      have := sum_add_single β j; rw [hβ] at this; omega
    obtain ⟨hd, hb⟩ := hw n
    obtain ⟨⟨C, hC⟩, hvc, -⟩ := hb γ (by omega)
    obtain ⟨⟨C', hC'⟩, hvc', -⟩ := hb (γ + Pi.single j 1) (by rw [sum_add_single]; omega)
    rw [← hβ, xmol_kernel_deriv_eq hvc hC hvc' hC' (fun z hz => hd γ j (by omega) z hz) hK β hz,
      ih β (γ + Pi.single j 1) hβs (by rw [sum_add_single]; omega)]
    congr 2
    rw [add_assoc, add_comm (Pi.single j 1) β]

/-! ### Limits -/

/-- A sequence with `‖G n − G m‖ ≤ b n + b m`, `b n → 0`, converges in `L_2`. -/
theorem exists_limit_of_bound {G : ℕ → ℝ × (Fin d → ℝ) → ℂ}
    (hG : ∀ n, MemLp (G n) 2 (volume.restrict (halfSpace d T))) {b : ℕ → ℝ≥0∞}
    (hb : Tendsto b atTop (𝓝 0))
    (h : ∀ n m, eLpNorm (G n - G m) 2 (volume.restrict (halfSpace d T)) ≤ b n + b m) :
    ∃ g, MemLp g 2 (volume.restrict (halfSpace d T)) ∧
      Tendsto (fun n => eLpNorm (G n - g) 2 (volume.restrict (halfSpace d T))) atTop (𝓝 0) := by
  set ν := volume.restrict (halfSpace d T)
  have : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
  set U : ℕ → Lp ℂ 2 ν := fun n => (hG n).toLp (G n)
  have hUG : ∀ n m, eLpNorm (⇑(U n) - ⇑(U m)) 2 ν = eLpNorm (G n - G m) 2 ν := fun n m =>
    eLpNorm_congr_ae ((hG n).coeFn_toLp.sub (hG m).coeFn_toLp)
  have hpair : Tendsto (fun p : ℕ × ℕ => eLpNorm (G p.1 - G p.2) 2 ν) atTop (𝓝 0) := by
    have hb2 : Tendsto (fun p : ℕ × ℕ => b p.1 + b p.2) atTop (𝓝 0) := by
      rw [← prod_atTop_atTop_eq]
      simpa using (hb.comp tendsto_fst).add (hb.comp tendsto_snd)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hb2 (fun _ => zero_le)
      fun p => h p.1 p.2
  have hcau : CauchySeq U := by
    rw [cauchySeq_iff_tendsto_dist_atTop_0]
    have := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hpair
    refine this.congr fun p => ?_
    simp only [Function.comp_apply, Lp.dist_def, hUG]
  obtain ⟨L, hL⟩ := cauchySeq_tendsto_of_complete hcau
  refine ⟨L, Lp.memLp L, ?_⟩
  have := (Lp.tendsto_Lp_iff_tendsto_eLpNorm' U L).1 hL
  refine this.congr fun n => eLpNorm_congr_ae ?_
  exact (hG n).coeFn_toLp.sub (EventuallyEq.refl _ _)

/-- Uniqueness of `L_2` limits. -/
theorem ae_eq_of_tendsto_eLpNorm {G : ℕ → ℝ × (Fin d → ℝ) → ℂ} {g g' : ℝ × (Fin d → ℝ) → ℂ}
    (hg : Tendsto (fun n => eLpNorm (G n - g) 2 (volume.restrict (halfSpace d T))) atTop (𝓝 0))
    (hg' : Tendsto (fun n => eLpNorm (G n - g') 2 (volume.restrict (halfSpace d T))) atTop
      (𝓝 0)) :
    g =ᵐ[volume.restrict (halfSpace d T)] g' := by
  set ν := volume.restrict (halfSpace d T)
  have hb : ∀ n, eLpNorm (g - g') 2 ν ≤ eLpNorm (G n - g) 2 ν + eLpNorm (G n - g') 2 ν := by
    intro n
    calc eLpNorm (g - g') 2 ν = eLpNorm (-(G n - g) + (G n - g')) 2 ν := by
          congr 1; abel
      _ ≤ eLpNorm (-(G n - g)) 2 ν + eLpNorm (G n - g') 2 ν := eLpNorm_add_le (by norm_num)
      _ = _ := by rw [eLpNorm_neg]
  have h0 : eLpNorm (g - g') 2 ν = 0 :=
    le_antisymm (ge_of_tendsto' (by simpa using hg.add hg') hb) zero_le
  rw [eLpNorm_eq_zero_iff two_ne_zero] at h0
  filter_upwards [h0] with z hz
  simpa [sub_eq_zero] using hz

end ReactionDiffusionLib.Krylov.HigherK

end
