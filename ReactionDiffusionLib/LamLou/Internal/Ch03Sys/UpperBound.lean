/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.LamLou.Internal.Ch03Sys.LowerBound
import ReactionDiffusionLib.LamLou.Internal.SmallDiffusion.Bump
import ReactionDiffusionLib.LamLou.Internal.SmallDiffusion.EigenBounds
import ReactionDiffusionLib.LamLou.Internal.StrongMax.SmoothW2p

/-!
# Upper bound in the small-diffusion limit for cooperative systems

Lam–Lou, Theorem 3.2.8 (pp. 66–67), upper bound `limsup_{d → 0} λ₁(d) ≤ −Λ₁(c(x₀))` for every
`x₀ ∈ Ω̄`. The book takes the Dirichlet principal eigenfunction `φ_R` of a ball `B_R(x₀) ⊆ Ω`
times the Perron vector of `(inf_{B_R} c_{kℓ})` (irreducible case). Here: a nonnegative
eigenvector `a` of `c(x₀)` for an eigenvalue `μ ≥ Λ₁(c(x₀))` (`exists_nonneg_eigvec_ge`; no
irreducibility), and the explicit `C²` bump `(r² − |x − y|²)³₊` of
`SmallDiffusion.neg_mul_bump_le_laplace` (`ΔW ≥ −((N + 4)²/r²) W`) on a ball `B̄_r(y) ⊆ Ω` near
`x₀`. Then `w = a W` is a subsolution for `λ = −μ + η` when `max_k d_k` is small (components
with `a_k = 0` vanish, and `∑_ℓ c'_{kℓ} a_ℓ ≥ (μ − η/2) a_k` near `x₀` for the others), and
`sys_weakPrincipal_le_of_subDatum` gives `λ₁(d, c') ≤ −Λ₁(c(x₀)) + η`, uniformly in the
cooperative couplings `c' ≥ c − τ`.

## Main statements

* `sys_upper_bound`
-/

public section

noncomputable section

namespace ReactionDiffusionLib.LamLou.Internal.Ch03Sys

open MeasureTheory Metric Set Filter Topology TauCeti.PDE ReactionDiffusionLib.GilbargTrudinger
open ReactionDiffusionLib.LamLou.Internal.Comparison
open ReactionDiffusionLib.LamLou.Internal.SmallDiffusion
open scoped ENNReal RealInnerProductSpace ContDiff NNReal

variable {N K : ℕ}

/-- **Upper bound behind Lam–Lou, Theorem 3.2.8**, at a point `x₀ ∈ Ω̄`, uniform in the
coupling `c' ≥ c − τ`. -/
theorem sys_upper_bound {Ω : Set (EuclideanSpace ℝ (Fin N))} (hK : 1 ≤ K)
    {p : Fin K → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    {p0 : Fin K → EuclideanSpace ℝ (Fin N) → ℝ}
    {C : EuclideanSpace ℝ (Fin N) → Matrix (Fin K) (Fin K) ℝ}
    (hset : ∀ k, IsObliqueEllipticSetting Ω (fun _ => 1) 0 (fun _ => 0) (p k) (p0 k))
    (hC : ContinuousOn C (closure Ω))
    (hp : ∀ k, ∃ L : ℝ≥0, LipschitzOnWith L (p k) (frontier Ω))
    (hp0 : ∀ k, ∃ L : ℝ≥0, LipschitzOnWith L (p0 k) (frontier Ω))
    (hcoop : ∀ k l, k ≠ l → ∀ x ∈ Ω, 0 ≤ C x k l) {x₀ : EuclideanSpace ℝ (Fin N)}
    (hx₀ : x₀ ∈ closure Ω) {Λ₀ : ℝ} (hΛ₀ : IsPFEigenvalue (C x₀) Λ₀) {η : ℝ} (hη : 0 < η) :
    ∃ τ > 0, ∃ d₀ > 0, ∀ C' : EuclideanSpace ℝ (Fin N) → Matrix (Fin K) (Fin K) ℝ,
      ContinuousOn C' (closure Ω) → (∀ k l, k ≠ l → ∀ x ∈ Ω, 0 ≤ C' x k l) →
      (∀ k l, ∀ x ∈ Ω, C x k l - τ ≤ C' x k l) → ∀ d : Fin K → ℝ, (∀ k, 0 < d k) →
      (∀ k, d k < d₀) → ∀ lam1 : ℝ,
      IsSysWeakPrincipal Ω (fun k _ => d k • (1 : Matrix (Fin N) (Fin N) ℝ)) 0 C' p p0 lam1 →
      lam1 ≤ -Λ₀ + η := by
  have hΩ := (hset ⟨0, hK⟩).1
  have hΩo := (isSmoothConnectedDomain_iff.mp hΩ).1.isOpen
  have hent : ∀ k l, ContinuousOn (fun x => C x k l) (closure Ω) := fun k l =>
    (continuous_apply l).comp_continuousOn ((continuous_apply k).comp_continuousOn hC)
  have hcoopc : ∀ k l, k ≠ l → 0 ≤ C x₀ k l := fun k l hkl =>
    nonneg_on_closure (hent k l) (hcoop k l hkl) x₀ hx₀
  obtain ⟨μ, hΛμ, av, hav, hav0, hCa⟩ := exists_nonneg_eigvec_ge hK hcoopc hΛ₀
  -- smallness of the coupling perturbation
  obtain ⟨ma, hma, hmale⟩ := exists_pos_le_of_pos (fun k => if 0 < av k then av k else 1)
    fun k => by split_ifs with h <;> [exact h; exact one_pos]
  have hmak : ∀ k, 0 < av k → ma ≤ av k := fun k hk => by
    have := hmale k; simp only [hk, ↓reduceIte] at this; exact this
  set A := ∑ l, av l with hA
  have hA0 : 0 ≤ A := Finset.sum_nonneg fun l _ => hav l
  set τ := η / 4 * ma / (A + 1) with hτdef
  have hτ : 0 < τ := by positivity
  have hτA : τ * A ≤ η / 4 * ma := by
    calc τ * A = η / 4 * ma * (A / (A + 1)) := by rw [hτdef]; ring
      _ ≤ η / 4 * ma * 1 := mul_le_mul_of_nonneg_left
          (div_le_one_of_le₀ (by linarith) (by positivity)) (by positivity)
      _ = η / 4 * ma := mul_one _
  -- continuity near `x₀`
  have hf0 : ∀ k, ∑ l, C x₀ k l * av l = μ * av k := fun k => by
    have := congrFun hCa k
    simpa [Matrix.mulVec, dotProduct] using this
  have hev : ∀ᶠ x in 𝓝[closure Ω] x₀, ∀ k, 0 < av k →
      (μ - η / 4) * av k < ∑ l, C x k l * av l := by
    refine eventually_all.2 fun k => ?_
    by_cases hk : 0 < av k
    · have hc : ContinuousOn (fun x => ∑ l, C x k l * av l) (closure Ω) :=
        continuousOn_finsetSum _ fun l _ => (hent k l).mul continuousOn_const
      exact ((hc x₀ hx₀).eventually (lt_mem_nhds (by beta_reduce; rw [hf0 k]; nlinarith))).mono
        fun x h _ => h
    · exact Eventually.of_forall fun x h => absurd h hk
  obtain ⟨ρ, hρ, hρsub⟩ := Metric.mem_nhdsWithin_iff.1 hev
  -- a ball `B̄_r(y) ⊆ Ω ∩ B_ρ(x₀)`
  obtain ⟨y, hyΩ, hy⟩ := Metric.mem_closure_iff.1 hx₀ (ρ / 2) (half_pos hρ)
  obtain ⟨r', hr', hr'Ω⟩ := Metric.isOpen_iff.1 hΩo y hyΩ
  set r := min (r' / 2) (ρ / 4) with hrdef
  have hr : 0 < r := lt_min (half_pos hr') (by positivity)
  have hballΩ : closedBall y r ⊆ Ω := fun x hx =>
    hr'Ω (lt_of_le_of_lt (mem_closedBall.1 hx) (lt_of_le_of_lt (min_le_left _ _)
      (half_lt_self hr')))
  have hballρ : ∀ x ∈ closedBall y r, dist x x₀ < ρ := fun x hx => by
    have h1 := mem_closedBall.1 hx
    have h2 : r ≤ ρ / 4 := min_le_right _ _
    have h3 := dist_triangle x y x₀
    rw [dist_comm y x₀] at h3
    linarith
  set Kr := ((N : ℝ) + 4) ^ 2 / r ^ 2 with hKr
  have hKr0 : 0 ≤ Kr := by positivity
  refine ⟨τ, hτ, η / (4 * (Kr + 1)), by positivity, ?_⟩
  intro C' hC' hcoop' hCC' d hd hdd lam1 hlam1
  have hsetd : ∀ k, IsObliqueEllipticSetting Ω ((fun k _ => d k • (1 : Matrix (Fin N) (Fin N) ℝ))
      k) ((0 : Fin K → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)) k) (fun _ => 0)
      (p k) (p0 k) := fun k => setting_smul_one (hset k) (hd k)
  have hdK : ∀ k, d k * Kr ≤ η / 4 := fun k => by
    have h1 : d k ≤ η / (4 * (Kr + 1)) := (hdd k).le
    rw [le_div_iff₀ (by positivity)] at h1
    have : d k * Kr ≤ d k * (Kr + 1) := mul_le_mul_of_nonneg_left (by linarith) (hd k).le
    linarith
  obtain ⟨k₁, hk₁⟩ : ∃ k, av k ≠ 0 := by
    by_contra h
    push Not at h
    exact hav0 (funext h)
  have hle : -μ + η ≤ -Λ₀ + η := by linarith
  refine le_trans ?_ hle
  refine sys_weakPrincipal_le_of_subDatum (w := fun k x => av k * bump r y x) hK hsetd hC' hp
    hp0 hcoop' hlam1 (fun k => (continuous_const.mul (continuous_bump r y)).continuousOn)
    (fun k x _ => mul_nonneg (hav k) (bump_nonneg r y x))
    ⟨k₁, y, subset_closure (hballΩ (mem_closedBall_self hr.le)), by
      simp only [bump_self]; exact mul_ne_zero hk₁ (by positivity)⟩ ?_
  intro k x₁ hx₁ hpos
  beta_reduce at hpos ⊢
  have hak : 0 < av k := by
    by_contra h
    push Not at h
    have : av k * bump r y x₁ ≤ 0 := mul_nonpos_of_nonpos_of_nonneg h (bump_nonneg r y x₁)
    linarith
  have hx₁r : ‖x₁ - y‖ < r := by
    by_contra h
    push Not at h
    have : av k * bump r y x₁ = 0 := by rw [bump_eq_zero_of_le hr.le h, mul_zero]
    linarith
  have hx₁b : x₁ ∈ closedBall y r := by rw [mem_closedBall, dist_eq_norm]; exact hx₁r.le
  have hx₁Ω : x₁ ∈ Ω := hballΩ hx₁b
  have hdka : 0 ≤ d k * Kr * av k := mul_nonneg (mul_nonneg (hd k).le hKr0) hak.le
  refine ⟨d k * Kr, ?_, ?_, ?_⟩
  · -- the coupling inequality at `x₁`
    have hsum : (μ - η / 2) * av k ≤ ∑ l, C' x₁ k l * av l := by
      have h1 := hρsub ⟨mem_ball.2 (hballρ x₁ hx₁b), subset_closure hx₁Ω⟩ k hak
      have h2 : ∑ l, (C x₁ k l - τ) * av l ≤ ∑ l, C' x₁ k l * av l :=
        Finset.sum_le_sum fun l _ => mul_le_mul_of_nonneg_right (hCC' k l x₁ hx₁Ω) (hav l)
      have h3 : ∑ l, (C x₁ k l - τ) * av l = ∑ l, C x₁ k l * av l - τ * A := by
        simp only [sub_mul, Finset.sum_sub_distrib, hA, Finset.mul_sum]
      have h4 := hmak k hak
      nlinarith
    have e : ∑ l, C' x₁ k l * (av l * bump r y x₁) =
        bump r y x₁ * ∑ l, C' x₁ k l * av l := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun l _ => by ring
    rw [e]
    have hb := bump_nonneg r y x₁
    have h5 := mul_le_mul_of_nonneg_left hsum hb
    have h6 := mul_le_mul_of_nonneg_right (hdK k) (mul_nonneg hak.le hb)
    nlinarith
  · -- interior data: the bump itself
    intro _ η' hη'
    have hca : ContinuousAt (bump r y) x₁ := (continuous_bump r y).continuousAt
    obtain ⟨r2, hr2, hr2'⟩ := Metric.continuousAt_iff.1 hca (η' / (d k * Kr * av k + 1))
      (by positivity)
    obtain ⟨r3, hr3, hr3Ω⟩ := Metric.isOpen_iff.1 hΩo x₁ hx₁Ω
    have hρΩ : ball x₁ (min r2 r3) ⊆ Ω := (ball_subset_ball (min_le_right _ _)).trans hr3Ω
    have hq1 : (1 : ℝ≥0∞) ≤ ((N + 2 : ℕ) : ℝ≥0∞) := by exact_mod_cast (by omega : 1 ≤ N + 2)
    refine ⟨min r2 r3, lt_min hr2 hr3, hρΩ, fun x => av k * bump r y x,
      fun i x => av k * bumpD r y i x, fun i j x => av k * bumpD2 r y i j x,
      StrongMax.HasW2pWeakDerivs.const_mul (hasW2pWeakDerivs_bump isBounded_ball hq1 r y) _,
      (continuous_const.mul (continuous_bump r y)).continuousOn, fun _ _ => le_rfl, rfl,
      ae_restrict_of_forall_mem measurableSet_ball fun x hxb => ?_⟩
    have hx : dist x x₁ < r2 := lt_of_lt_of_le (mem_ball.1 hxb) (min_le_left _ _)
    change -strongOp (fun _ => d k • (1 : Matrix (Fin N) (Fin N) ℝ)) 0 (fun _ => 0)
      (fun x => av k * bump r y x) (fun i x => av k * bumpD r y i x)
      (fun i j x => av k * bumpD2 r y i j x) x ≤ _
    rw [strongOp_smul_one]
    have h1 := neg_mul_bump_le_laplace (n := N) hr y x
    have e : ∑ i, av k * bumpD2 r y i i x = av k * ∑ i, bumpD2 r y i i x := by
      rw [Finset.mul_sum]
    rw [e, zero_mul, add_zero]
    have h2 := hr2' hx
    rw [Real.dist_eq] at h2
    have h3 : d k * Kr * av k * (bump r y x - bump r y x₁) ≤ η' := by
      calc d k * Kr * av k * (bump r y x - bump r y x₁)
          ≤ d k * Kr * av k * |bump r y x - bump r y x₁| :=
            mul_le_mul_of_nonneg_left (le_abs_self _) hdka
        _ ≤ (d k * Kr * av k + 1) * (η' / (d k * Kr * av k + 1)) :=
            mul_le_mul (by linarith) h2.le (abs_nonneg _) (by positivity)
        _ = η' := mul_div_cancel₀ _ (by positivity)
    have h5 := mul_le_mul_of_nonneg_left h1 (mul_nonneg (hd k).le hak.le)
    have e2 : d k * Kr * (av k * bump r y x₁) = d k * Kr * av k * bump r y x₁ := by ring
    rw [e2]
    nlinarith
  · intro hfr
    exact absurd (hΩo.interior_eq ▸ hfr.2) (fun h => h hx₁Ω)

end ReactionDiffusionLib.LamLou.Internal.Ch03Sys

end
