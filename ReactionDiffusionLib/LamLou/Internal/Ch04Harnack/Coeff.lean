/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.LamLou.Internal.Ch04Harnack.ModAlg
public import ReactionDiffusionLib.LamLou.Internal.Ch04Harnack.Slice
public import ReactionDiffusionLib.LamLou.Ch04.IsCoeffX
public import PaperLib.Analysis.NonlinearParabolicRegularity.SmoothDomain
import ReactionDiffusionLib.LamLou.Internal.Ch04Harnack.Moduli
import ReactionDiffusionLib.LamLou.Internal.Comparison.Weight
import ReactionDiffusionLib.ObliqueProblem.Internal.MaximumPrinciple.ObliqueWeight
import ReactionDiffusionLib.LamLou.Internal.Ch02Evol.GradRep
import PaperLib.Analysis.EllipticPDE.C11BoundaryGeometry
import ReactionDiffusionLib.ObliqueProblem.Internal.DomainBridge.Normal

/-!
# Coefficients and the conormal for the Harnack argument (Lam–Lou, Theorem 4.2.2(1))

* `norm_inwardUnitNormal_eq_one`, `exists_rho` (a `C²` function `ρ` with
  `D ρ(z) = s(z) ⟪·, n(z)⟫`, `s ≥ s₀ > 0` on `∂Ω`, any dimension);
* bounds and moduli of the coefficients of `X_coeff` (`IsParabolicHolderOnePlus.isBddOn`,
  `IsParabolicHolderOnePlus.hasModOn`, `continuousOn_of_holderNorm`, `isBddOn_of_holderNorm`);
* the rescaled conormal `q = Σ_j (Σ_i ∂_i ρ a^{ij}) e_j = s · (Σ_j (Σ_i n_i a^{ij}) e_j)` on `∂Ω`
  (`conormal`, `conormal_eq_smul`, `le_inner_conormal`);
* `slice_harnack'`: `slice_harnack` with the constants `κ`, `Λ`, `K` computed from bounds.
-/

public section

namespace ReactionDiffusionLib.LamLou.Internal.Ch04Harnack

open Set Filter Topology Metric TauCeti.PDE ReactionDiffusionLib.ParabolicEmbedding
open scoped RealInnerProductSpace

variable {N : ℕ}

set_option hygiene false in
local notation "E" => EuclideanSpace ℝ (Fin N)

/-- `e_i`, the `i`-th standard basis vector. -/
local notation "𝐞" i => EuclideanSpace.single i (1 : ℝ)

/-- In dimension `0` a smooth bounded connected domain has empty boundary. -/
theorem frontier_eq_empty_of_dim_zero {Ω : Set (EuclideanSpace ℝ (Fin 0))}
    (hΩ : IsSmoothConnectedDomain Ω) : frontier Ω = ∅ := by
  have hsing : ∀ x z : EuclideanSpace ℝ (Fin 0), x = z := fun x z ↦
    PiLp.ext fun i ↦ i.elim0
  obtain ⟨x₁, hx₁⟩ := (isSmoothConnectedDomain_iff.mp hΩ).2.nonempty
  have hU : Ω = univ := eq_univ_of_forall fun x => hsing x₁ x ▸ hx₁
  rw [hU, frontier_univ]

/-- The inward unit normal has norm `1` on the boundary. -/
theorem norm_inwardUnitNormal_eq_one {Ω : Set E} (hΩ : IsSmoothConnectedDomain Ω) {x : E}
    (hx : x ∈ frontier Ω) : ‖inwardUnitNormal Ω x‖ = 1 := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · rw [frontier_eq_empty_of_dim_zero hΩ] at hx
    exact hx.elim
  · have h1 := Comparison.isC2AlphaDomain_of_smooth hΩ hN
    have hn := norm_c1OutwardNormal h1.isC11Domain.isC1Domain hx
    rwa [ObliqueProblem.c1OutwardNormal_eq_neg_inwardUnitNormal h1, norm_neg] at hn

/-- `|v_i| ≤ ‖v‖`. -/
theorem abs_apply_le_norm (v : E) (i : Fin N) : |v i| ≤ ‖v‖ := by
  have := abs_real_inner_le_norm (𝐞 i) v
  simpa [EuclideanSpace.inner_single_left] using this

/-- The real inner product on `ℝ^N` in coordinates. -/
theorem inner_eq_sum (x y : E) : ⟪x, y⟫ = ∑ i, x i * y i := by
  simp [PiLp.inner_apply, mul_comm]

/-- **The boundary function `ρ`** with `D ρ(z) v = s(z) ⟪v, n(z)⟫` on `∂Ω`, `s ≥ s₀ > 0`. -/
theorem exists_rho {Ω : Set E} (hΩ : IsSmoothConnectedDomain Ω) :
    ∃ ρ : E → ℝ, ContDiff ℝ 2 ρ ∧ ∃ s₀ > (0 : ℝ), ∀ z ∈ frontier Ω, ∃ s, s₀ ≤ s ∧
      ∀ v, fderiv ℝ ρ z v = s * ⟪v, -inwardUnitNormal Ω z⟫ := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · refine ⟨fun _ => 0, contDiff_const, 1, one_pos, fun z hz => ?_⟩
    rw [frontier_eq_empty_of_dim_zero hΩ] at hz
    exact hz.elim
  · exact ObliqueProblem.exists_contDiff_fderiv_eq_mul_inner
      (Comparison.isC2AlphaDomain_of_smooth hΩ hN)

/-- On `∂Ω`, `‖D ρ(z)‖ = s` and `∂_i ρ(z) = s n_i(z)`. -/
theorem norm_fderiv_eq {Ω : Set E} (hΩ : IsSmoothConnectedDomain Ω) {ρ : E → ℝ} {z : E}
    (hz : z ∈ frontier Ω) {s : ℝ} (hs : 0 ≤ s)
    (hv : ∀ v, fderiv ℝ ρ z v = s * ⟪v, -inwardUnitNormal Ω z⟫) :
    ‖fderiv ℝ ρ z‖ = s := by
  have hn := norm_inwardUnitNormal_eq_one hΩ hz
  have hn' : ‖-inwardUnitNormal Ω z‖ = 1 := by rw [norm_neg, hn]
  refine le_antisymm (ContinuousLinearMap.opNorm_le_bound _ hs fun v => ?_) ?_
  · rw [hv, norm_mul, Real.norm_eq_abs, abs_of_nonneg hs, mul_comm s, mul_comm s]
    refine mul_le_mul_of_nonneg_right ?_ hs
    simpa [hn'] using abs_real_inner_le_norm v (-inwardUnitNormal Ω z)
  · have h1 := (fderiv ℝ ρ z).le_opNorm (-inwardUnitNormal Ω z)
    rw [hv, real_inner_self_eq_norm_sq, hn', Real.norm_eq_abs] at h1
    simpa [abs_of_nonneg hs] using h1

/-- Ellipticity extends to `Ω̄ × ℝ` by continuity. -/
theorem ellip_closure {Ω : Set E} {A : E × ℝ → Matrix (Fin N) (Fin N) ℝ} {lam : ℝ}
    (hA : ∀ i j, ContinuousOn (fun X => A X i j) (closure Ω ×ˢ univ))
    (hell : ∀ X ∈ Ω ×ˢ (univ : Set ℝ), ∀ ξ : E, lam * ‖ξ‖ ^ 2 ≤ ∑ i, ∑ j, A X i j * ξ i * ξ j)
    {X : E × ℝ} (hX : X ∈ closure Ω ×ˢ (univ : Set ℝ)) (ξ : E) :
    lam * ‖ξ‖ ^ 2 ≤ ∑ i, ∑ j, A X i j * ξ i * ξ j := by
  have hcl : closure (Ω ×ˢ (univ : Set ℝ)) = closure Ω ×ˢ univ := by
    rw [closure_prod_eq, closure_univ]
  refine le_on_closure (f := fun _ => lam * ‖ξ‖ ^ 2)
    (g := fun X => ∑ i, ∑ j, A X i j * ξ i * ξ j) (fun X hX => hell X hX ξ)
    continuousOn_const ?_ (hcl ▸ hX)
  rw [hcl]
  exact continuousOn_finsetSum _ fun i _ => continuousOn_finsetSum _ fun j _ =>
    ((hA i j).mul continuousOn_const).mul continuousOn_const

/-- A function of `x` continuous on `Ω̄` is bounded on `Ω̄ × ℝ`. -/
theorem isBddOn_of_continuousOn {F : Type*} [NormedAddCommGroup F] {Ω : Set E}
    (hΩ : Bornology.IsBounded Ω) {g : E → F} (hg : ContinuousOn g (closure Ω)) :
    IsBddOn (closure Ω ×ˢ univ) (fun X => g X.1) := by
  obtain ⟨M, hM⟩ := hΩ.isCompact_closure.exists_bound_of_continuousOn hg
  exact ⟨M, fun X hX => hM X.1 hX.1⟩

/-- The derivative of a `C²` function is Lipschitz on `Ω̄` (`Ω` bounded). -/
theorem exists_lipschitz_fderiv {Ω : Set E} (hΩ : Bornology.IsBounded Ω) {ρ : E → ℝ}
    (hρ : ContDiff ℝ 2 ρ) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ x ∈ closure Ω, ∀ y ∈ closure Ω,
      ‖fderiv ℝ ρ x - fderiv ℝ ρ y‖ ≤ L * dist x y := by
  obtain ⟨R, hR⟩ := hΩ.closure.subset_closedBall (0 : E)
  have h1 : ContDiff ℝ 1 (fderiv ℝ ρ) := hρ.fderiv_right (by norm_num)
  have hd : Differentiable ℝ (fderiv ℝ ρ) := h1.differentiable (by norm_num)
  have hc : Continuous (fderiv ℝ (fderiv ℝ ρ)) := h1.continuous_fderiv (by norm_num)
  obtain ⟨C, hC⟩ := IsCompact.exists_bound_of_continuousOn (f := fderiv ℝ (fderiv ℝ ρ))
    (isCompact_closedBall (0 : E) R) hc.continuousOn
  refine ⟨max C 0, le_max_right _ _, fun x hx y hy => ?_⟩
  have := (convex_closedBall (0 : E) R).norm_image_sub_le_of_norm_fderiv_le
    (fun z _ => hd z) (fun z hz => (hC z hz).trans (le_max_left C 0)) (hR hy) (hR hx)
  rwa [dist_eq_norm]

/-- Moduli and bounds of `x ↦ D ρ(x) v` and `x ↦ ‖D ρ(x)‖` on `Ω̄ × ℝ`. -/
theorem hasModOn_fderiv_apply {Ω : Set E} (hΩ : Bornology.IsBounded Ω) {ρ : E → ℝ}
    (hρ : ContDiff ℝ 2 ρ) (γ : ℝ) (v : E) :
    HasModOn γ (closure Ω ×ˢ univ) (fun X => fderiv ℝ ρ X.1 v) ∧
      IsBddOn (closure Ω ×ˢ univ) (fun X => fderiv ℝ ρ X.1 v) ∧
      HasModOn γ (closure Ω ×ˢ univ) (fun X => ‖fderiv ℝ ρ X.1‖) ∧
      IsBddOn (closure Ω ×ˢ univ) (fun X => ‖fderiv ℝ ρ X.1‖) := by
  obtain ⟨L, hL, hlip⟩ := exists_lipschitz_fderiv hΩ hρ
  have hc : Continuous (fderiv ℝ ρ) := hρ.continuous_fderiv (by norm_num)
  refine ⟨HasModOn.of_lipschitz (g := fun x => fderiv ℝ ρ x v) (mul_nonneg hL (norm_nonneg v))
      (U := closure Ω)
      (fun x hx y hy => ?_) fun X (hX : X ∈ closure Ω ×ˢ univ) => hX.1,
    isBddOn_of_continuousOn hΩ (hc.clm_apply continuous_const).continuousOn,
    HasModOn.of_lipschitz (g := fun x => ‖fderiv ℝ ρ x‖) hL (U := closure Ω)
      (fun x hx y hy => ?_)
      fun X (hX : X ∈ closure Ω ×ˢ univ) => hX.1,
    isBddOn_of_continuousOn hΩ hc.norm.continuousOn⟩
  · rw [← sub_apply, mul_right_comm]
    exact ((fderiv ℝ ρ x - fderiv ℝ ρ y).le_opNorm v).trans
      (mul_le_mul_of_nonneg_right (hlip x hx y hy) (norm_nonneg v))
  · exact (abs_norm_sub_norm_le _ _).trans (hlip x hx y hy)

/-- Bound of a `C^{1+β,(1+β)/2}` function on `Ω̄ × ℝ`. -/
theorem IsParabolicHolderOnePlus.isBddOn {β : ℝ} {Ω : Set E} {f : E × ℝ → ℝ}
    (h : IsParabolicHolderOnePlus β Ω univ f) : IsBddOn (closure Ω ×ˢ univ) f := by
  obtain ⟨B, -, -, -, -, -, hB, -, -⟩ := IsParabolicHolderOnePlus.exists_bounds h
  exact ⟨B, fun X hX => by rw [Real.norm_eq_abs]; exact hB X hX⟩

/-- Modulus of a `C^{1+β,(1+β)/2}` function on `Ω̄ × ℝ`. -/
theorem IsParabolicHolderOnePlus.hasModOn {β : ℝ} {Ω : Set E}
    (hΩ : IsSmoothConnectedDomain Ω) {f : E × ℝ → ℝ} (h : IsParabolicHolderOnePlus β Ω univ f) :
    HasModOn ((1 + β) / 2) (closure Ω ×ˢ univ) f := by
  obtain ⟨K, hK, hmod⟩ := IsParabolicHolderOnePlus.exists_modulus hΩ h
  exact ⟨K, hK, fun X hX Y hY => by rw [Real.norm_eq_abs]; exact hmod X hX Y hY⟩

/-- A function with finite `|·|_β` (`β > 0`) is continuous. -/
theorem continuousOn_of_holderNorm {β : ℝ} (hβ : 0 < β) {Q : Set (E × ℝ)} {c : E × ℝ → ℝ}
    (hc : holderNorm β Q c < ⊤) : ContinuousOn c Q := by
  have h2 : holderSeminormOn β Q c < ⊤ :=
    lt_of_le_of_lt (le_add_self) (by rw [holderNorm] at hc; exact hc)
  have heq : holderSeminormOn β Q (fun X => ((c X : ℝ) : ℂ)) = holderSeminormOn β Q c := by
    simp only [holderSeminormOn, ← Complex.ofReal_sub, Complex.norm_real]
  have hu := Ch02Evol.uniformContinuousOn_of_holderSeminormOn hβ h2.ne
    (heq.le : holderSeminormOn β Q (fun X => ((c X : ℝ) : ℂ)) ≤ holderSeminormOn β Q c)
  have := Complex.continuous_re.comp_continuousOn hu.continuousOn
  simpa [Function.comp_def] using this

/-- A function with finite `|·|_β` is bounded. -/
theorem isBddOn_of_holderNorm {β : ℝ} {Q : Set (E × ℝ)} {c : E × ℝ → ℝ}
    (hc : holderNorm β Q c < ⊤) : IsBddOn Q c := by
  have h1 : supNormOn Q c < ⊤ :=
    lt_of_le_of_lt (le_self_add) (by rw [holderNorm] at hc; exact hc)
  exact ⟨_, fun X hX => norm_le_toReal_of_supNormOn h1 hX⟩

/-- A finite family of bounded functions has a common bound. -/
theorem exists_bound_fintype {ι F : Type*} [Finite ι] [NormedAddCommGroup F]
    {S : Set (E × ℝ)} {f : ι → E × ℝ → F} (hf : ∀ i, IsBddOn S (f i)) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ i, ∀ X ∈ S, ‖f i X‖ ≤ M := by
  have := Fintype.ofFinite ι
  choose M hM using hf
  refine ⟨∑ i, |M i|, Finset.sum_nonneg fun i _ => abs_nonneg _, fun i X hX =>
    (hM i X hX).trans ((le_abs_self _).trans ?_)⟩
  exact Finset.single_le_sum (f := fun i => |M i|) (fun i _ => abs_nonneg _)
    (Finset.mem_univ i)

/-! ### The rescaled conormal -/

/-- `q = Σ_j (Σ_i ∂_i ρ a^{ij}) e_j`. -/
@[expose] noncomputable def conormal (ρ : E → ℝ) (a : E × ℝ → Matrix (Fin N) (Fin N) ℝ)
    (X : E × ℝ) : E :=
  ∑ j, (∑ i, fderiv ℝ ρ X.1 (𝐞 i) * a X i j) • (𝐞 j)

theorem conormal_apply (ρ : E → ℝ) (a : E × ℝ → Matrix (Fin N) (Fin N) ℝ) (X : E × ℝ)
    (j : Fin N) : conormal ρ a X j = ∑ i, fderiv ℝ ρ X.1 (𝐞 i) * a X i j := by
  simp [conormal, Pi.single_apply]

/-- On `∂Ω`, `q = s · Σ_j (Σ_i n_i a^{ij}) e_j`. -/
theorem conormal_eq_smul {Ω : Set E} {ρ : E → ℝ} {a : E × ℝ → Matrix (Fin N) (Fin N) ℝ}
    {X : E × ℝ} {s : ℝ} (hv : ∀ v, fderiv ℝ ρ X.1 v = s * ⟪v, -inwardUnitNormal Ω X.1⟫) :
    conormal ρ a X =
      s • ∑ j, (∑ i, (-inwardUnitNormal Ω X.1) i * a X i j) • (𝐞 j) := by
  rw [conormal, Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [smul_smul, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hv, EuclideanSpace.inner_single_left]
  simp only [map_one, one_mul]
  ring

/-- `D ρ(x)(q)` in coordinates. -/
theorem fderiv_conormal (ρ : E → ℝ) (a : E × ℝ → Matrix (Fin N) (Fin N) ℝ) (X : E × ℝ)
    (L : E →L[ℝ] ℝ) :
    L (conormal ρ a X) = ∑ j, (∑ i, fderiv ℝ ρ X.1 (𝐞 i) * a X i j) * L (𝐞 j) := by
  simp [conormal, map_sum, map_smul]

/-- `∂_i ρ(z) = s n_i(z)` on `∂Ω`. -/
theorem fderiv_single_eq {Ω : Set E} {ρ : E → ℝ} {z : E} {s : ℝ}
    (hv : ∀ v, fderiv ℝ ρ z v = s * ⟪v, -inwardUnitNormal Ω z⟫) (i : Fin N) :
    fderiv ℝ ρ z (𝐞 i) = s * (-inwardUnitNormal Ω z) i := by
  rw [hv, EuclideanSpace.inner_single_left]
  simp

/-- **Obliqueness of `q`**: `⟪q, n⟫ ≥ s₀ λ` on `∂Ω` under `a ξ·ξ ≥ λ|ξ|²`. -/
theorem le_inner_conormal {Ω : Set E} (hΩ : IsSmoothConnectedDomain Ω) {ρ : E → ℝ}
    {a : E × ℝ → Matrix (Fin N) (Fin N) ℝ} {X : E × ℝ} (hX : X.1 ∈ frontier Ω)
    {s s₀ lam : ℝ} (hs : s₀ ≤ s) (hs₀ : 0 ≤ s₀) (hlam : 0 ≤ lam)
    (hv : ∀ v, fderiv ℝ ρ X.1 v = s * ⟪v, -inwardUnitNormal Ω X.1⟫)
    (hell : ∀ ξ : E, lam * ‖ξ‖ ^ 2 ≤ ∑ i, ∑ j, a X i j * ξ i * ξ j) :
    s₀ * lam ≤ ⟪conormal ρ a X, -inwardUnitNormal Ω X.1⟫ := by
  set n := -inwardUnitNormal Ω X.1 with hn
  have hn1 : ‖n‖ = 1 := by rw [hn, norm_neg, norm_inwardUnitNormal_eq_one hΩ hX]
  have h1 : ⟪conormal ρ a X, n⟫ = s * ∑ i, ∑ j, a X i j * n i * n j := by
    rw [inner_eq_sum]
    simp only [conormal_apply, fderiv_single_eq hv, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have h2 := hell n
  rw [hn1, one_pow, mul_one] at h2
  rw [h1]
  exact mul_le_mul hs h2 hlam (hs₀.trans hs)

/-! ### `slice_harnack` with computed constants -/

/-- **Slice Harnack inequality from bounds**: `slice_harnack` with `κ`, `Λ`, `K` computed from
bounds of the coefficients, a lower bound `m` of `⟪p, n⟫`, bounds of `p`, `p⁰`, and moduli. -/
theorem slice_harnack' {Ω : Set E} (hΩ : IsSmoothConnectedDomain Ω)
    {A : E × ℝ → Matrix (Fin N) (Fin N) ℝ} {B p : E × ℝ → E} {C p0 : E × ℝ → ℝ}
    {lam0 m γ : ℝ} (hlam0 : 0 < lam0) (hm : 0 < m) (hγ : 0 < γ)
    (hAc : ContinuousOn A (closure Ω ×ˢ univ)) (hBc : ContinuousOn B (closure Ω ×ˢ univ))
    (hCc : ContinuousOn C (closure Ω ×ˢ univ))
    (hell : ∀ X ∈ Ω ×ˢ (univ : Set ℝ), ∀ ξ : E,
      lam0 * ‖ξ‖ ^ 2 ≤ ∑ i, ∑ j, A X i j * ξ i * ξ j)
    (hsymm : ∀ X ∈ Ω ×ˢ (univ : Set ℝ), ∀ i j, A X i j = A X j i)
    (hAb : ∀ i j, IsBddOn (Ω ×ˢ univ) (fun X => A X i j)) (hBb : IsBddOn (Ω ×ˢ univ) B)
    (hCb : IsBddOn (Ω ×ˢ univ) C)
    (hpn : ∀ X ∈ frontier Ω ×ˢ (univ : Set ℝ), m ≤ ⟪p X, -inwardUnitNormal Ω X.1⟫)
    (hp0 : ∀ X ∈ frontier Ω ×ˢ (univ : Set ℝ), 0 ≤ p0 X)
    (hpb : IsBddOn (frontier Ω ×ˢ univ) p) (hp0b : IsBddOn (frontier Ω ×ˢ univ) p0)
    (hpm : HasModOn γ (frontier Ω ×ˢ univ) p) (hp0m : HasModOn γ (frontier Ω ×ˢ univ) p0)
    {u : E × ℝ → ℝ} (hu : IsC21On (Ω ×ˢ univ) u) (huc : ContinuousOn u (closure Ω ×ˢ univ))
    {Du : E × ℝ → E →L[ℝ] ℝ} (hDuc : ContinuousOn Du (closure Ω ×ˢ univ))
    (hDu : ∀ X ∈ Ω ×ˢ (univ : Set ℝ), HasFDerivAt (fun y => u (y, X.2)) (Du X) X.1)
    (heq : ∀ X ∈ Ω ×ˢ (univ : Set ℝ), parabolicOp A B C u X = 0)
    (hbc : ∀ X ∈ frontier Ω ×ˢ (univ : Set ℝ), Du X (p X) + p0 X * u X = 0)
    (hpos : ∀ X ∈ Ω ×ˢ (univ : Set ℝ), 0 ≤ u X) :
    ∃ C0 : ℝ, 0 < C0 ∧ ∀ t : ℝ, ∀ x ∈ Ω, ∀ y ∈ Ω, u (x, t) ≤ C0 * u (y, t) := by
  obtain ⟨Ma, hMa0, hMa⟩ := exists_bound_fintype (ι := Fin N × Fin N)
    (f := fun ij X => A X ij.1 ij.2) fun ij => hAb ij.1 ij.2
  obtain ⟨MB, hMB⟩ := hBb
  obtain ⟨MC, hMC⟩ := hCb
  obtain ⟨Mp, hMp⟩ := hpb
  obtain ⟨Mp0, hMp0⟩ := hp0b
  obtain ⟨K1, hK1, hK1'⟩ := hpm
  obtain ⟨K2, hK2, hK2'⟩ := hp0m
  set Mp' : ℝ := max Mp m with hMp'
  have hMp'pos : 0 < Mp' := hm.trans_le (le_max_right _ _)
  set κ : ℝ := min (m / Mp') m with hκ
  have hκpos : 0 < κ := lt_min (div_pos hm hMp'pos) hm
  set Λ : ℝ := Ma + |MB| + |MC| + |Mp0| / m with hΛ
  have hpnorm : ∀ X ∈ frontier Ω ×ˢ (univ : Set ℝ), m ≤ ‖p X‖ := fun X hX => by
    refine (hpn X hX).trans ((real_inner_le_norm _ _).trans ?_)
    rw [norm_neg, norm_inwardUnitNormal_eq_one hΩ hX.1, mul_one]
  refine slice_harnack hΩ (Λ := Λ) (κ := κ) (K := K1 + K2) (γ := γ) hlam0 hκpos
    (add_nonneg hK1 hK2) hγ hAc hBc hCc hell hsymm (fun X hX => ⟨fun i j => ?_, ?_, ?_⟩)
    (fun X hX => ⟨?_, ?_, hp0 X hX, ?_⟩) (fun X hX Y hY => ⟨?_, ?_⟩) hu huc hDuc hDu heq hbc
    hpos
  · have := hMa (i, j) X hX
    rw [Real.norm_eq_abs] at this
    have : 0 ≤ |MB| + |MC| + |Mp0| / m := by positivity
    linarith
  · have := hMB X hX
    have : 0 ≤ |MC| + |Mp0| / m := by positivity
    linarith [le_abs_self MB]
  · have := hMC X hX
    rw [Real.norm_eq_abs] at this
    have : 0 ≤ |MB| + |Mp0| / m := by positivity
    linarith [le_abs_self MC]
  · have h1 : ‖p X‖ ≤ Mp' := (hMp X hX).trans (le_max_left _ _)
    calc κ * ‖p X‖ ≤ m / Mp' * Mp' :=
          mul_le_mul (min_le_left _ _) h1 (norm_nonneg _) (div_pos hm hMp'pos).le
      _ = m := div_mul_cancel₀ m hMp'pos.ne'
      _ ≤ _ := hpn X hX
  · exact (min_le_right _ _).trans (hpnorm X hX)
  · have h1 : p0 X ≤ |Mp0| := (le_abs_self _).trans ((Real.norm_eq_abs _ ▸ hMp0 X hX).trans
      (le_abs_self _))
    have h2 : |Mp0| = |Mp0| / m * m := (div_mul_cancel₀ _ hm.ne').symm
    have h3 : |Mp0| / m ≤ Λ := by
      have : 0 ≤ Ma + |MB| + |MC| := by positivity
      linarith
    have h4 := hpn X hX
    have h5 : 0 ≤ |Mp0| / m := by positivity
    calc p0 X ≤ |Mp0| / m * m := h2 ▸ h1
      _ ≤ |Mp0| / m * ⟪p X, -inwardUnitNormal Ω X.1⟫ := mul_le_mul_of_nonneg_left h4 h5
      _ ≤ Λ * ⟪p X, -inwardUnitNormal Ω X.1⟫ :=
          mul_le_mul_of_nonneg_right h3 (hm.le.trans h4)
  · have hd : 0 ≤ dist X.1 Y.1 + |X.2 - Y.2| ^ γ :=
      add_nonneg dist_nonneg (Real.rpow_nonneg (abs_nonneg _) _)
    refine (hK1' X hX Y hY).trans ?_
    rw [add_mul]
    exact le_add_of_nonneg_right (mul_nonneg hK2 hd)
  · have hd : 0 ≤ dist X.1 Y.1 + |X.2 - Y.2| ^ γ :=
      add_nonneg dist_nonneg (Real.rpow_nonneg (abs_nonneg _) _)
    have := hK2' X hX Y hY
    rw [Real.norm_eq_abs] at this
    refine this.trans ?_
    rw [add_mul]
    exact le_add_of_nonneg_left (mul_nonneg hK1 hd)

end ReactionDiffusionLib.LamLou.Internal.Ch04Harnack

end
