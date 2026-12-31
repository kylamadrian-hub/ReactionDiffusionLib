/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.LamLou.Internal.InteriorRegularity.Holder
public import ReactionDiffusionLib.LamLou.Internal.InteriorRegularity.Uniqueness
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import PaperLib.Analysis.EllipticPDE.RegularDomains
import PaperLib.Analysis.EllipticPDE.SchauderDirichletExistence
import ReactionDiffusionLib.LamLou.Internal.PrincipalEigen.WeakCalculus
import ReactionDiffusionLib.LamLou.Internal.StrongMax.InteriorPositivity

/-!
# Interior `C²` regularity of strong solutions on a ball

Let `ψ ∈ W^{2,n}(B)`, `B = B_R(x₀)`, be continuous with continuous gradient on `B̄`, and solve
`aⁱʲDᵢⱼψ + bⁱDᵢψ + cψ = −μψ` almost everywhere in `B`, where `a` is uniformly elliptic and
`a, b, c, ψ, Dψ` are bounded and `α`-Hölder in `B` (`0 < α < 1`). Then `ψ` is `C²` near `x₀`.

Proof (a localization of Gilbarg–Trudinger, Theorem 9.19). Let `ζ ∈ C_c^∞(B_{R/2}(x₀))` with
`ζ = 1` on `B_{R/4}(x₀)`. By the product rule `w = ζψ ∈ W^{2,n}(B)` and
`L₀ w = aⁱʲDᵢⱼw + bⁱDᵢw = F` almost everywhere in `B`, with
`F = −ζ(μ + c)ψ + aⁱʲ(Dᵢζ Dⱼψ + Dⱼζ Dᵢψ) + ψ(aⁱʲDᵢⱼζ + bⁱDᵢζ)` bounded and `α`-Hölder in `B`.
The Dirichlet problem `L₀ u = F` in `B`, `u = 0` on `∂B`, has a solution
`u ∈ C^{2,α}(B) ∩ C⁰(B̄)` (Gilbarg–Trudinger, Theorem 6.14, as
`TauCeti.PDE.schauder_boundary_dirichlet_exists_aux`). By uniqueness for strong solutions
(`eqOn_of_strongOp_eq_nonDivergenceOp`), `w = u` in `B`, so `ψ = u` in `B_{R/4}(x₀)`.

## Main statements

* `strongOp_mul_eq`: the operator applied to a product, with the product-rule derivatives.
* `contDiffAt_of_local`: the regularity statement above.

## References

* D. Gilbarg and N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*,
  2nd ed., Springer, Theorems 6.14, 9.1 and 9.19.
-/

public section

noncomputable section

namespace ReactionDiffusionLib.LamLou.Internal.InteriorRegularity

open MeasureTheory Metric Set Filter Topology TauCeti.PDE ReactionDiffusionLib.GilbargTrudinger
open ReactionDiffusionLib.LamLou.Internal.Comparison
open scoped ENNReal NNReal ContDiff

variable {n : ℕ}

/-- **The operator applied to a product.** With the product-rule derivatives of `ζψ`,
`L₀(ζψ) = ζ(Lψ − cψ) + aⁱʲ(Dᵢζ Dⱼψ + Dⱼζ Dᵢψ) + ψ(aⁱʲDᵢⱼζ + bⁱDᵢζ)`, where `L₀ = aⁱʲDᵢⱼ + bⁱDᵢ`
and `L = L₀ + c`. -/
theorem strongOp_mul_eq (a : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (c ζ ψ : EuclideanSpace ℝ (Fin n) → ℝ) (Dζ Dψ : Fin n → EuclideanSpace ℝ (Fin n) → ℝ)
    (D2ζ D2ψ : Fin n → Fin n → EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    strongOp a b (fun _ => 0) (fun x => ζ x * ψ x) (fun i x => Dζ i x * ψ x + ζ x * Dψ i x)
        (fun i j x => D2ζ i j x * ψ x + Dζ i x * Dψ j x + Dζ j x * Dψ i x + ζ x * D2ψ i j x)
        x =
      ζ x * (strongOp a b c ψ Dψ D2ψ x - c x * ψ x) +
        ∑ i, ∑ j, a x i j * (Dζ i x * Dψ j x + Dζ j x * Dψ i x) +
        ψ x * (∑ i, ∑ j, a x i j * D2ζ i j x + ∑ i, b x i * Dζ i x) := by
  have hA : ∑ i, ∑ j, a x i j *
        (D2ζ i j x * ψ x + Dζ i x * Dψ j x + Dζ j x * Dψ i x + ζ x * D2ψ i j x) =
      ∑ i, ∑ j, ζ x * (a x i j * D2ψ i j x) +
        ∑ i, ∑ j, a x i j * (Dζ i x * Dψ j x + Dζ j x * Dψ i x) +
        ∑ i, ∑ j, ψ x * (a x i j * D2ζ i j x) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  have hB : ∑ i, b x i * (Dζ i x * ψ x + ζ x * Dψ i x) =
      ∑ i, ζ x * (b x i * Dψ i x) + ∑ i, ψ x * (b x i * Dζ i x) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  simp only [strongOp]
  rw [hA, hB]
  simp only [mul_add, mul_sub, Finset.mul_sum]
  ring

/-- The quadratic form of a matrix in coordinates. -/
theorem toQuadraticForm'_eq_sum (A : Matrix (Fin n) (Fin n) ℝ) (ξ : EuclideanSpace ℝ (Fin n)) :
    A.toQuadraticForm' ξ = ∑ i, ∑ j, A i j * ξ i * ξ j := by
  simp only [Matrix.toQuadraticForm'_apply, dotProduct, Matrix.mulVec, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

/-- **Uniform ellipticity in the sense of Tau Ceti** from a lower bound and bounded entries. -/
theorem uniformlyEllipticOn_of_bounds {B : Set (EuclideanSpace ℝ (Fin n))}
    {a : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ} {lam M : ℝ} (hlam : 0 < lam)
    (hell : ∀ x ∈ B, ∀ ξ : EuclideanSpace ℝ (Fin n),
      lam * ‖ξ‖ ^ 2 ≤ ∑ i, ∑ j, a x i j * ξ i * ξ j)
    (hM : ∀ x ∈ B, ∀ i j, |a x i j| ≤ M) :
    UniformlyEllipticOn B a lam (max lam (∑ _i : Fin n, ∑ _j : Fin n, M)) := by
  refine UniformlyEllipticOn.of_bounds hlam (le_max_left _ _) (fun x hx ξ => ?_)
    (fun x hx η ξ => ?_)
  · rw [toQuadraticForm'_eq_sum]
    exact hell x hx ξ
  · rw [← matrixBilinearForm_apply, ← Real.norm_eq_abs]
    refine ((matrixBilinearForm (a x)).le_opNorm₂ η ξ).trans ?_
    gcongr
    refine (norm_matrixBilinearForm_le_sum_abs (a x)).trans ((Finset.sum_le_sum fun i _ =>
      Finset.sum_le_sum fun j _ => hM x hx i j).trans (le_max_right _ _))

/-- **Interior `C²` regularity on a ball.** Let `ψ ∈ W^{2,n}(B_R(x₀))`, continuous with continuous
gradient on the closed ball, solve `aⁱʲDᵢⱼψ + bⁱDᵢψ + cψ = −μψ` almost everywhere in the ball,
with `a` uniformly elliptic, and `a, b, c, ψ, Dψ` bounded and `α`-Hölder in the ball. Then `ψ` is
`C²` at `x₀`. -/
theorem contDiffAt_of_local (hn : 0 < n) {α : ℝ≥0} (hα : 0 < α) (hα1 : α < 1)
    {x₀ : EuclideanSpace ℝ (Fin n)} {R : ℝ} (hR : 0 < R)
    {a : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {b : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {c ψ : EuclideanSpace ℝ (Fin n) → ℝ} {Dψ : Fin n → EuclideanSpace ℝ (Fin n) → ℝ}
    {D2ψ : Fin n → Fin n → EuclideanSpace ℝ (Fin n) → ℝ} {μ lam : ℝ} (hlam : 0 < lam)
    (hell : ∀ x ∈ ball x₀ R, ∀ ξ : EuclideanSpace ℝ (Fin n),
      lam * ‖ξ‖ ^ 2 ≤ ∑ i, ∑ j, a x i j * ξ i * ξ j)
    (ha : ∀ i j, IsBddHolderOn α (ball x₀ R) fun x => a x i j) {Kb : ℝ}
    (hbB : ∀ x ∈ ball x₀ R, ‖b x‖ ≤ Kb) {Hb : ℝ≥0} (hbH : HolderOnWith Hb α b (ball x₀ R))
    (hc : IsBddHolderOn α (ball x₀ R) c)
    (hψ : HasW2pWeakDerivs (ball x₀ R) n ψ Dψ D2ψ)
    (hψc : ContinuousOn ψ (closure (ball x₀ R)))
    (hDψc : ∀ i, ContinuousOn (Dψ i) (closure (ball x₀ R)))
    (hψH : IsBddHolderOn α (ball x₀ R) ψ) (hDψH : ∀ i, IsBddHolderOn α (ball x₀ R) (Dψ i))
    (hL : ∀ᵐ x ∂(volume.restrict (ball x₀ R)), -strongOp a b c ψ Dψ D2ψ x = μ * ψ x) :
    ContDiffAt ℝ 2 ψ x₀ := by
  set B := ball x₀ R with hBdef
  have hBo : IsOpen B := isOpen_ball
  have hBb : Bornology.IsBounded B := isBounded_ball
  have hBu : B ≠ univ := by
    intro h
    have hz : x₀ + EuclideanSpace.single (⟨0, hn⟩ : Fin n) R ∈ B := h ▸ mem_univ _
    simp [hBdef, dist_eq_norm, abs_of_pos hR] at hz
  have hp : (1 : ℝ≥0∞) ≤ n := by exact_mod_cast hn
  -- The cut-off `ζ`.
  let f : ContDiffBump x₀ := ⟨R / 4, R / 2, by positivity, by linarith⟩
  have hζ2 : ContDiff ℝ 2 f := f.contDiff
  have hζ3 : ContDiff ℝ 3 f := f.contDiff
  have hζW := hasW2pWeakDerivs_of_contDiff hBb hp hζ2
  have hDζc : ∀ i, Continuous (classD f i) := fun i =>
    (hζ2.continuous_fderiv (by norm_num)).clm_apply continuous_const
  have hw := PrincipalEigen.HasW2pWeakDerivs.mul_of_continuousOn hBo hBb hζW hψ
    f.continuous.continuousOn (fun i => (hDζc i).continuousOn) hψc hDψc
  -- The right-hand side `F`.
  set F : EuclideanSpace ℝ (Fin n) → ℝ := fun x => f x * (-(μ + c x) * ψ x) +
      ∑ i, ∑ j, a x i j * (classD f i x * Dψ j x + classD f j x * Dψ i x) +
      ψ x * (∑ i, ∑ j, a x i j * classD2 f i j x + ∑ i, b x i * classD f i x) with hFdef
  have hLw : ∀ᵐ x ∂(volume.restrict B), strongOp a b (fun _ => 0) (fun x => f x * ψ x)
      (fun i x => classD f i x * ψ x + f x * Dψ i x)
      (fun i j x => classD2 f i j x * ψ x + classD f i x * Dψ j x + classD f j x * Dψ i x +
        f x * D2ψ i j x) x = F x := by
    filter_upwards [hL] with x hx
    rw [strongOp_mul_eq a b c f ψ (classD f) Dψ (classD2 f) D2ψ x, hFdef]
    linear_combination (-(f x)) * hx
  -- `F` is bounded and `α`-Hölder in `B`.
  have hζH : IsBddHolderOn α B f :=
    isBddHolderOn_ball_of_contDiffOn isOpen_univ (subset_univ _)
      (f.contDiff (n := 1)).contDiffOn hα1.le
  have hDζH : ∀ i, IsBddHolderOn α B (classD f i) := fun i =>
    isBddHolderOn_ball_of_contDiffOn isOpen_univ (subset_univ _)
      (((hζ2.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const).contDiffOn)
      hα1.le
  have hD2ζH : ∀ i j, IsBddHolderOn α B (classD2 f i j) := fun i j =>
    isBddHolderOn_ball_of_contDiffOn isOpen_univ (subset_univ _)
      (((((hζ3.fderiv_right (m := 2) (by norm_num)).fderiv_right (m := 1)
        (by norm_num)).clm_apply contDiff_const).clm_apply contDiff_const).contDiffOn)
      hα1.le
  have hbiH : ∀ i, IsBddHolderOn α B fun x => b x i := fun i =>
    IsBddHolderOn.of_bound (A := Kb) (fun x hx => by
      simpa [Real.norm_eq_abs] using (PiLp.norm_apply_le (b x) i).trans (hbB x hx))
      (holderOnWith_apply_coord hbH i)
  have h1 : IsBddHolderOn α B fun x => -(μ + c x) * ψ x :=
    (((IsBddHolderOn.const (-1)).mul ((IsBddHolderOn.const μ).add hc)).mul hψH).congr
      fun x => by ring
  have hT : IsBddHolderOn α B fun x =>
      ∑ i, ∑ j, a x i j * (classD f i x * Dψ j x + classD f j x * Dψ i x) :=
    IsBddHolderOn.sum _ fun i _ => IsBddHolderOn.sum _ fun j _ =>
      (ha i j).mul (((hDζH i).mul (hDψH j)).add ((hDζH j).mul (hDψH i)))
  have hU : IsBddHolderOn α B fun x =>
      ∑ i, ∑ j, a x i j * classD2 f i j x + ∑ i, b x i * classD f i x :=
    (IsBddHolderOn.sum _ fun i _ => IsBddHolderOn.sum _ fun j _ =>
      (ha i j).mul (hD2ζH i j)).add (IsBddHolderOn.sum _ fun i _ => (hbiH i).mul (hDζH i))
  have hFH : IsBddHolderOn α B F := ((hζH.mul h1).add hT).add (hψH.mul hU)
  obtain ⟨Mf, hMf, hFb, hFH'⟩ := hFH
  -- One constant for the coefficients.
  choose Ca hCa0 hCab hCaH using ha
  set M : ℝ := ∑ i, ∑ j, Ca i j + max Kb 0 + Hb with hMdef
  have hCaM : ∀ i j, Ca i j ≤ M := by
    intro i j
    have h1 : Ca i j ≤ ∑ j', Ca i j' :=
      Finset.single_le_sum (fun j' _ => hCa0 i j') (Finset.mem_univ j)
    have h2 : ∑ j', Ca i j' ≤ ∑ i', ∑ j', Ca i' j' :=
      Finset.single_le_sum (f := fun i' => ∑ j', Ca i' j')
        (fun i' _ => Finset.sum_nonneg fun j' _ => hCa0 i' j') (Finset.mem_univ i)
    have : 0 ≤ max Kb 0 := le_max_right _ _
    have : (0 : ℝ) ≤ Hb := Hb.2
    linarith
  have hsum0 : 0 ≤ ∑ i, ∑ j, Ca i j :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => hCa0 i j
  have hKbM : Kb ≤ M := by
    have : (0 : ℝ) ≤ Hb := Hb.2
    linarith [le_max_left Kb 0]
  have hHbM : (Hb : ℝ) ≤ M := by linarith [le_max_right Kb 0]
  have hM0 : 0 ≤ M := by
    have : (0 : ℝ) ≤ Hb := Hb.2
    linarith [le_max_right Kb 0]
  have hEll := uniformlyEllipticOn_of_bounds hlam hell
    (fun x hx i j => (hCab i j x hx).trans (hCaM i j))
  have hcond : Condition947 B a b (fun _ => 0) lam (n * M / lam)
      (max ((M / lam) ^ 2) (M / lam)) :=
    StrongMax.condition947_of_bounds hlam hell fun x hx =>
      ⟨fun i j => (hCab i j x hx).trans (hCaM i j), (hbB x hx).trans hKbM, by simpa using hM0⟩
  -- The Dirichlet problem `L₀ u = F` in `B`, `u = 0` on `∂B`.
  obtain ⟨u, huc, huC, ⟨Mu, hMu⟩, -, hLu, hfru⟩ :=
    schauder_boundary_dirichlet_exists_aux hn hα hα1 (isC2AlphaDomain_ball hn x₀ hR hα1.le)
      (c := fun _ => 0) (f := F) (φ := fun _ => 0) (Mφ := 0) hEll hM0 hMf le_rfl
      (fun i j => ⟨fun x hx => (hCab i j x hx).trans (hCaM i j),
        (hCaH i j).mono_const (Real.toNNReal_le_toNNReal (hCaM i j))⟩)
      ⟨fun x hx => (hbB x hx).trans hKbM, hbH.mono_const (by
        rw [← Real.toNNReal_coe (r := Hb)]; exact Real.toNNReal_le_toNNReal hHbM)⟩
      ⟨fun x _ => by simpa using hM0, HolderOnWith.of_dist_le fun x _ y _ => by
        simp only [dist_self]; positivity⟩
      (fun _ _ => le_rfl) ⟨hFb, hFH'⟩ continuousOn_const contDiffOn_const
      (fun x _ => by simp) (HolderOnWith.of_dist_le fun x _ y _ => by simp)
  -- Uniqueness: `ζψ = u` in `B`.
  have heq := eqOn_of_strongOp_eq_nonDivergenceOp hn hBo hBb hBu hcond hw
    (f.continuous.continuousOn.mul hψc) huC hMu huc
    (by
      filter_upwards [hLw, ae_restrict_mem hBo.measurableSet] with x hx hxB
      rw [hx, hLu x hxB])
    (fun z hz => by
      have hz' : dist z x₀ = R := by
        rw [frontier_ball x₀ hR.ne', mem_sphere] at hz; exact hz
      rw [hfru z hz, f.zero_of_le_dist (by rw [hz']; change R / 2 ≤ R; linarith), zero_mul])
  -- `ψ = u` near `x₀`.
  have hev : u =ᶠ[𝓝 x₀] ψ := by
    filter_upwards [ball_mem_nhds x₀ (by positivity : (0 : ℝ) < R / 4)] with x hx
    have hxB : x ∈ B := ball_subset_ball (by linarith) hx
    rw [← heq x hxB, f.one_of_mem_closedBall (ball_subset_closedBall hx), one_mul]
  exact (huC.contDiffAt (hBo.mem_nhds (mem_ball_self hR))).congr_of_eventuallyEq hev.symm

end ReactionDiffusionLib.LamLou.Internal.InteriorRegularity
