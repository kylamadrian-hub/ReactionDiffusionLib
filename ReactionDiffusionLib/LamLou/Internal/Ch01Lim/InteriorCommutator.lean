/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.LamLou.Internal.Ch01Lim.C21Mul
public import ReactionDiffusionLib.LamLou.Internal.Ch01Lim.ApproxW12p
public import ReactionDiffusionLib.LamLou.Internal.Ch01Gen.Operator
public import ReactionDiffusionLib.LamLou.Internal.PrincipalEigen.Setting
public import ReactionDiffusionLib.ParabolicOblique.GradNorm
public import ReactionDiffusionLib.Krylov.Ch04_Parabolic.HessianNorm
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Group.Measure

/-!
# The operator on cut-off functions, and the lift to Krylov's carrier

For `θ ∈ C^{2,1}` (Lam–Lou, Definition 1.1.1) and time-independent coefficients `a, b, c`:

* `kOp a b c θ = −θ_t + a_s^{ij} D_{ij}θ + b^i D_iθ + cθ` (`a_s` the symmetric part of `a`);
  `kOp_eq_neg_parabolicOp`: `kOp a b c θ = −(θ_t + Lθ)` (Lam–Lou (1.1)) where `θ` is `C^{2,1}`;
* `kOp_cutoff`: for `v = η(t) ζ(x) w`, `kOp v = −η ζ (w_t + L w) + cutComm`, with the
  commutator `cutComm` containing only `w`, `Dw` and derivatives of `η`, `ζ`;
* `kL g (t, x) = g(x, −t)`: the lift to Krylov's carrier `ℝ × ℝ^N` with time reversal (Krylov's
  equations are backward, Lam–Lou's forward); `isW12pSobolev_kL`: a compactly supported
  `C^{2,1}` function lifts into `W^{1,2}_p` (Krylov, GSM 96, Definition 2.2.1), with Sobolev
  derivatives `−θ_t`, `D_iθ`, `D_jD_iθ`; `kOp_kL`: Krylov's operator on the lift is the lift of
  `kOp`;
* `eLpNorm_kL`: the lift preserves `L_p` norms.

## References

* K.-Y. Lam, Y. Lou, *Introduction to Reaction-Diffusion Equations*, Springer 2022, (1.1) and
  Definition 1.1.1, pp. 3–5.
* N. V. Krylov, *Lectures on Elliptic and Parabolic Equations in Sobolev Spaces*, GSM 96,
  Definition 2.2.1, p. 51.
-/

public section

namespace ReactionDiffusionLib.LamLou.Internal.Ch01Lim

open Filter Set Topology MeasureTheory
open ReactionDiffusionLib.LamLou.Internal.Ch01Gen
open ReactionDiffusionLib.LamLou.Internal.PrincipalEigen

variable {N : ℕ}

set_option hygiene false in
local notation "E" => EuclideanSpace ℝ (Fin N)

section Calculus

variable {V : Set (E × ℝ)} {θ : E × ℝ → ℝ}

/-- The spatial Hessian of a `C^{2,1}` function is symmetric. -/
theorem cXX_symm (h : IsC21On V θ) {X : E × ℝ} (hX : X ∈ V) (i j : Fin N) :
    cXX θ i j X = cXX θ j i X :=
  ((IsC21On.contDiffAt_slice h hX).isSymmSndFDerivAt (by simp)) _ _

/-- A linear form in coordinates. -/
theorem clm_apply_eq_sum (L : E →L[ℝ] ℝ) (v : E) :
    L v = ∑ i, v i * L (EuclideanSpace.single i 1) := by
  conv_lhs => rw [← (EuclideanSpace.basisFun (Fin N) ℝ).sum_repr v]
  simp [map_sum, EuclideanSpace.basisFun_repr]

/-- Lam–Lou (1.1) in coordinates, for time-independent coefficients. -/
theorem parabolicOp_eq_coord (a : E → Matrix (Fin N) (Fin N) ℝ) (b : E → E) (c : E → ℝ)
    (θ : E × ℝ → ℝ) (X : E × ℝ) :
    parabolicOp (fun X => a X.1) (fun X => b X.1) (fun X => c X.1) θ X =
      cT θ X - (∑ i, ∑ j, a X.1 i j * cXX θ j i X + ∑ i, b X.1 i * cX θ i X +
        c X.1 * θ X) := by
  rw [parabolicOp_apply', clm_apply_eq_sum]
  rfl

/-- The forward operator `−θ_t + a_s^{ij}D_{ij}θ + b^iD_iθ + cθ`, `a_s = (a + aᵀ)/2`. -/
@[expose] noncomputable def kOp (a : E → Matrix (Fin N) (Fin N) ℝ) (b : E → E) (c : E → ℝ)
    (θ : E × ℝ → ℝ) (X : E × ℝ) : ℝ :=
  -cT θ X + ∑ i, ∑ j, symmPart a X.1 i j * cXX θ i j X + ∑ i, b X.1 i * cX θ i X +
    c X.1 * θ X

theorem sum_symmPart_cXX (h : IsC21On V θ) {X : E × ℝ} (hX : X ∈ V)
    (a : E → Matrix (Fin N) (Fin N) ℝ) :
    ∑ i, ∑ j, symmPart a X.1 i j * cXX θ i j X = ∑ i, ∑ j, a X.1 i j * cXX θ j i X := by
  rw [sum_symmPart_mul_of_symm X.1 (M := fun i j => cXX θ i j X) (cXX_symm h hX)]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
    rw [cXX_symm h hX i j]

/-- `kOp θ = −(θ_t + Lθ)` where `θ` is `C^{2,1}`. -/
theorem kOp_eq_neg_parabolicOp (h : IsC21On V θ) {X : E × ℝ} (hX : X ∈ V)
    (a : E → Matrix (Fin N) (Fin N) ℝ) (b : E → E) (c : E → ℝ) :
    kOp a b c θ X = -parabolicOp (fun X => a X.1) (fun X => b X.1) (fun X => c X.1) θ X := by
  rw [parabolicOp_eq_coord, kOp, sum_symmPart_cXX h hX]
  ring

end Calculus

section Cutoff

variable {V : Set (E × ℝ)} {w : E × ℝ → ℝ} {ζ : E → ℝ} {η : ℝ → ℝ}

/-- The commutator of the operator with the cut-off `η(t) ζ(x)`. -/
@[expose] noncomputable def cutComm (a : E → Matrix (Fin N) (Fin N) ℝ) (b : E → E)
    (ζ : E → ℝ) (η : ℝ → ℝ) (w : E × ℝ → ℝ) (X : E × ℝ) : ℝ :=
  -(deriv η X.2 * ζ X.1 * w X) + η X.2 * (∑ i, ∑ j, symmPart a X.1 i j *
      (fderiv ℝ (fderiv ℝ ζ) X.1 (EuclideanSpace.single j 1) (EuclideanSpace.single i 1) *
          w X + fderiv ℝ ζ X.1 (EuclideanSpace.single i 1) * cX w j X +
        fderiv ℝ ζ X.1 (EuclideanSpace.single j 1) * cX w i X) +
    ∑ i, b X.1 i * (fderiv ℝ ζ X.1 (EuclideanSpace.single i 1) * w X))

/-- **The operator on a cut-off function**: `kOp (ηζw) = −ηζ(w_t + Lw) + cutComm`. -/
theorem kOp_cutoff (hw : IsC21On V w) (hζ : ContDiff ℝ 2 ζ) (hη : Differentiable ℝ η)
    {X : E × ℝ} (hX : X ∈ V) (a : E → Matrix (Fin N) (Fin N) ℝ) (b : E → E) (c : E → ℝ) :
    kOp a b c (fun X => η X.2 * (ζ X.1 * w X)) X =
      -(η X.2 * ζ X.1) *
          parabolicOp (fun X => a X.1) (fun X => b X.1) (fun X => c X.1) w X +
        cutComm a b ζ η w X := by
  have hζd : Differentiable ℝ ζ := hζ.differentiable (by norm_num)
  have hzw := IsC21On.space_mul hw hζ
  have hT : cT (fun X => η X.2 * (ζ X.1 * w X)) X =
      deriv η X.2 * (ζ X.1 * w X) + η X.2 * (ζ X.1 * cT w X) := by
    rw [cT_time_mul hzw hX (hη X.2), cT_space_mul]
  have hXd : ∀ i, cX (fun X => η X.2 * (ζ X.1 * w X)) i X =
      η X.2 * (fderiv ℝ ζ X.1 (EuclideanSpace.single i 1) * w X + ζ X.1 * cX w i X) :=
    fun i => by rw [cX_time_mul, cX_space_mul hw hζd hX]
  have hXXd : ∀ i j, cXX (fun X => η X.2 * (ζ X.1 * w X)) i j X =
      η X.2 * (fderiv ℝ (fderiv ℝ ζ) X.1 (EuclideanSpace.single j 1)
          (EuclideanSpace.single i 1) * w X +
        fderiv ℝ ζ X.1 (EuclideanSpace.single i 1) * cX w j X +
        fderiv ℝ ζ X.1 (EuclideanSpace.single j 1) * cX w i X + ζ X.1 * cXX w i j X) :=
    fun i j => by rw [cXX_time_mul, cXX_space_mul hw hζ hX]
  have h2 : ∑ i, ∑ j, symmPart a X.1 i j * cXX (fun X => η X.2 * (ζ X.1 * w X)) i j X =
      η X.2 * ∑ i, ∑ j, symmPart a X.1 i j *
        (fderiv ℝ (fderiv ℝ ζ) X.1 (EuclideanSpace.single j 1) (EuclideanSpace.single i 1) *
            w X + fderiv ℝ ζ X.1 (EuclideanSpace.single i 1) * cX w j X +
          fderiv ℝ ζ X.1 (EuclideanSpace.single j 1) * cX w i X) +
        η X.2 * ζ X.1 * ∑ i, ∑ j, symmPart a X.1 i j * cXX w i j X := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
      rw [hXXd]; ring
  have h1 : ∑ i, b X.1 i * cX (fun X => η X.2 * (ζ X.1 * w X)) i X =
      η X.2 * ∑ i, b X.1 i * (fderiv ℝ ζ X.1 (EuclideanSpace.single i 1) * w X) +
        η X.2 * ζ X.1 * ∑ i, b X.1 i * cX w i X := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by rw [hXd]; ring
  have hw' := kOp_eq_neg_parabolicOp hw hX a b c
  rw [kOp] at hw' ⊢
  rw [hT, h2, h1, cutComm]
  linear_combination (η X.2 * ζ X.1) * hw'

end Cutoff

section Support

variable {θ : E × ℝ → ℝ} {X : E × ℝ}

theorem cT_eq_zero_of_notMem (hX : X ∉ tsupport θ) : cT θ X = 0 := by
  rw [notMem_tsupport_iff_eventuallyEq] at hX
  have hc : Continuous fun s : ℝ => ((X.1, s) : E × ℝ) := by fun_prop
  have h1 : (fun s => θ (X.1, s)) =ᶠ[𝓝 X.2] fun _ => 0 := (hc.tendsto X.2).eventually hX
  simp only [cT, h1.deriv_eq, deriv_const]

theorem eventually_slice_zero (hX : X ∉ tsupport θ) :
    ∀ᶠ y in 𝓝 X.1, ∀ᶠ y' in 𝓝 y, θ (y', X.2) = 0 := by
  rw [notMem_tsupport_iff_eventuallyEq] at hX
  have hc : Continuous fun y : E => ((y, X.2) : E × ℝ) := by fun_prop
  have h1 := (hc.tendsto X.1).eventually hX.eventually_nhds
  filter_upwards [h1] with y hy
  exact (hc.tendsto y).eventually hy

theorem cX_eq_zero_of_notMem (hX : X ∉ tsupport θ) (i : Fin N) : cX θ i X = 0 := by
  have h1 : (fun y => θ (y, X.2)) =ᶠ[𝓝 X.1] fun _ => 0 :=
    (eventually_slice_zero hX).self_of_nhds
  simp [cX, h1.fderiv_eq]

theorem cXX_eq_zero_of_notMem (hX : X ∉ tsupport θ) (i j : Fin N) : cXX θ i j X = 0 := by
  have h1 : fderiv ℝ (fun y => θ (y, X.2)) =ᶠ[𝓝 X.1] fun _ => 0 := by
    filter_upwards [eventually_slice_zero hX] with y hy
    have hy' : (fun y' => θ (y', X.2)) =ᶠ[𝓝 y] fun _ => (0 : ℝ) := hy
    simp [hy'.fderiv_eq]
  simp [cXX, h1.fderiv_eq]

theorem kOp_eq_zero_of_notMem (hX : X ∉ tsupport θ) (a : E → Matrix (Fin N) (Fin N) ℝ)
    (b : E → E) (c : E → ℝ) : kOp a b c θ X = 0 := by
  simp [kOp, cT_eq_zero_of_notMem hX, cX_eq_zero_of_notMem hX, cXX_eq_zero_of_notMem hX,
    image_eq_zero_of_notMem_tsupport hX]

end Support

section Univ

variable {θ : E × ℝ → ℝ}

theorem cT_eq_c21T (h : IsC21On univ θ) : cT θ = c21T θ := funext fun X => (c21T_eq_cT h X).symm

theorem cX_eq_c21X (h : IsC21On univ θ) (i : Fin N) : cX θ i = c21X θ i :=
  funext fun X => (c21X_eq_cX h i X).symm

theorem cXX_eq_c21XX (h : IsC21On univ θ) (i j : Fin N) : cXX θ i j = c21XX θ i j :=
  funext fun X => (c21XX_eq_cXX h i j X).symm

theorem continuous_cT (h : IsC21On univ θ) : Continuous (cT θ) :=
  cT_eq_c21T h ▸ continuous_c21T h

theorem continuous_cX (h : IsC21On univ θ) (i : Fin N) : Continuous (cX θ i) :=
  cX_eq_c21X h i ▸ continuous_c21X h i

theorem continuous_cXX (h : IsC21On univ θ) (i j : Fin N) : Continuous (cXX θ i j) :=
  cXX_eq_c21XX h i j ▸ continuous_c21XX h i j

theorem hasDerivAt_cT (h : IsC21On univ θ) (x : E) (t : ℝ) :
    HasDerivAt (fun s => θ (x, s)) (cT θ (x, t)) t :=
  IsC21On.hasDerivAt_time h (X := (x, t)) (mem_univ _)

theorem hasDerivAt_cX (h : IsC21On univ θ) (i : Fin N) (x : E) (t : ℝ) (s₀ : ℝ) :
    HasDerivAt (fun s : ℝ => θ (x + s • EuclideanSpace.single i 1, t))
      (cX θ i (x + s₀ • EuclideanSpace.single i 1, t)) s₀ := by
  rw [← c21X_eq_cX h]
  exact hasDerivAt_c21X h i x t s₀

theorem hasDerivAt_cXX (h : IsC21On univ θ) (i j : Fin N) (x : E) (t : ℝ) (s₀ : ℝ) :
    HasDerivAt (fun s : ℝ => cX θ i (x + s • EuclideanSpace.single j 1, t))
      (cXX θ i j (x + s₀ • EuclideanSpace.single j 1, t)) s₀ := by
  rw [← c21XX_eq_cXX h, cX_eq_c21X h]
  exact hasDerivAt_c21XX h i j x t s₀

end Univ

section Lift

/-- The lift `(t, x) ↦ g(x, −t)` to Krylov's carrier (time reversed), as a complex function. -/
@[expose] noncomputable def kL (g : E × ℝ → ℝ) (z : ℝ × (Fin N → ℝ)) : ℂ :=
  (g (WithLp.toLp 2 z.2, -z.1) : ℂ)

theorem continuous_kL {g : E × ℝ → ℝ} (hg : Continuous g) : Continuous (kL g) := by
  unfold kL
  fun_prop

theorem hasCompactSupport_kL {g : E × ℝ → ℝ} (hg : HasCompactSupport g) :
    HasCompactSupport (kL g) := by
  set ψ : E × ℝ → ℝ × (Fin N → ℝ) := fun X => (-X.2, WithLp.ofLp X.1) with hψ
  have hψc : Continuous ψ := by
    simp only [hψ]
    fun_prop
  refine HasCompactSupport.intro (hg.image hψc) fun z hz => ?_
  have hz' : ((WithLp.toLp 2 z.2, -z.1) : E × ℝ) ∉ tsupport g := fun h => hz
    ⟨_, h, by simp only [hψ]; ext <;> simp⟩
  simp [kL, image_eq_zero_of_notMem_tsupport hz']

theorem hasDerivAt_kL_space {g gi : E × ℝ → ℝ} (i : Fin N)
    (hg : ∀ (x : E) (t s₀ : ℝ), HasDerivAt (fun s : ℝ => g (x + s • EuclideanSpace.single i 1, t))
      (gi (x + s₀ • EuclideanSpace.single i 1, t)) s₀)
    (z : ℝ × (Fin N → ℝ)) :
    HasDerivAt (fun s : ℝ => kL g (z.1, Function.update z.2 i s)) (kL gi z) (z.2 i) := by
  have h1 := (hg (WithLp.toLp 2 z.2) (-z.1) (z.2 i - z.2 i)).comp_sub_const (z.2 i) (z.2 i)
  rw [sub_self, zero_smul, add_zero] at h1
  have h2 := h1.ofReal_comp
  convert h2 using 1
  · funext s
    simp only [kL, toLp_update]
  · rfl

theorem hasDerivAt_kL_time {g gt : E × ℝ → ℝ}
    (hg : ∀ (x : E) (t : ℝ), HasDerivAt (fun s : ℝ => g (x, s)) (gt (x, t)) t)
    (z : ℝ × (Fin N → ℝ)) :
    HasDerivAt (fun s : ℝ => kL g (s, z.2)) (kL (fun X => -gt X) z) z.1 := by
  have h1 := ((hg (WithLp.toLp 2 z.2) (-z.1)).comp z.1 (hasDerivAt_neg z.1)).ofReal_comp
  convert h1 using 1
  · rfl
  · simp only [kL]
    push_cast
    ring

/-- **A compactly supported `C^{2,1}` function, lifted to Krylov's carrier with time reversed,
is in `W^{1,2}_p(Q)`** for every `Q` and `p`, with Sobolev derivatives `−θ_t`, `D_iθ`,
`D_jD_iθ` evaluated at `(x, −t)`. -/
theorem isW12pSobolev_kL {θ : E × ℝ → ℝ} (hθ : IsC21On univ θ) (hc : HasCompactSupport θ)
    (p : ENNReal) (Q : Set (ℝ × (Fin N → ℝ))) :
    Krylov.IsW12pSobolev p Q (kL θ) (kL (fun X => -cT θ X)) (fun i => kL (cX θ i))
      (fun i j => kL (cXX θ i j)) := by
  have hθc : Continuous θ := (IsC21On.contDiff_of_univ hθ).continuous
  have hsT : HasCompactSupport (cT θ) := cT_eq_c21T hθ ▸ hasCompactSupport_c21T hc
  have hsX : ∀ i, HasCompactSupport (cX θ i) := fun i =>
    cX_eq_c21X hθ i ▸ hasCompactSupport_c21X hc i
  have hsXX : ∀ i j, HasCompactSupport (cXX θ i j) := fun i j =>
    cXX_eq_c21XX hθ i j ▸ hasCompactSupport_c21XX hc i j
  exact isW12pSobolev_of_compact (continuous_kL hθc)
    (continuous_kL (continuous_cT hθ).neg)
    (fun i => continuous_kL (continuous_cX hθ i))
    (fun i j => continuous_kL (continuous_cXX hθ i j))
    (hasCompactSupport_kL hc) (hasCompactSupport_kL hsT.neg)
    (fun i => hasCompactSupport_kL (hsX i)) (fun i j => hasCompactSupport_kL (hsXX i j))
    (fun z _ => hasDerivAt_kL_time (hasDerivAt_cT hθ) z)
    (fun i z _ => hasDerivAt_kL_space i (hasDerivAt_cX hθ i) z)
    (fun i j z _ => hasDerivAt_kL_space j (hasDerivAt_cXX hθ i j) z)

/-- Krylov's backward operator on the lift is the lift of `kOp`. -/
theorem kOp_kL (a : E → Matrix (Fin N) (Fin N) ℝ) (b : E → E) (c : E → ℝ)
    (θ : E × ℝ → ℝ) (lam : ℝ) (z : ℝ × (Fin N → ℝ)) :
    kL (fun X => -cT θ X) z +
        ∑ i, ∑ j, (symmPart a (WithLp.toLp 2 z.2) i j : ℂ) * kL (cXX θ i j) z +
        ∑ i, (b (WithLp.toLp 2 z.2) i : ℂ) * kL (cX θ i) z +
        (c (WithLp.toLp 2 z.2) : ℂ) * kL θ z - (lam : ℂ) * kL θ z =
      kL (fun X => kOp a b c θ X - lam * θ X) z := by
  simp only [kL, kOp]
  push_cast
  ring

/-- The pointwise norm of the spatial gradient. -/
@[expose] noncomputable def gN (θ : E × ℝ → ℝ) (X : E × ℝ) : ℝ :=
  Real.sqrt (∑ i, cX θ i X ^ 2)

theorem gradNorm_kL (θ : E × ℝ → ℝ) (z : ℝ × (Fin N → ℝ)) :
    ParabolicOblique.gradNorm (fun i => kL (cX θ i)) z = gN θ (WithLp.toLp 2 z.2, -z.1) := by
  simp [ParabolicOblique.gradNorm, gN, kL, Complex.norm_real, Real.norm_eq_abs, sq_abs]

theorem abs_cX_le_gN (θ : E × ℝ → ℝ) (i : Fin N) (X : E × ℝ) : |cX θ i X| ≤ gN θ X := by
  rw [gN, ← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (Finset.single_le_sum (f := fun j => cX θ j X ^ 2)
    (fun j _ => sq_nonneg _) (Finset.mem_univ i))

theorem norm_kL (g : E × ℝ → ℝ) (z : ℝ × (Fin N → ℝ)) :
    ‖kL g z‖ = |g (WithLp.toLp 2 z.2, -z.1)| := by
  simp [kL, Complex.norm_real, Real.norm_eq_abs]

end Lift

section Transfer

/-- The map `(t, x) ↦ (x, −t)` from Krylov's carrier to `ℝ^N × ℝ`. -/
@[expose] noncomputable def eK (z : ℝ × (Fin N → ℝ)) : E × ℝ := (WithLp.toLp 2 z.2, -z.1)

theorem eK_eq : (eK : ℝ × (Fin N → ℝ) → E × ℝ) =
    Prod.swap ∘ Prod.map (fun t : ℝ => -t) (WithLp.toLp 2) := rfl

theorem measurePreserving_eK :
    MeasurePreserving (eK : ℝ × (Fin N → ℝ) → E × ℝ) volume volume := by
  rw [eK_eq]
  exact (Measure.measurePreserving_swap).comp
    ((Measure.measurePreserving_neg (volume : Measure ℝ)).prod
      (PiLp.volume_preserving_toLp (Fin N)))

theorem measurableEmbedding_eK : MeasurableEmbedding (eK : ℝ × (Fin N → ℝ) → E × ℝ) := by
  rw [eK_eq]
  exact MeasurableEquiv.prodComm.measurableEmbedding.comp
    ((MeasurableEquiv.neg ℝ).measurableEmbedding.prodMap
      (MeasurableEquiv.toLp 2 (Fin N → ℝ)).measurableEmbedding)

/-- **The lift preserves `L_p` norms.** -/
theorem eLpNorm_kL (g : E × ℝ → ℝ) (p : ENNReal) :
    eLpNorm (kL g) p volume = eLpNorm (fun X => (g X : ℂ)) p volume := by
  have e : kL g = (fun X => (g X : ℂ)) ∘ eK := rfl
  rw [e, ← measurableEmbedding_eK.eLpNorm_map_measure, measurePreserving_eK.map_eq]

end Transfer

end ReactionDiffusionLib.LamLou.Internal.Ch01Lim

end
