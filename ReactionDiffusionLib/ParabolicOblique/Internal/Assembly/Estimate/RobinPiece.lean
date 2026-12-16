/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.ParabolicOblique.Internal.Assembly.Estimate.Gauge
public import ReactionDiffusionLib.ParabolicOblique.Internal.Assembly.DataClassG
public import ReactionDiffusionLib.ParabolicOblique.Internal.Assembly.Solvability
public import ReactionDiffusionLib.ParabolicOblique.Internal.Assembly.LemmaCRFiniteTime
public import ReactionDiffusionLib.ParabolicOblique.Internal.Flatten.SliceCoeff

/-!
# The Robin boundary piece

From the Robin to the Neumann condition by a gauge, the Robin boundary piece after
straightening, the inverse gauge, and bounds uniform in the base point.

Sections, in dependency order (each keeps its own docstring, `open`s and
`variable`s):

* The Robin gauge on `{t > T, x_0 > 0}`: from the Robin to the Neumann condition with data in `G`
* The boundary piece with a Robin condition after straightening
* The inverse gauge
* The Robin boundary piece with a gauge bound uniform in the base point
* Multipliers with a leading constant depending only on `sup |f|`

## References

* N. V. Krylov, *Lectures on Elliptic and Parabolic Equations in Sobolev Spaces*, Graduate
  Studies in Mathematics 96, AMS, 2008.
-/

/-!
## The Robin gauge on `{t > T, x_0 > 0}`: from the Robin to the Neumann condition with data in `G`

Boundary piece of the bounded-domain assembly, Robin step. After flattening and straightening,
the boundary condition of `v ∈ W^{1,2}_p(Q_T)`, `Q_T = {t > T, x_0 > 0}`, reads
`W̊(D_0 v + m(t, x′) v − g)` with a boundary coefficient `m` on `ℝ × E`, `E` the Euclidean
space of the tangential variables `x′ = (x_1, …, x_n)`. For the gauge multiplier
`f = η e^{x_0 E_ψ m}` (`extExpMul`) and `h = (D_0 η) e^{x_0 E_ψ m}` the function `V = f v`
satisfies the Neumann condition `W̊(D_0 V − ĝ)`, `ĝ = f g + h v`, with
`ĝ ∈ G(Q_T)` and `‖ĝ‖_{G,λ} ≤ (n + 3) B (‖g‖_{G,λ} + λ^{-1/2} ‖v‖_{W,λ})`
(`exists_robin_gauge_neumann`). The coefficient `m` on `ℝ × E` is read on `ℝ × ℝ^n` through
`toLp`, with Lipschitz constant multiplied by `√n` (`isBoundaryCoeff_comp_toLp`).

### References

* N. V. Krylov, *Lectures on Elliptic and Parabolic Equations in Sobolev Spaces*, GSM 96,
  §§8.3–8.5 (localisation, flattening, freezing and absorption; elliptic case).
-/

@[expose] public section

namespace ReactionDiffusionLib.ParabolicOblique.Assembly

open MeasureTheory Filter Topology Set Function ReactionDiffusionLib.Krylov
  ReactionDiffusionLib.ParabolicOblique.BoundaryStraightening
  ReactionDiffusionLib.ParabolicOblique.HalfSpaceNeumann
open scoped ENNReal NNReal

variable {n : ℕ}

/-- A boundary coefficient on `ℝ × E` read on `ℝ × ℝ^n` through `toLp` (sup norm on `ℝ^n`): the
Lipschitz constant is multiplied by `√n`. -/
theorem isBoundaryCoeff_comp_toLp {θ K L H : ℝ} {m : ℝ × EuclideanSpace ℝ (Fin n) → ℝ}
    (hm : IsBoundaryCoeff θ K L H m) (hL : 0 ≤ L) :
    IsBoundaryCoeff θ K (L * Flatten.eucC n) H fun q => m (q.1, WithLp.toLp 2 q.2) where
  abs_le q := hm.abs_le _
  lip t y y' := by
    refine (hm.lip t _ _).trans ?_
    have h := Flatten.dist_toLp_le y y'
    rw [dist_eq_norm, dist_eq_norm] at h
    calc L * ‖WithLp.toLp 2 y - WithLp.toLp 2 y'‖ ≤ L * (Flatten.eucC n * ‖y - y'‖) := by
          gcongr
      _ = L * Flatten.eucC n * ‖y - y'‖ := by ring
  hol t t' y := hm.hol t t' _

theorem toLp_succAbove_zero (z : ℝ × (Fin (n + 1) → ℝ)) :
    (WithLp.toLp 2 fun j : Fin n => z.2 ((0 : Fin (n + 1)).succAbove j)) =
      WithLp.toLp 2 (Fin.tail z.2) := by
  congr 1

/-- **The Robin gauge with data in `G`.** For a boundary coefficient `m` on `ℝ × E`
(`θ > ½`), a mollifier `ψ` and a `C²` cut-off `η` with compact support vanishing on
`{|x_0| ≥ 1}`, there is `B ≥ 0` such that for every `T ∈ ℝ`, `λ ≥ 1`,
`v ∈ W^{1,2}_p(Q_T)` and `g ∈ G(Q_T)` with `W̊(D_0 v + m(t, x′) v − g)`, the function
`V = f v` (`f = extExpMul ψ m′ η 0`, Leibniz derivatives) lies in `W^{1,2}_p(Q_T)`, the gauged
data `ĝ = f g + h v` lie in `G(Q_T)`, `W̊(D_0 V − ĝ)`, and
`‖ĝ‖_{G,λ} ≤ (n + 3) B ‖g‖_{G,λ} + (n + 3) B λ^{-1/2} ‖v‖_{W,λ}`. -/
theorem exists_robin_gauge_neumann {θ K L H : ℝ} {m : ℝ × EuclideanSpace ℝ (Fin n) → ℝ}
    (hm : IsBoundaryCoeff θ K L H m) (hθ : 1 / 2 < θ) (hH : 0 ≤ H) (hL : 0 ≤ L)
    {ψ : ℝ × (Fin n → ℝ) → ℝ} (hψ : ContDiff ℝ 2 ψ) (hψc : HasCompactSupport ψ)
    (hψ1 : ∫ q, ψ q = 1) {η : ℝ × (Fin (n + 1) → ℝ) → ℝ} (hη : ContDiff ℝ 2 η) {R : ℝ}
    (hηR : ∀ z, R < ‖z‖ → η z = 0) (hηk : ∀ z, 1 ≤ |z.2 0| → η z = 0) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ {p : ℝ≥0∞}, 1 ≤ p → p ≠ ∞ → ∀ (T : ℝ) {lam : ℝ}, 1 ≤ lam →
      ∀ {v vt : ℝ × (Fin (n + 1) → ℝ) → ℂ} {vx : Fin (n + 1) → ℝ × (Fin (n + 1) → ℝ) → ℂ}
        {vxx : Fin (n + 1) → Fin (n + 1) → ℝ × (Fin (n + 1) → ℝ) → ℂ},
      IsW12pSobolev p (neumannCyl 0 (T : WithBot ℝ)) v vt vx vxx →
      ∀ {g gt : ℝ × (Fin (n + 1) → ℝ) → ℂ} {gx : Fin (n + 1) → ℝ × (Fin (n + 1) → ℝ) → ℂ},
      IsLiftClassG p (neumannCyl (0 : Fin (n + 1)) (T : WithBot ℝ)) g gt gx →
      IsW01pZero p (neumannCyl (0 : Fin (n + 1)) (T : WithBot ℝ)) (fun z =>
        vx 0 z + (m (z.1, WithLp.toLp 2 (Fin.tail z.2)) : ℂ) * v z - g z) →
      let m' : ℝ × (Fin n → ℝ) → ℝ := fun q => m (q.1, WithLp.toLp 2 q.2)
      let f := extExpMul ψ m' η 0
      let h : ℝ × (Fin (n + 1) → ℝ) → ℝ :=
        fun z => dX η 0 z * Real.exp (extProd ψ m' (splitMap 0 z))
      IsW12pSobolev p (neumannCyl 0 (T : WithBot ℝ)) (fun z => v z * f z)
        (fun z => vt z * f z + v z * dT f z)
        (fun i z => vx i z * f z + v z * dX f i z)
        (fun i j z => vxx i j z * f z + vx i z * dX f j z +
          (vx j z * dX f i z + v z * sliceDeriv (dX f i) j z)) ∧
      IsLiftClassG p (neumannCyl (0 : Fin (n + 1)) (T : WithBot ℝ))
        (fun z => (f z : ℂ) * g z + (h z : ℂ) * v z)
        (fun z => ((dT f z : ℂ) * g z + (f z : ℂ) * gt z) +
          ((dT h z : ℂ) * v z + (h z : ℂ) * vt z))
        (fun i z => ((dX f i z : ℂ) * g z + (f z : ℂ) * gx i z) +
          ((dX h i z : ℂ) * v z + (h z : ℂ) * vx i z)) ∧
      IsW01pZero p (neumannCyl (0 : Fin (n + 1)) (T : WithBot ℝ)) (fun z =>
        (vx 0 z * f z + v z * dX f 0 z) - ((f z : ℂ) * g z + (h z : ℂ) * v z)) ∧
      gNormH p (neumannCyl 0 (T : WithBot ℝ)) lam
        (fun z => (f z : ℂ) * g z + (h z : ℂ) * v z)
        (fun z => ((dT f z : ℂ) * g z + (f z : ℂ) * gt z) +
          ((dT h z : ℂ) * v z + (h z : ℂ) * vt z))
        (fun i z => ((dX f i z : ℂ) * g z + (f z : ℂ) * gx i z) +
          ((dX h i z : ℂ) * v z + (h z : ℂ) * vx i z)) ≤
        ENNReal.ofReal ((n + 3) * B) * gNormH p (neumannCyl 0 (T : WithBot ℝ)) lam g gt gx +
          ENNReal.ofReal ((n + 3) * B) * ENNReal.ofReal (Real.sqrt lam)⁻¹ *
            wNormLam p (neumannCyl 0 (T : WithBot ℝ)) lam v vt vx vxx := by
  have hθ0 : 0 < θ := by linarith
  set m' : ℝ × (Fin n → ℝ) → ℝ := fun q => m (q.1, WithLp.toLp 2 q.2) with hm'_def
  have hm' := isBoundaryCoeff_comp_toLp hm hL
  have hL' : 0 ≤ L * Flatten.eucC n := mul_nonneg hL (Flatten.eucC n).coe_nonneg
  have hψ1' : ContDiff ℝ 1 ψ := hψ.of_le (by norm_num)
  have hη1 : ContDiff ℝ 1 η := hη.of_le (by norm_num)
  set f := extExpMul ψ m' η 0 with hf_def
  have hFc : ContDiff ℝ 1 fun z => extProd ψ m' (splitMap 0 z) :=
    (contDiff_extProd hm' hθ hH hL' hψ1' hψc hψ1).comp (splitMap 0).contDiff
  have hE : ContDiff ℝ 1 fun z => Real.exp (extProd ψ m' (splitMap 0 z)) :=
    Real.contDiff_exp.comp hFc
  have hf : ContDiff ℝ 1 f := hη1.mul hE
  have hfR : ∀ z, R < ‖z‖ → f z = 0 := fun z hz => by simp [hf_def, extExpMul, hηR z hz]
  set h : ℝ × (Fin (n + 1) → ℝ) → ℝ :=
    fun z => dX η 0 z * Real.exp (extProd ψ m' (splitMap 0 z)) with hh_def
  have hDηc : ContDiff ℝ 1 (dX η 0) :=
    (hη.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const
  have hh : ContDiff ℝ 1 h := hDηc.mul hE
  have hfar : IsOpen {z : ℝ × (Fin (n + 1) → ℝ) | R < ‖z‖} :=
    isOpen_lt continuous_const continuous_norm
  have hhR : ∀ z, R < ‖z‖ → h z = 0 := fun z hz => by
    simp [hh_def, dX_eq_zero_of_open hfar (fun y hy => hηR y hy) 0 hz]
  obtain ⟨B₁, hB₁, hf0, hfT, hfX⟩ := exists_bound_dT_dX hf (hasCompactSupport_of_far hfR)
  obtain ⟨B₂, hB₂, hh0, hhT, hhX⟩ := exists_bound_dT_dX hh (hasCompactSupport_of_far hhR)
  refine ⟨max B₁ B₂, le_max_of_le_left hB₁, fun {p} hp1 hp T lam hlam v vt vx vxx hv g gt gx
    hg hB => ?_⟩
  have hR := lemmaR_boundary_neumannCyl hm' hθ hH hL' hψ hψc hψ1 hη hηR 0 T hηk hp1 hp hv
    (g := g) (by
      refine hB.congr_ae (Eventually.of_forall fun z => ?_)
      simp only [toLp_succAbove_zero])
  have hGD := gaugeData_isLiftClassG_le_neumannCyl hp1 hp (k := 0) (T : WithBot ℝ) hlam hg hv
    hf hh (B := max B₁ B₂) (fun z => (hf0 z).trans (le_max_left _ _))
    (fun z => (hfT z).trans (le_max_left _ _)) (fun i z => (hfX i z).trans (le_max_left _ _))
    (fun z => (hh0 z).trans (le_max_right _ _)) (fun z => (hhT z).trans (le_max_right _ _))
    (fun i z => (hhX i z).trans (le_max_right _ _))
  refine ⟨isW12pSobolev_mul_extExpMul hm' hθ hH hL' hψ hψc hψ1 hη hηR 0 hηk hp1 hp hv,
    hGD.1, ?_, ?_⟩
  · refine hR.congr_ae (Eventually.of_forall fun z => ?_)
    push_cast
    ring
  · refine hGD.2.trans_eq ?_
    have e : ((n + 1 : ℕ) : ℝ) + 2 = (n : ℝ) + 3 := by push_cast; ring
    rw [e]

end ReactionDiffusionLib.ParabolicOblique.Assembly

end

/-!
## The boundary piece with a Robin condition after straightening

Boundary piece of the bounded-domain assembly, Robin step, in straightened coordinates on
`Q_T = {t > T, x_0 > 0}`, `T ∈ ℝ`. Let `Φ̃ = straightenGlob` (radius `r`, time window `τ`, base
point `(t₀, y₀)`), `v = u ∘ Ψ̃` with the chain-rule derivatives, and assume the Robin condition
`W̊(D_0 v + m(t, x′) v − g)`, `g ∈ G(Q_T)`, for a boundary coefficient `m` on `ℝ × E`
(this is the output of `isW01pZero_straightenGlob_bdry`). With the gauge `V = f v`,
`f = η e^{x_0 E_ψ m}` (`exists_robin_gauge_neumann`), the multiplier estimates of the gauge
(`exists_extExpMul_gauge_bounds`) and `exists_boundary_piece_gauge_le`:

`‖u‖_{W,λ} ≤ 2C (C_f N C_f (C_op L_u + E′ + (n + 3) B ‖g‖_{G,λ}))`

(`exists_robin_piece_le`), provided `C_f ≥ max(1, B)`, the inverse-gauge bound
`‖v‖_{W,λ} ≤ C_f ‖V‖_{W,λ}`, the operator bound `‖L̃ v‖ ≤ C_op L_u + E′`, and the smallness
condition `C_f N (C_f ε′ + 2δ) ≤ 1/2` with `δ = c_{n,κ} B λ^{-1/2}`. Here `r, τ, C, N` do not depend
on the base point, on `m`, on `η`, on `T` or on `λ ≥ 1`; `B` depends on `m`, `ψ`, `η` only.

### References

* N. V. Krylov, *Lectures on Elliptic and Parabolic Equations in Sobolev Spaces*, GSM 96,
  §§8.3–8.5 (localisation, flattening, freezing and absorption; elliptic case).
-/

@[expose] public section

namespace ReactionDiffusionLib.ParabolicOblique.Assembly

open MeasureTheory Filter Topology Set Function ReactionDiffusionLib.Krylov
  ReactionDiffusionLib.ParabolicOblique.ChangeOfVariables
  ReactionDiffusionLib.ParabolicOblique.BoundaryStraightening
  ReactionDiffusionLib.ParabolicOblique.HalfSpaceNeumann
open scoped ENNReal NNReal

variable {n : ℕ}

/-- The gauge multiplier `η e^{x_0 E_ψ m}` for a boundary coefficient `m` on `ℝ × E`. -/
noncomputable abbrev robinMul (ψg : ℝ × (Fin n → ℝ) → ℝ) (m : ℝ × EuclideanSpace ℝ (Fin n) → ℝ)
    (η : ℝ × (Fin (n + 1) → ℝ) → ℝ) : ℝ × (Fin (n + 1) → ℝ) → ℝ :=
  extExpMul ψg (fun q => m (q.1, WithLp.toLp 2 q.2)) η 0

/-- The constant of the gauge commutators, `δ = robinDeltaConst n κ · B · λ^{-1/2}`. -/
noncomputable def robinDeltaConst (n : ℕ) (κ : ℝ) : ℝ :=
  1 + ((n + 1 : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ) * κ⁻¹ + 2 * ((n + 1 : ℕ) : ℝ) * κ⁻¹ + (n + 3)

theorem robinDeltaConst_nonneg (n : ℕ) {κ : ℝ} (hκ : 0 < κ) : 0 ≤ robinDeltaConst n κ := by
  unfold robinDeltaConst
  have := inv_pos.2 hκ
  positivity

/-- **The boundary piece with a Robin condition, straightened coordinates** (`T ∈ ℝ`). -/
theorem exists_robin_piece_le {ψ V1 : ℝ × EuclideanSpace ℝ (Fin n) → ℝ}
    {V' : Fin n → ℝ × EuclideanSpace ℝ (Fin n) → ℝ} {θ K L H : ℝ}
    (hV : IsBoundaryCoeff θ K L H V1) (hV' : ∀ j, IsBoundaryCoeff θ K L H (V' j))
    (hθ : 1 / 2 < θ) (hH : 0 ≤ H) (hL : 0 ≤ L) (hψ : ContDiff ℝ 2 ψ)
    (hψc : HasCompactSupport ψ) (hψ0 : ∀ q, 0 ≤ ψ q) (hψ1 : ∫ q, ψ q = 1) {c : ℝ}
    (hc0 : 0 < c) (hc : ∀ q, c ≤ 1 + V1 q) {κ : ℝ} (hκ : 0 < κ ∧ κ < 1) {p : ℝ≥0∞}
    (hp : 1 < p) (hp' : p < ∞) :
    ∃ r τ : ℝ, 0 < r ∧ r ≤ 1 / 3 ∧ 0 < τ ∧ ∃ C N : ℝ≥0,
      ∀ t₀ (y₀ : EuclideanSpace ℝ (Fin n)) {Km Lm Hm : ℝ}
        {m : ℝ × EuclideanSpace ℝ (Fin n) → ℝ}, IsBoundaryCoeff θ Km Lm Hm m → 0 ≤ Hm →
        0 ≤ Lm → ∀ {ψg : ℝ × (Fin n → ℝ) → ℝ}, ContDiff ℝ 2 ψg → HasCompactSupport ψg →
        ∫ q, ψg q = 1 → ∀ {η : ℝ × (Fin (n + 1) → ℝ) → ℝ}, ContDiff ℝ 2 η → ∀ {R : ℝ},
        (∀ z, R < ‖z‖ → η z = 0) → (∀ z, 1 ≤ |z.2 0| → η z = 0) →
      ∃ B : ℝ, 0 ≤ B ∧ ∀ (T lam : ℝ), 1 ≤ lam →
      ∀ {u ut : ℝ × (Fin (n + 1) → ℝ) → ℂ} {ux : Fin (n + 1) → ℝ × (Fin (n + 1) → ℝ) → ℂ}
        {uxx : Fin (n + 1) → Fin (n + 1) → ℝ × (Fin (n + 1) → ℝ) → ℂ},
        IsW12pSobolev p (neumannCyl 0 (T : WithBot ℝ)) u ut ux uxx →
      ∀ {v vt : ℝ × (Fin (n + 1) → ℝ) → ℂ} {vx : Fin (n + 1) → ℝ × (Fin (n + 1) → ℝ) → ℂ}
        {vxx : Fin (n + 1) → Fin (n + 1) → ℝ × (Fin (n + 1) → ℝ) → ℂ},
        v = (fun z => u (timeMap (straightenGlob ψ V1 V' r τ t₀ y₀) z)) →
        vt = chainDTT ut ux (straightenGlob ψ V1 V' r τ t₀ y₀)
          (straightenGlobT ψ V1 V' r τ t₀ y₀) →
        vx = chainDXT ux (straightenGlob ψ V1 V' r τ t₀ y₀)
          (straightenGlobD ψ V1 V' r τ t₀ y₀) →
        vxx = chainDXXT ux uxx (straightenGlob ψ V1 V' r τ t₀ y₀)
          (straightenGlobD ψ V1 V' r τ t₀ y₀) →
      ∀ (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ), IsCh4Coeff κ (fun _ => A) →
      ∀ (a : ℝ × (Fin (n + 1) → ℝ) → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
        (b : Fin (n + 1) → ℝ × (Fin (n + 1) → ℝ) → ℝ) (cc : ℝ × (Fin (n + 1) → ℝ) → ℝ)
        {ε Kb : ℝ}, 0 ≤ ε → 0 ≤ Kb →
        (∀ᵐ z ∂(volume.restrict (neumannCyl 0 (T : WithBot ℝ))), ∀ i j, |A i j - a z i j| ≤ ε) →
        (∀ᵐ z ∂(volume.restrict (neumannCyl 0 (T : WithBot ℝ))), ∀ i, |b i z| ≤ Kb) →
        (∀ᵐ z ∂(volume.restrict (neumannCyl 0 (T : WithBot ℝ))), |cc z| ≤ Kb) →
        AEStronglyMeasurable (fun z => vt z + ∑ i, ∑ j, (a z i j : ℂ) * vxx i j z +
          ∑ i, (b i z : ℂ) * vx i z + (cc z : ℂ) * v z - (lam : ℂ) * v z)
          (volume.restrict (neumannCyl 0 (T : WithBot ℝ))) →
      ∀ {g gt : ℝ × (Fin (n + 1) → ℝ) → ℂ} {gx : Fin (n + 1) → ℝ × (Fin (n + 1) → ℝ) → ℂ},
        IsLiftClassG p (neumannCyl (0 : Fin (n + 1)) (T : WithBot ℝ)) g gt gx →
        IsW01pZero p (neumannCyl (0 : Fin (n + 1)) (T : WithBot ℝ)) (fun z =>
          vx 0 z + (m (z.1, WithLp.toLp 2 (Fin.tail z.2)) : ℂ) * v z - g z) →
      ∀ {Lu Cop E' Cf : ℝ≥0∞}, 1 ≤ Cf → ENNReal.ofReal B ≤ Cf →
        wNormLam p (neumannCyl 0 (T : WithBot ℝ)) lam v vt vx vxx ≤
          Cf * wNormLam p (neumannCyl 0 (T : WithBot ℝ)) lam
            (fun z => v z * robinMul ψg m η z)
            (fun z => vt z * robinMul ψg m η z + v z * dT (robinMul ψg m η) z)
            (fun i z => vx i z * robinMul ψg m η z + v z * dX (robinMul ψg m η) i z)
            (fun i j z => vxx i j z * robinMul ψg m η z + vx i z * dX (robinMul ψg m η) j z +
              (vx j z * dX (robinMul ψg m η) i z +
                v z * sliceDeriv (dX (robinMul ψg m η) i) j z)) →
        eLpNorm (fun z => vt z + ∑ i, ∑ j, (a z i j : ℂ) * vxx i j z +
          ∑ i, (b i z : ℂ) * vx i z + (cc z : ℂ) * v z - (lam : ℂ) * v z) p
          (volume.restrict (neumannCyl 0 (T : WithBot ℝ))) ≤ Cop * Lu + E' →
        Cf * N * (Cf * ENNReal.ofReal (((n + 1 : ℕ) : ℝ) ^ 2 * ε +
          ((n + 1 : ℕ) : ℝ) * Kb * (Real.sqrt lam)⁻¹ + Kb * lam⁻¹) +
          2 * ENNReal.ofReal (robinDeltaConst n κ * B * (Real.sqrt lam)⁻¹)) ≤ 2⁻¹ →
        wNormLam p (neumannCyl 0 (T : WithBot ℝ)) lam u ut ux uxx ≤
          2 * C * (Cf * N * Cf * (Cop * Lu + E' +
            ENNReal.ofReal ((n + 3) * B) *
              gNormH p (neumannCyl 0 (T : WithBot ℝ)) lam g gt gx)) := by
  obtain ⟨r, τ, hr0, hr3, hτ0, C, hC⟩ :=
    exists_straightenGlob_wNormLam_equiv_sob hV hV' hθ.le hH hL hψ hψc hψ0 hψ1 hc0 hc hp.le
      hp'.ne
  obtain ⟨N, hN⟩ := model_wNormLam_le (n := n) hκ hp hp'
  refine ⟨r, τ, hr0, hr3, hτ0, C, N, fun t₀ y₀ Km Lm Hm m hm hHm hLm ψg hψg hψgc hψg1 η hη R
    hηR hηk => ?_⟩
  have hm' := isBoundaryCoeff_comp_toLp hm hLm
  have hLm' : 0 ≤ Lm * Flatten.eucC n := mul_nonneg hLm (Flatten.eucC n).coe_nonneg
  obtain ⟨B₁, hB₁, hRG⟩ := exists_robin_gauge_neumann hm hθ hHm hLm hψg hψgc hψg1 hη hηR hηk
  obtain ⟨B₂, hB₂, hGB⟩ :=
    exists_extExpMul_gauge_bounds hm' hθ hHm hLm' hψg hψgc hψg1 hη hηR 0 hηk
  set B := max B₁ B₂ with hB_def
  have hB0 : 0 ≤ B := le_max_of_le_left hB₁
  have hB1 : B₁ ≤ B := le_max_left _ _
  have hB2 : B₂ ≤ B := le_max_right _ _
  refine ⟨B, hB0, fun T lam hlam u ut ux uxx hu v vt vx vxx ev evt evx evxx A hA a b cc ε Kb
    hε hKb hosc hb hcc hLmeas g gt gx hg hBdry Lu Cop E' Cf hCf1 hCfB hinv hop hsmall => ?_⟩
  have hκ0 := hκ.1
  have hκi : 0 ≤ κ⁻¹ := (inv_pos.2 hκ0).le
  have hs : 0 ≤ (Real.sqrt lam)⁻¹ := inv_nonneg.2 (Real.sqrt_nonneg _)
  have hlam0 : 0 < lam := zero_lt_one.trans_le hlam
  obtain ⟨hv, hback⟩ := hC t₀ y₀ T lam hlam hu
  rw [← ev, ← evt, ← evx, ← evxx] at hv hback
  obtain ⟨hVs, hgG, hVB, hGh⟩ := hRG hp.le hp'.ne T hlam hv hg hBdry
  have hmodel := hN A hA lam hlam T _ _ _ _ hVs _ _ _ hgG hVB
  have hfreeze := eLpNorm_frozenOp_le_wNormH hp.le A a b cc hε hKb hosc hb hcc hlam0 hv hLmeas
  have hWH := wNormH_le_wNormLam (lam := lam) hp.le v vt
    (fun i => (hv.2.2.1 i).aestronglyMeasurable) (fun i j => (hv.2.2.2.1 i j).aestronglyMeasurable)
  obtain ⟨-, hsymm, hell⟩ := hA
  have hAK : ∀ i j, |A i j| ≤ κ⁻¹ := abs_entry_le_of_ell hκ0 (hsymm 0) (hell 0)
  have hLV := (hGB hp.le (neumannCyl 0 (T : WithBot ℝ)) hlam (v := v) (vt := vt) (vx := vx)
    (vxx := vxx)).2 hκi A hAK
  set a₁ : ℝ := ((n + 1 : ℕ) : ℝ) with ha₁
  have ha₁0 : 0 ≤ a₁ := Nat.cast_nonneg _
  have hn3 : (0 : ℝ) ≤ n + 3 := by positivity
  have hc1 : B₂ + a₁ * a₁ * κ⁻¹ * B₂ + 2 * a₁ * κ⁻¹ * B₂ ≤ robinDeltaConst n κ * B := by
    unfold robinDeltaConst
    rw [← ha₁]
    have e : B₂ + a₁ * a₁ * κ⁻¹ * B₂ + 2 * a₁ * κ⁻¹ * B₂ =
        (1 + a₁ * a₁ * κ⁻¹ + 2 * a₁ * κ⁻¹) * B₂ := by ring
    rw [e]
    have hk : 0 ≤ 1 + a₁ * a₁ * κ⁻¹ + 2 * a₁ * κ⁻¹ := by positivity
    calc (1 + a₁ * a₁ * κ⁻¹ + 2 * a₁ * κ⁻¹) * B₂ ≤ (1 + a₁ * a₁ * κ⁻¹ + 2 * a₁ * κ⁻¹) * B :=
          mul_le_mul_of_nonneg_left hB2 hk
      _ ≤ (1 + a₁ * a₁ * κ⁻¹ + 2 * a₁ * κ⁻¹ + (n + 3)) * B := by nlinarith
  have hc2 : (n + 3) * B₁ ≤ robinDeltaConst n κ * B := by
    unfold robinDeltaConst
    rw [← ha₁]
    have hk : 0 ≤ 1 + a₁ * a₁ * κ⁻¹ + 2 * a₁ * κ⁻¹ := by positivity
    calc (n + 3) * B₁ ≤ (n + 3) * B := mul_le_mul_of_nonneg_left hB1 hn3
      _ ≤ (1 + a₁ * a₁ * κ⁻¹ + 2 * a₁ * κ⁻¹ + (n + 3)) * B := by nlinarith
  set δ := ENNReal.ofReal (robinDeltaConst n κ * B * (Real.sqrt lam)⁻¹) with hδ
  have hδ1 : ENNReal.ofReal ((B₂ + a₁ * a₁ * κ⁻¹ * B₂ + 2 * a₁ * κ⁻¹ * B₂) *
      (Real.sqrt lam)⁻¹) ≤ δ :=
    ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hc1 hs)
  have hδ2 : ENNReal.ofReal ((n + 3) * B₁) * ENNReal.ofReal (Real.sqrt lam)⁻¹ ≤ δ := by
    rw [← ENNReal.ofReal_mul (by positivity)]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hc2 hs)
  have hCfB2 : ENNReal.ofReal B₂ ≤ Cf := (ENNReal.ofReal_le_ofReal hB2).trans hCfB
  have mr : ∀ {x y : ℝ≥0∞} (w : ℝ≥0∞), x ≤ y → x * w ≤ y * w := fun w h => by gcongr
  have hLV' := hLV.trans (add_le_add (mr _ hCfB2) (mr _ hδ1))
  set G := gNormH p (neumannCyl 0 (T : WithBot ℝ)) lam g gt gx with hG
  have hGg : ENNReal.ofReal ((n + 3) * B₁) * G ≤ Cf * (ENNReal.ofReal ((n + 3) * B) * G) := by
    calc _ ≤ ENNReal.ofReal ((n + 3) * B) * G :=
          mr _ (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hB1 hn3))
      _ = 1 * _ := (one_mul _).symm
      _ ≤ _ := mr _ hCf1
  have hGh' := hGh.trans (add_le_add hGg (mr _ hδ2))
  refine gauge_piece_le hback hinv (by simpa using hmodel) hLV' hGh' ?_ (wNormLam_lt_top hv).ne
    hsmall
  refine hfreeze.trans ?_
  gcongr

end ReactionDiffusionLib.ParabolicOblique.Assembly

end

/-!
## The inverse gauge

Boundary piece of the bounded-domain assembly, Robin step. Let `f, g` be `C¹` functions on
`ℝ × ℝ^d` whose spatial derivatives have a.e. differentiable time slices, and let `f g = 1` on an
open set `U`. If `v` and its derivatives vanish off `U`, then the Leibniz derivatives of
`(v f) g` coincide a.e. with those of `v` (`ae_leibniz_leibniz_eq`), hence
`‖v‖_{W,λ} ≤ ((d + 1)² + 1) B_g ‖v f‖_{W,λ}` with `B_g` a bound of `g` and its derivatives
(`wNormLam_le_of_mul_eq_one`).

For the exponential gauge `f = η e^{x_0 E_ψ m}` the inverse multiplier is `g = η′ e^{−x_0 E_ψ m}`
(`extExpMul` with `−m`), and `f g = η η′` (`extExpMul_mul_extExpMul_neg`). With `η η′ = 1` on
`U` this gives the inverse-gauge bound `‖v‖_{W,λ} ≤ C ‖v f‖_{W,λ}` in the Leibniz form of
`isW12pSobolev_mul_extExpMul` (`exists_robin_inv_gauge_le`).

### References

* N. V. Krylov, *Lectures on Elliptic and Parabolic Equations in Sobolev Spaces*, GSM 96,
  §§8.3–8.5 (localisation, flattening, freezing and absorption; elliptic case).
-/

@[expose] public section

namespace ReactionDiffusionLib.ParabolicOblique.Assembly

open MeasureTheory Filter Topology Set Function ReactionDiffusionLib.Krylov
  ReactionDiffusionLib.ParabolicOblique.BoundaryStraightening
open scoped ENNReal NNReal

section Generic

variable {d : ℕ}

/-- The derivative of the time slice of a differentiable function. -/
theorem hasFDerivAt_timeSlice {g : ℝ × (Fin d → ℝ) → ℝ} {z : ℝ × (Fin d → ℝ)}
    (hg : DifferentiableAt ℝ g z) :
    HasFDerivAt (fun x => g (z.1, x))
      ((fderiv ℝ g z).comp (ContinuousLinearMap.inr ℝ ℝ (Fin d → ℝ))) z.2 :=
  hg.hasFDerivAt.comp z.2 (hasFDerivAt_prodMk_right z.1 z.2)

theorem comp_inr_single {g : ℝ × (Fin d → ℝ) → ℝ} (z : ℝ × (Fin d → ℝ)) (j : Fin d) :
    ((fderiv ℝ g z).comp (ContinuousLinearMap.inr ℝ ℝ (Fin d → ℝ))) (Pi.single j 1) =
      dX g j z := rfl

theorem dT_mul_eq {f g : ℝ × (Fin d → ℝ) → ℝ} {z : ℝ × (Fin d → ℝ)}
    (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) :
    dT (fun z => f z * g z) z = dT f z * g z + f z * dT g z := by
  rw [dT, show (fun z => f z * g z) = f * g from rfl, fderiv_mul hf hg]
  simp only [add_apply, smul_apply, smul_eq_mul, dT]
  ring

theorem dX_mul_eq {f g : ℝ × (Fin d → ℝ) → ℝ} {z : ℝ × (Fin d → ℝ)}
    (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) (i : Fin d) :
    dX (fun z => f z * g z) i z = dX f i z * g z + f z * dX g i z := by
  rw [dX, show (fun z => f z * g z) = f * g from rfl, fderiv_mul hf hg]
  simp only [add_apply, smul_apply, smul_eq_mul, dX]
  ring

/-- A function equal to `1` on an open set has zero derivative there. -/
theorem fderiv_eq_zero_of_eq_one {h : ℝ × (Fin d → ℝ) → ℝ} {U : Set (ℝ × (Fin d → ℝ))}
    (hU : IsOpen U) (hh : ∀ z ∈ U, h z = 1) {z : ℝ × (Fin d → ℝ)} (hz : z ∈ U) :
    fderiv ℝ h z = 0 := by
  have : h =ᶠ[𝓝 z] fun _ => 1 := by
    filter_upwards [hU.mem_nhds hz] with y hy using hh y hy
  rw [this.fderiv_eq]
  simp

/-- First-order identities on `{f g = 1}`. -/
theorem dT_mul_add_eq_zero {f g : ℝ × (Fin d → ℝ) → ℝ} (hf : Differentiable ℝ f)
    (hg : Differentiable ℝ g) {U : Set (ℝ × (Fin d → ℝ))} (hU : IsOpen U)
    (hfg : ∀ z ∈ U, f z * g z = 1) {z : ℝ × (Fin d → ℝ)} (hz : z ∈ U) :
    dT f z * g z + f z * dT g z = 0 := by
  rw [← dT_mul_eq (hf z) (hg z), dT, fderiv_eq_zero_of_eq_one hU hfg hz]
  rfl

theorem dX_mul_add_eq_zero {f g : ℝ × (Fin d → ℝ) → ℝ} (hf : Differentiable ℝ f)
    (hg : Differentiable ℝ g) {U : Set (ℝ × (Fin d → ℝ))} (hU : IsOpen U)
    (hfg : ∀ z ∈ U, f z * g z = 1) {z : ℝ × (Fin d → ℝ)} (hz : z ∈ U) (i : Fin d) :
    dX f i z * g z + f z * dX g i z = 0 := by
  rw [← dX_mul_eq (hf z) (hg z), dX, fderiv_eq_zero_of_eq_one hU hfg hz]
  rfl

/-- Second-order identity on `{f g = 1}`, at points where the slices of `D_i f`, `D_i g` are
differentiable. -/
theorem sliceDeriv_mul_add_eq_zero {f g : ℝ × (Fin d → ℝ) → ℝ} (hf : Differentiable ℝ f)
    (hg : Differentiable ℝ g) {U : Set (ℝ × (Fin d → ℝ))} (hU : IsOpen U)
    (hfg : ∀ z ∈ U, f z * g z = 1) {z : ℝ × (Fin d → ℝ)} (hz : z ∈ U) (i j : Fin d)
    (hfi : DifferentiableAt ℝ (fun x => dX f i (z.1, x)) z.2)
    (hgi : DifferentiableAt ℝ (fun x => dX g i (z.1, x)) z.2) :
    sliceDeriv (dX f i) j z * g z + dX f i z * dX g j z + dX f j z * dX g i z +
      f z * sliceDeriv (dX g i) j z = 0 := by
  set k : (Fin d → ℝ) → ℝ := fun x => dX f i (z.1, x) * g (z.1, x) + f (z.1, x) * dX g i (z.1, x)
  have hk0 : k =ᶠ[𝓝 z.2] fun _ => 0 := by
    have hopen : IsOpen ((fun x => (z.1, x)) ⁻¹' U) :=
      hU.preimage (continuous_const.prodMk continuous_id)
    filter_upwards [hopen.mem_nhds (show (z.1, z.2) ∈ U from hz)] with x hx
    exact dX_mul_add_eq_zero hf hg hU hfg hx i
  have hD1 : HasFDerivAt k (0 : (Fin d → ℝ) →L[ℝ] ℝ) z.2 :=
    (hasFDerivAt_const (0 : ℝ) z.2).congr_of_eventuallyEq hk0
  have hD2 := (hfi.hasFDerivAt.mul (hasFDerivAt_timeSlice (hg z))).add
    ((hasFDerivAt_timeSlice (hf z)).mul hgi.hasFDerivAt)
  have e := congrArg (fun A : (Fin d → ℝ) →L[ℝ] ℝ => A (Pi.single j 1)) (hD2.unique hD1)
  simp only [add_apply, smul_apply, smul_eq_mul,
    comp_inr_single, zero_apply] at e
  have e1 : sliceDeriv (dX f i) j z = fderiv ℝ (fun x => dX f i (z.1, x)) z.2 (Pi.single j 1) :=
    rfl
  have e2 : sliceDeriv (dX g i) j z = fderiv ℝ (fun x => dX g i (z.1, x)) z.2 (Pi.single j 1) :=
    rfl
  rw [e1, e2]
  linear_combination e

/-- **The double Leibniz tuple.** If `f g = 1` on an open set `U` and `v`, `vt`, `vx`, `vxx`
vanish off `U`, the Leibniz derivatives of `(v f) g` agree with those of `v` at every point
outside `U` and at every point of `U` where the slices of `D_i f`, `D_i g` are differentiable. -/
theorem leibniz_leibniz_eq {f g : ℝ × (Fin d → ℝ) → ℝ} (hf : Differentiable ℝ f)
    (hg : Differentiable ℝ g) {U : Set (ℝ × (Fin d → ℝ))} (hU : IsOpen U)
    (hfg : ∀ z ∈ U, f z * g z = 1) {v vt : ℝ × (Fin d → ℝ) → ℂ}
    {vx : Fin d → ℝ × (Fin d → ℝ) → ℂ} {vxx : Fin d → Fin d → ℝ × (Fin d → ℝ) → ℂ}
    (hv : ∀ z ∉ U, v z = 0 ∧ vt z = 0 ∧ (∀ i, vx i z = 0) ∧ ∀ i j, vxx i j z = 0)
    {z : ℝ × (Fin d → ℝ)}
    (hdiff : z ∈ U → ∀ i, DifferentiableAt ℝ (fun x => dX f i (z.1, x)) z.2 ∧
      DifferentiableAt ℝ (fun x => dX g i (z.1, x)) z.2) :
    v z * (f z : ℂ) * (g z : ℂ) = v z ∧
    (vt z * (f z : ℂ) + v z * (dT f z : ℂ)) * (g z : ℂ) + v z * (f z : ℂ) * (dT g z : ℂ) =
      vt z ∧
    (∀ i, (vx i z * (f z : ℂ) + v z * (dX f i z : ℂ)) * (g z : ℂ) +
      v z * (f z : ℂ) * (dX g i z : ℂ) = vx i z) ∧
    ∀ i j, (vxx i j z * (f z : ℂ) + vx i z * (dX f j z : ℂ) +
        (vx j z * (dX f i z : ℂ) + v z * (sliceDeriv (dX f i) j z : ℂ))) * (g z : ℂ) +
      (vx i z * (f z : ℂ) + v z * (dX f i z : ℂ)) * (dX g j z : ℂ) +
      (vx j z * (f z : ℂ) + v z * (dX f j z : ℂ)) * (dX g i z : ℂ) +
      v z * (f z : ℂ) * (sliceDeriv (dX g i) j z : ℂ) = vxx i j z := by
  by_cases hz : z ∈ U
  · have h0 : ((f z * g z : ℝ) : ℂ) = 1 := by rw [hfg z hz]; simp
    have hT : ((dT f z * g z + f z * dT g z : ℝ) : ℂ) = 0 := by
      rw [dT_mul_add_eq_zero hf hg hU hfg hz]; simp
    have hX : ∀ i, ((dX f i z * g z + f z * dX g i z : ℝ) : ℂ) = 0 := fun i => by
      rw [dX_mul_add_eq_zero hf hg hU hfg hz i]; simp
    have hXX : ∀ i j, ((sliceDeriv (dX f i) j z * g z + dX f i z * dX g j z +
        dX f j z * dX g i z + f z * sliceDeriv (dX g i) j z : ℝ) : ℂ) = 0 := fun i j => by
      rw [sliceDeriv_mul_add_eq_zero hf hg hU hfg hz i j (hdiff hz i).1 (hdiff hz i).2]; simp
    push_cast at h0 hT hX hXX
    refine ⟨by linear_combination v z * h0, by linear_combination vt z * h0 + v z * hT,
      fun i => by linear_combination vx i z * h0 + v z * hX i, fun i j => ?_⟩
    linear_combination vxx i j z * h0 + vx i z * hX j + vx j z * hX i + v z * hXX i j
  · obtain ⟨h1, h2, h3, h4⟩ := hv z hz
    refine ⟨by simp [h1], by simp [h1, h2], fun i => by simp [h1, h3 i], fun i j => ?_⟩
    simp [h1, h3 i, h3 j, h4 i j]

/-- **The inverse multiplier bound.** If `f g = 1` on an open set `U`, `v` and its derivatives
vanish off `U`, and `|g|, |g_t|, |D_i g|, |D_ij g| ≤ B`, then
`‖v‖_{W,λ} ≤ ((d + 1)² + 1) B ‖v f‖_{W,λ}` (Leibniz derivatives of `v f`). -/
theorem wNormLam_le_of_mul_eq_one {p : ℝ≥0∞} (hp : 1 ≤ p) {Ω : Set (ℝ × (Fin d → ℝ))}
    {lam B : ℝ} (hlam : 1 ≤ lam) (hB : 0 ≤ B) {f g : ℝ × (Fin d → ℝ) → ℝ}
    (hf : Differentiable ℝ f) (hg : Differentiable ℝ g) {U : Set (ℝ × (Fin d → ℝ))}
    (hU : IsOpen U) (hfg : ∀ z ∈ U, f z * g z = 1)
    (hfs : ∀ i, ∀ᵐ z ∂(volume : Measure (ℝ × (Fin d → ℝ))),
      DifferentiableAt ℝ (fun x => dX f i (z.1, x)) z.2)
    (hgs : ∀ i, ∀ᵐ z ∂(volume : Measure (ℝ × (Fin d → ℝ))),
      DifferentiableAt ℝ (fun x => dX g i (z.1, x)) z.2)
    (hgm : Measurable g) (hgt : Measurable (dT g)) (hgx : ∀ i, Measurable (dX g i))
    (hgxx : ∀ i j, Measurable (sliceDeriv (dX g i) j)) (bg : ∀ z, |g z| ≤ B)
    (bgt : ∀ z, |dT g z| ≤ B) (bgx : ∀ i z, |dX g i z| ≤ B)
    (bgxx : ∀ i j z, |sliceDeriv (dX g i) j z| ≤ B) {v vt : ℝ × (Fin d → ℝ) → ℂ}
    {vx : Fin d → ℝ × (Fin d → ℝ) → ℂ} {vxx : Fin d → Fin d → ℝ × (Fin d → ℝ) → ℂ}
    (hv : ∀ z ∉ U, v z = 0 ∧ vt z = 0 ∧ (∀ i, vx i z = 0) ∧ ∀ i j, vxx i j z = 0) :
    wNormLam p Ω lam v vt vx vxx ≤
      ENNReal.ofReal (((d + 1) ^ 2 + 1) * B) * wNormLam p Ω lam (fun z => v z * f z)
        (fun z => vt z * f z + v z * dT f z) (fun i z => vx i z * f z + v z * dX f i z)
        (fun i j z => vxx i j z * f z + vx i z * dX f j z +
          (vx j z * dX f i z + v z * sliceDeriv (dX f i) j z)) := by
  have hmul := wNormLam_mul_le_const hp (Ω := Ω) hlam hB
    (u := fun z => v z * f z) (ut := fun z => vt z * f z + v z * dT f z)
    (ux := fun i z => vx i z * f z + v z * dX f i z)
    (uxx := fun i j z => vxx i j z * f z + vx i z * dX f j z +
      (vx j z * dX f i z + v z * sliceDeriv (dX f i) j z)) hgm hgt hgx hgxx bg bgt bgx bgxx
  have hae : ∀ᵐ z ∂(volume : Measure (ℝ × (Fin d → ℝ))), ∀ i,
      DifferentiableAt ℝ (fun x => dX f i (z.1, x)) z.2 ∧
        DifferentiableAt ℝ (fun x => dX g i (z.1, x)) z.2 := by
    rw [ae_all_iff]
    exact fun i => (hfs i).and (hgs i)
  have hae' := ae_restrict_of_ae (s := Ω) hae
  have key := fun z (hz : ∀ i, DifferentiableAt ℝ (fun x => dX f i (z.1, x)) z.2 ∧
      DifferentiableAt ℝ (fun x => dX g i (z.1, x)) z.2) =>
    leibniz_leibniz_eq (z := z) hf hg hU hfg hv (fun _ => hz)
  have e0 : (fun z => v z * (f z : ℂ) * (g z : ℂ)) = v := funext fun z => by
    by_cases hz : z ∈ U
    · have h0 : ((f z * g z : ℝ) : ℂ) = 1 := by rw [hfg z hz]; simp
      push_cast at h0
      linear_combination v z * h0
    · simp [(hv z hz).1]
  have hcongr := wNormLam_congr_ae (p := p) (Ω := Ω) (lam := lam)
    (u := fun z => v z * (f z : ℂ) * (g z : ℂ))
    (ut := fun z => (vt z * (f z : ℂ) + v z * (dT f z : ℂ)) * (g z : ℂ) +
      v z * (f z : ℂ) * (dT g z : ℂ)) (ut' := vt)
    (ux := fun i z => (vx i z * (f z : ℂ) + v z * (dX f i z : ℂ)) * (g z : ℂ) +
      v z * (f z : ℂ) * (dX g i z : ℂ)) (ux' := vx)
    (uxx := fun i j z => (vxx i j z * (f z : ℂ) + vx i z * (dX f j z : ℂ) +
        (vx j z * (dX f i z : ℂ) + v z * (sliceDeriv (dX f i) j z : ℂ))) * (g z : ℂ) +
      (vx i z * (f z : ℂ) + v z * (dX f i z : ℂ)) * (dX g j z : ℂ) +
      (vx j z * (f z : ℂ) + v z * (dX f j z : ℂ)) * (dX g i z : ℂ) +
      v z * (f z : ℂ) * (sliceDeriv (dX g i) j z : ℂ)) (uxx' := vxx)
    ⟨hae'.mono fun z hz => (key z hz).2.1,
      fun i => hae'.mono fun z hz => (key z hz).2.2.1 i,
      fun i j => hae'.mono fun z hz => (key z hz).2.2.2 i j⟩
  rw [e0] at hcongr hmul
  rw [← hcongr]
  exact hmul

end Generic

section Exponential

variable {n : ℕ} {θ K L H : ℝ}

theorem isBoundaryCoeff_neg {E : Type*} [NormedAddCommGroup E] {m : ℝ × E → ℝ}
    (hm : IsBoundaryCoeff θ K L H m) : IsBoundaryCoeff θ K L H fun q => -m q where
  abs_le q := by rw [abs_neg]; exact hm.abs_le q
  lip t y y' := by rw [← abs_neg]; convert hm.lip t y y' using 2; ring
  hol t t' y := by rw [← abs_neg]; convert hm.hol t t' y using 2; ring

theorem extProd_neg {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasureSpace E]
    (ψ m : ℝ × E → ℝ) (w : ℝ × ℝ × E) :
    extProd ψ (fun q => -m q) w = -extProd ψ m w := by
  simp only [extProd, scaleMollify, neg_mul, integral_neg, mul_neg]

/-- `f g = η η′` for the gauge `f = η e^{F}` and the inverse gauge `g = η′ e^{−F}`. -/
theorem extExpMul_mul_extExpMul_neg (ψ m : ℝ × (Fin n → ℝ) → ℝ)
    (η η' : ℝ × (Fin (n + 1) → ℝ) → ℝ) (k : Fin (n + 1)) (z : ℝ × (Fin (n + 1) → ℝ)) :
    extExpMul ψ m η k z * extExpMul ψ (fun q => -m q) η' k z = η z * η' z := by
  simp only [extExpMul, extProd_neg, Real.exp_neg]
  have := Real.exp_pos (extProd ψ m (splitMap k z))
  field_simp

/-- The spatial derivatives of the gauge have a.e. differentiable time slices. -/
theorem ae_differentiableAt_slice_dX_extExpMul {m ψ : ℝ × (Fin n → ℝ) → ℝ}
    (hm : IsBoundaryCoeff θ K L H m) (hθ : 1 / 2 < θ)
    (hH : 0 ≤ H) (hL : 0 ≤ L) (hψ : ContDiff ℝ 2 ψ) (hψc : HasCompactSupport ψ)
    (hψ1 : ∫ q, ψ q = 1) {η : ℝ × (Fin (n + 1) → ℝ) → ℝ} (hη : ContDiff ℝ 2 η) {R : ℝ}
    (hηR : ∀ z, R < ‖z‖ → η z = 0) (k : Fin (n + 1)) (hηk : ∀ z, 1 ≤ |z.2 k| → η z = 0)
    (i : Fin (n + 1)) :
    ∀ᵐ z ∂(volume : Measure (ℝ × (Fin (n + 1) → ℝ))),
      DifferentiableAt ℝ (fun x => dX (extExpMul ψ m η k) i (z.1, x)) z.2 := by
  have hψ1' : ContDiff ℝ 1 ψ := hψ.of_le (by norm_num)
  have hf : ContDiff ℝ 1 (extExpMul ψ m η k) :=
    (hη.of_le (by norm_num)).mul (Real.contDiff_exp.comp
      ((contDiff_extProd hm hθ hH hL hψ1' hψc hψ1).comp (splitMap k).contDiff))
  obtain ⟨Lf, -, hlip⟩ := exists_lip_dX_extExpMul hm hθ hH hL hψ hψc hψ1 hη hηR k hηk
  exact ae_differentiableAt_slice ((hf.continuous_fderiv one_ne_zero).clm_apply
    continuous_const) (hlip i)

theorem differentiable_extExpMul {m ψ : ℝ × (Fin n → ℝ) → ℝ}
    (hm : IsBoundaryCoeff θ K L H m) (hθ : 1 / 2 < θ)
    (hH : 0 ≤ H) (hL : 0 ≤ L) (hψ : ContDiff ℝ 2 ψ) (hψc : HasCompactSupport ψ)
    (hψ1 : ∫ q, ψ q = 1) {η : ℝ × (Fin (n + 1) → ℝ) → ℝ} (hη : ContDiff ℝ 2 η)
    (k : Fin (n + 1)) : Differentiable ℝ (extExpMul ψ m η k) :=
  ((hη.of_le (by norm_num)).mul (Real.contDiff_exp.comp
    ((contDiff_extProd hm hθ hH hL (hψ.of_le (by norm_num)) hψc hψ1).comp
      (splitMap k).contDiff))).differentiable one_ne_zero

/-- **The inverse gauge for the Robin multiplier.** For a boundary coefficient `m` on `ℝ × E`
(`θ > ½`) and `C²` cut-offs `η`, `η′` of compact support vanishing on `{|x_0| ≥ 1}`, there is
`B ≥ 0` such that, whenever `η η′ = 1` on an open set `U` and `v`, `vt`, `vx`, `vxx` vanish off
`U`, `‖v‖_{W,λ} ≤ ((n + 2)² + 1) B ‖v f‖_{W,λ}` for `f = robinMul ψ m η` with the Leibniz
derivatives of `isW12pSobolev_mul_extExpMul`. `B` is the bound of `η′ e^{−x_0 E_ψ m}` and its
derivatives (`exists_bounds_extExpMul` with `−m`). -/
theorem exists_robin_inv_gauge_le {m : ℝ × EuclideanSpace ℝ (Fin n) → ℝ}
    (hm : IsBoundaryCoeff θ K L H m) (hθ : 1 / 2 < θ) (hH : 0 ≤ H) (hL : 0 ≤ L)
    {ψ : ℝ × (Fin n → ℝ) → ℝ} (hψ : ContDiff ℝ 2 ψ) (hψc : HasCompactSupport ψ)
    (hψ1 : ∫ q, ψ q = 1) {η η' : ℝ × (Fin (n + 1) → ℝ) → ℝ} (hη : ContDiff ℝ 2 η) {R : ℝ}
    (hηR : ∀ z, R < ‖z‖ → η z = 0) (hηk : ∀ z, 1 ≤ |z.2 0| → η z = 0)
    (hη' : ContDiff ℝ 2 η') {R' : ℝ} (hη'R : ∀ z, R' < ‖z‖ → η' z = 0)
    (hη'k : ∀ z, 1 ≤ |z.2 0| → η' z = 0) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ {p : ℝ≥0∞}, 1 ≤ p → ∀ (Ω : Set (ℝ × (Fin (n + 1) → ℝ))) {lam : ℝ},
      1 ≤ lam → ∀ {U : Set (ℝ × (Fin (n + 1) → ℝ))}, IsOpen U →
      (∀ z ∈ U, η z * η' z = 1) →
      ∀ {v vt : ℝ × (Fin (n + 1) → ℝ) → ℂ} {vx : Fin (n + 1) → ℝ × (Fin (n + 1) → ℝ) → ℂ}
        {vxx : Fin (n + 1) → Fin (n + 1) → ℝ × (Fin (n + 1) → ℝ) → ℂ},
      (∀ z ∉ U, v z = 0 ∧ vt z = 0 ∧ (∀ i, vx i z = 0) ∧ ∀ i j, vxx i j z = 0) →
      wNormLam p Ω lam v vt vx vxx ≤
        ENNReal.ofReal (((n + 1 + 1) ^ 2 + 1) * B) * wNormLam p Ω lam
          (fun z => v z * robinMul ψ m η z)
          (fun z => vt z * robinMul ψ m η z + v z * dT (robinMul ψ m η) z)
          (fun i z => vx i z * robinMul ψ m η z + v z * dX (robinMul ψ m η) i z)
          (fun i j z => vxx i j z * robinMul ψ m η z + vx i z * dX (robinMul ψ m η) j z +
            (vx j z * dX (robinMul ψ m η) i z +
              v z * sliceDeriv (dX (robinMul ψ m η) i) j z)) := by
  have hm' := isBoundaryCoeff_comp_toLp hm hL
  have hL' : 0 ≤ L * Flatten.eucC n := mul_nonneg hL (Flatten.eucC n).coe_nonneg
  have hmn := isBoundaryCoeff_neg hm'
  obtain ⟨B, hB, hgm, hgt, hgx, hgxx, bg, bgt, bgx, bgxx⟩ :=
    exists_bounds_extExpMul hmn hθ hH hL' hψ hψc hψ1 hη' hη'R 0 hη'k
  refine ⟨B, hB, fun {p} hp Ω lam hlam U hU hηη v vt vx vxx hv => ?_⟩
  have h := wNormLam_le_of_mul_eq_one hp (Ω := Ω) hlam hB
    (differentiable_extExpMul hm' hθ hH hL' hψ hψc hψ1 hη 0)
    (differentiable_extExpMul hmn hθ hH hL' hψ hψc hψ1 hη' 0) hU
    (fun z hz => by rw [extExpMul_mul_extExpMul_neg, hηη z hz])
    (fun i => ae_differentiableAt_slice_dX_extExpMul hm' hθ hH hL' hψ hψc hψ1 hη hηR 0 hηk i)
    (fun i => ae_differentiableAt_slice_dX_extExpMul hmn hθ hH hL' hψ hψc hψ1 hη' hη'R 0
      hη'k i) hgm hgt hgx hgxx bg bgt bgx bgxx hv
  push_cast at h ⊢
  exact h

end Exponential

end ReactionDiffusionLib.ParabolicOblique.Assembly

end

/-!
## The Robin boundary piece with a gauge bound uniform in the base point

Boundary piece of the bounded-domain assembly, Robin step. `exists_robin_piece_le` obtains the
bound `B` of the gauge `f = η e^{x_0 E_ψ m}` existentially after `m` and `η`. Here the same
estimate is proved for any `B` bounding `f`, its derivatives and `h = (D_0 η) e^{x_0 E_ψ m}`
(`IsRobinGaugeBound`, `robin_piece_le_of_bound`), and such a `B` is produced as
`B = C₀ (B₀ + B_T + B₁ + L₀ + L₁ + B₂)` with `C₀` depending only on `θ, K_m, L_m, H_m, ψ`
and `B₀, …, B₂` the `C²`-type bounds of the cut-off `η` (`exists_isRobinGaugeBound_unif`).
Hence `B` is the same for all base points, all boundary coefficients of the class
`M_θ(K_m, L_m, H_m)` and all translates of a fixed cut-off. The inverse gauge
(`robin_inv_gauge_le_of_bound`) and the Robin gauge on `{t > T, x_0 > 0}` for every
`T ∈ ℝ ∪ {−∞}` (`lemmaR_boundary_neumannCyl_all`, `robin_gauge_neumann_of_bound`) are stated
with the same kind of bound.

### References

* N. V. Krylov, *Lectures on Elliptic and Parabolic Equations in Sobolev Spaces*, GSM 96,
  §§8.3–8.5 (localisation, flattening, freezing and absorption; elliptic case).
-/

@[expose] public section

namespace ReactionDiffusionLib.ParabolicOblique.Assembly

open MeasureTheory Filter Topology Set Function ReactionDiffusionLib.Krylov
  ReactionDiffusionLib.ParabolicOblique.ChangeOfVariables
  ReactionDiffusionLib.ParabolicOblique.BoundaryStraightening
  ReactionDiffusionLib.ParabolicOblique.HalfSpaceNeumann
open scoped ENNReal NNReal

variable {n : ℕ}

/-- `B` bounds the Robin gauge `f = robinMul ψ m η`, its derivatives `∂_t f`, `D_i f`,
`D_j D_i f` (all measurable), and `h = (D_0 η) e^{x_0 E_ψ m}` with `∂_t h`, `D_i h`. -/
structure IsRobinGaugeBound (ψ : ℝ × (Fin n → ℝ) → ℝ) (m : ℝ × EuclideanSpace ℝ (Fin n) → ℝ)
    (η : ℝ × (Fin (n + 1) → ℝ) → ℝ) (B : ℝ) : Prop where
  nonneg : 0 ≤ B
  meas : Measurable (robinMul ψ m η)
  measT : Measurable (dT (robinMul ψ m η))
  measX : ∀ i, Measurable (dX (robinMul ψ m η) i)
  measXX : ∀ i j, Measurable (sliceDeriv (dX (robinMul ψ m η) i) j)
  abs_le : ∀ z, |robinMul ψ m η z| ≤ B
  absT_le : ∀ z, |dT (robinMul ψ m η) z| ≤ B
  absX_le : ∀ i z, |dX (robinMul ψ m η) i z| ≤ B
  absXX_le : ∀ i j z, |sliceDeriv (dX (robinMul ψ m η) i) j z| ≤ B
  h_abs_le : ∀ z, |robinMul ψ m (dX η 0) z| ≤ B
  h_absT_le : ∀ z, |dT (robinMul ψ m (dX η 0)) z| ≤ B
  h_absX_le : ∀ i z, |dX (robinMul ψ m (dX η 0)) i z| ≤ B

/-- **A gauge bound uniform in the coefficient and the cut-off.** `C₀` depends only on
`θ, K_m, L_m, H_m, ψ`; the bound is linear in the bounds of `η`, `∂_t η`, `D η`, the Lipschitz
constants of `η`, `D η` in `x`, and the bounds of `∂_t D_0 η`, `D D_0 η`. -/
theorem exists_isRobinGaugeBound_unif {θ Km Lm Hm : ℝ} (hθ : 1 / 2 < θ) (hKm : 0 ≤ Km)
    (hHm : 0 ≤ Hm) (hLm : 0 ≤ Lm) {ψ : ℝ × (Fin n → ℝ) → ℝ} (hψ : ContDiff ℝ 2 ψ)
    (hψc : HasCompactSupport ψ) (hψ1 : ∫ q, ψ q = 1) :
    ∃ C₀ : ℝ, 0 ≤ C₀ ∧ ∀ {m : ℝ × EuclideanSpace ℝ (Fin n) → ℝ},
      IsBoundaryCoeff θ Km Lm Hm m → ∀ {η : ℝ × (Fin (n + 1) → ℝ) → ℝ}, ContDiff ℝ 2 η →
      (∀ z, 1 ≤ |z.2 0| → η z = 0) →
      ∀ {B₀ B_T B₁ L₀ L₁ B₂ : ℝ}, 0 ≤ L₀ → 0 ≤ L₁ → (∀ z, |η z| ≤ B₀) →
      (∀ z, |dT η z| ≤ B_T) → (∀ i z, |dX η i z| ≤ B₁) →
      (∀ t (x y : Fin (n + 1) → ℝ), |η (t, x) - η (t, y)| ≤ L₀ * dist x y) →
      (∀ i t (x y : Fin (n + 1) → ℝ), |dX η i (t, x) - dX η i (t, y)| ≤ L₁ * dist x y) →
      (∀ z, |dT (dX η 0) z| ≤ B₂) → (∀ i z, |dX (dX η 0) i z| ≤ B₂) →
      IsRobinGaugeBound ψ m η (C₀ * (B₀ + B_T + B₁ + L₀ + L₁ + B₂)) := by
  have hLm' : 0 ≤ Lm * Flatten.eucC n := mul_nonneg hLm (Flatten.eucC n).coe_nonneg
  obtain ⟨C₁, hC₁, hf⟩ := exists_bounds_extExpMul_unif hθ hKm hHm hLm' hψ hψc hψ1 0
  obtain ⟨C₂, hC₂, hh⟩ := exists_extExpMul_bounds_unif hθ hKm hHm hLm' hψ hψc hψ1 0
  refine ⟨C₁ + C₂, add_nonneg hC₁ hC₂, fun {m} hm {η} hη hηk {B₀ B_T B₁ L₀ L₁ B₂} hL₀ hL₁
    hηB hηT hηX hηL hDL hD2T hD2X => ?_⟩
  have hm' := isBoundaryCoeff_comp_toLp hm hLm
  have hB₀ : 0 ≤ B₀ := (abs_nonneg _).trans (hηB 0)
  have hBT : 0 ≤ B_T := (abs_nonneg _).trans (hηT 0)
  have hB₁ : 0 ≤ B₁ := (abs_nonneg _).trans (hηX 0 0)
  have hB₂ : 0 ≤ B₂ := (abs_nonneg _).trans (hD2T 0)
  obtain ⟨-, fm, fT, fX, fXX, f0, fT0, fX0, fXX0⟩ :=
    hf hm' (hη.of_le (by norm_num)) hηk hL₀ hL₁ hηB hηT hηX hηL hDL
  have hopen : IsOpen {z : ℝ × (Fin (n + 1) → ℝ) | 1 < |z.2 0|} :=
    isOpen_lt continuous_const (continuous_abs.comp ((continuous_apply 0).comp continuous_snd))
  have hDη : ContDiff ℝ 1 (dX η 0) :=
    (hη.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const
  obtain ⟨h0, hT, hX, -⟩ := hh hm' hDη
    (fun z hz => dX_eq_zero_of_open hopen (fun y hy => hηk y hy.le) 0 hz)
    (B₀ := B₁) (B_T := B₂) (B₁ := B₂) le_rfl le_rfl (fun z => hηX 0 z) hD2T hD2X
  set S := B₀ + B_T + B₁ + L₀ + L₁ + B₂
  have hS : 0 ≤ S := by positivity
  have k1 : C₁ * (B₀ + B_T + B₁ + L₀ + L₁) ≤ (C₁ + C₂) * S := by
    have : B₀ + B_T + B₁ + L₀ + L₁ ≤ S := by simp only [S]; linarith
    nlinarith
  have k2 : ∀ {a : ℝ}, 0 ≤ a → a ≤ S → C₂ * a ≤ (C₁ + C₂) * S := fun ha h => by nlinarith
  exact
    { nonneg := by positivity
      meas := fm
      measT := fT
      measX := fX
      measXX := fXX
      abs_le := fun z => (f0 z).trans k1
      absT_le := fun z => (fT0 z).trans k1
      absX_le := fun i z => (fX0 i z).trans k1
      absXX_le := fun i j z => (fXX0 i j z).trans k1
      h_abs_le := fun z => (h0 z).trans (k2 hB₁ (by simp only [S]; linarith))
      h_absT_le := fun z => (hT z).trans (k2 (by positivity) (by simp only [S]; linarith))
      h_absX_le := fun i z => (hX i z).trans (k2 (by positivity) (by simp only [S]; linarith)) }

/-- **The inverse gauge for a given bound** (`exists_robin_inv_gauge_le` with the bound `B` of
the inverse multiplier `η′ e^{−x_0 E_ψ m}` an input): if `η η′ = 1` on an open `U` and `v` with
its derivatives vanishes off `U`, then `‖v‖_{W,λ} ≤ ((n + 2)² + 1) B ‖v f‖_{W,λ}`. -/
theorem robin_inv_gauge_le_of_bound {θ K L H : ℝ} {m : ℝ × EuclideanSpace ℝ (Fin n) → ℝ}
    (hm : IsBoundaryCoeff θ K L H m) (hθ : 1 / 2 < θ) (hH : 0 ≤ H) (hL : 0 ≤ L)
    {ψ : ℝ × (Fin n → ℝ) → ℝ} (hψ : ContDiff ℝ 2 ψ) (hψc : HasCompactSupport ψ)
    (hψ1 : ∫ q, ψ q = 1) {η η' : ℝ × (Fin (n + 1) → ℝ) → ℝ} (hη : ContDiff ℝ 2 η) {R : ℝ}
    (hηR : ∀ z, R < ‖z‖ → η z = 0) (hηk : ∀ z, 1 ≤ |z.2 0| → η z = 0)
    (hη' : ContDiff ℝ 2 η') {R' : ℝ} (hη'R : ∀ z, R' < ‖z‖ → η' z = 0)
    (hη'k : ∀ z, 1 ≤ |z.2 0| → η' z = 0) {B : ℝ}
    (hBd : IsRobinGaugeBound ψ (fun q => -m q) η' B) {p : ℝ≥0∞} (hp : 1 ≤ p)
    (Ω : Set (ℝ × (Fin (n + 1) → ℝ))) {lam : ℝ} (hlam : 1 ≤ lam)
    {U : Set (ℝ × (Fin (n + 1) → ℝ))} (hU : IsOpen U) (hηη : ∀ z ∈ U, η z * η' z = 1)
    {v vt : ℝ × (Fin (n + 1) → ℝ) → ℂ} {vx : Fin (n + 1) → ℝ × (Fin (n + 1) → ℝ) → ℂ}
    {vxx : Fin (n + 1) → Fin (n + 1) → ℝ × (Fin (n + 1) → ℝ) → ℂ}
    (hv : ∀ z ∉ U, v z = 0 ∧ vt z = 0 ∧ (∀ i, vx i z = 0) ∧ ∀ i j, vxx i j z = 0) :
    wNormLam p Ω lam v vt vx vxx ≤
      ENNReal.ofReal (((n + 1 + 1) ^ 2 + 1) * B) * wNormLam p Ω lam
        (fun z => v z * robinMul ψ m η z)
        (fun z => vt z * robinMul ψ m η z + v z * dT (robinMul ψ m η) z)
        (fun i z => vx i z * robinMul ψ m η z + v z * dX (robinMul ψ m η) i z)
        (fun i j z => vxx i j z * robinMul ψ m η z + vx i z * dX (robinMul ψ m η) j z +
          (vx j z * dX (robinMul ψ m η) i z +
            v z * sliceDeriv (dX (robinMul ψ m η) i) j z)) := by
  have hm' := isBoundaryCoeff_comp_toLp hm hL
  have hL' : 0 ≤ L * Flatten.eucC n := mul_nonneg hL (Flatten.eucC n).coe_nonneg
  have hmn := isBoundaryCoeff_neg hm'
  have h := wNormLam_le_of_mul_eq_one hp (Ω := Ω) hlam hBd.nonneg
    (g := robinMul ψ (fun q => -m q) η')
    (differentiable_extExpMul hm' hθ hH hL' hψ hψc hψ1 hη 0)
    (differentiable_extExpMul hmn hθ hH hL' hψ hψc hψ1 hη' 0) hU
    (fun z hz => (extExpMul_mul_extExpMul_neg ψ _ η η' 0 z).trans (hηη z hz))
    (fun i => ae_differentiableAt_slice_dX_extExpMul hm' hθ hH hL' hψ hψc hψ1 hη hηR 0 hηk i)
    (fun i => ae_differentiableAt_slice_dX_extExpMul hmn hθ hH hL' hψ hψc hψ1 hη' hη'R 0
      hη'k i) hBd.meas hBd.measT hBd.measX hBd.measXX hBd.abs_le hBd.absT_le hBd.absX_le
    hBd.absXX_le hv
  push_cast at h ⊢
  exact h

/-- **Lemma R on `{t > T, x_k > 0}` for every `T ∈ ℝ ∪ {−∞}`**: `lemmaR_boundary_neumannCyl`
for `T ∈ ℝ`, `lemmaR_boundary` on the half-cylinder for `T = ⊥`. -/
theorem lemmaR_boundary_neumannCyl_all {θ K L H : ℝ} {m ψ : ℝ × (Fin n → ℝ) → ℝ}
    (hm : IsBoundaryCoeff θ K L H m) (hθ : 1 / 2 < θ) (hH : 0 ≤ H)
    (hL : 0 ≤ L) (hψ : ContDiff ℝ 2 ψ) (hψc : HasCompactSupport ψ) (hψ1 : ∫ q, ψ q = 1)
    {η : ℝ × (Fin (n + 1) → ℝ) → ℝ} (hη : ContDiff ℝ 2 η) {R : ℝ}
    (hηR : ∀ z, R < ‖z‖ → η z = 0) (k : Fin (n + 1)) (T : WithBot ℝ)
    (hηk : ∀ z, 1 ≤ |z.2 k| → η z = 0) {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hpt : p ≠ ∞)
    {w wt : ℝ × (Fin (n + 1) → ℝ) → ℂ} {wx : Fin (n + 1) → ℝ × (Fin (n + 1) → ℝ) → ℂ}
    {wxx : Fin (n + 1) → Fin (n + 1) → ℝ × (Fin (n + 1) → ℝ) → ℂ}
    (hw : IsW12pSobolev p (neumannCyl k T) w wt wx wxx) {g : ℝ × (Fin (n + 1) → ℝ) → ℂ}
    (hB : IsW01pZero p (neumannCyl k T) fun z =>
      wx k z + (m (z.1, fun j => z.2 (k.succAbove j)) : ℂ) * w z - g z) :
    IsW01pZero p (neumannCyl k T) fun z =>
      (wx k z * extExpMul ψ m η k z + w z * dX (extExpMul ψ m η k) k z) -
        (extExpMul ψ m η k z : ℂ) * g z -
        ((dX η k z * Real.exp (extProd ψ m (splitMap k z)) : ℝ) : ℂ) * w z := by
  induction T using WithBot.recBotCoe with
  | bot =>
    rw [HalfSpaceOblique.neumannCyl_bot] at hw hB ⊢
    exact lemmaR_boundary hm hθ hH hL hψ hψc hψ1 hη hηR k hηk hp1 hpt hw hB
  | coe T => exact lemmaR_boundary_neumannCyl hm hθ hH hL hψ hψc hψ1 hη hηR k T hηk hp1 hpt hw hB

/-- The Robin gauge with data in `G` (`exists_robin_gauge_neumann`) for a given bound `B`, for
every `T ∈ ℝ ∪ {−∞}`. -/
theorem robin_gauge_neumann_of_bound {θ K L H : ℝ} {m : ℝ × EuclideanSpace ℝ (Fin n) → ℝ}
    (hm : IsBoundaryCoeff θ K L H m) (hθ : 1 / 2 < θ) (hH : 0 ≤ H) (hL : 0 ≤ L)
    {ψ : ℝ × (Fin n → ℝ) → ℝ} (hψ : ContDiff ℝ 2 ψ) (hψc : HasCompactSupport ψ)
    (hψ1 : ∫ q, ψ q = 1) {η : ℝ × (Fin (n + 1) → ℝ) → ℝ} (hη : ContDiff ℝ 2 η) {R : ℝ}
    (hηR : ∀ z, R < ‖z‖ → η z = 0) (hηk : ∀ z, 1 ≤ |z.2 0| → η z = 0) {B : ℝ}
    (hBd : IsRobinGaugeBound ψ m η B) {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp : p ≠ ∞) (T : WithBot ℝ)
    {lam : ℝ} (hlam : 1 ≤ lam)
    {v vt : ℝ × (Fin (n + 1) → ℝ) → ℂ} {vx : Fin (n + 1) → ℝ × (Fin (n + 1) → ℝ) → ℂ}
    {vxx : Fin (n + 1) → Fin (n + 1) → ℝ × (Fin (n + 1) → ℝ) → ℂ}
    (hv : IsW12pSobolev p (neumannCyl 0 (T : WithBot ℝ)) v vt vx vxx)
    {g gt : ℝ × (Fin (n + 1) → ℝ) → ℂ} {gx : Fin (n + 1) → ℝ × (Fin (n + 1) → ℝ) → ℂ}
    (hg : IsLiftClassG p (neumannCyl (0 : Fin (n + 1)) (T : WithBot ℝ)) g gt gx)
    (hB : IsW01pZero p (neumannCyl (0 : Fin (n + 1)) (T : WithBot ℝ)) (fun z =>
        vx 0 z + (m (z.1, WithLp.toLp 2 (Fin.tail z.2)) : ℂ) * v z - g z)) :
    let f := robinMul ψ m η
    let h := robinMul ψ m (dX η 0)
    IsLiftClassG p (neumannCyl (0 : Fin (n + 1)) (T : WithBot ℝ))
        (fun z => (f z : ℂ) * g z + (h z : ℂ) * v z)
        (fun z => ((dT f z : ℂ) * g z + (f z : ℂ) * gt z) +
          ((dT h z : ℂ) * v z + (h z : ℂ) * vt z))
        (fun i z => ((dX f i z : ℂ) * g z + (f z : ℂ) * gx i z) +
          ((dX h i z : ℂ) * v z + (h z : ℂ) * vx i z)) ∧
      IsW01pZero p (neumannCyl (0 : Fin (n + 1)) (T : WithBot ℝ)) (fun z =>
        (vx 0 z * f z + v z * dX f 0 z) - ((f z : ℂ) * g z + (h z : ℂ) * v z)) ∧
      gNormH p (neumannCyl 0 (T : WithBot ℝ)) lam
        (fun z => (f z : ℂ) * g z + (h z : ℂ) * v z)
        (fun z => ((dT f z : ℂ) * g z + (f z : ℂ) * gt z) +
          ((dT h z : ℂ) * v z + (h z : ℂ) * vt z))
        (fun i z => ((dX f i z : ℂ) * g z + (f z : ℂ) * gx i z) +
          ((dX h i z : ℂ) * v z + (h z : ℂ) * vx i z)) ≤
        ENNReal.ofReal ((n + 3) * B) * gNormH p (neumannCyl 0 (T : WithBot ℝ)) lam g gt gx +
          ENNReal.ofReal ((n + 3) * B) * ENNReal.ofReal (Real.sqrt lam)⁻¹ *
            wNormLam p (neumannCyl 0 (T : WithBot ℝ)) lam v vt vx vxx := by
  intro f h
  set m' : ℝ × (Fin n → ℝ) → ℝ := fun q => m (q.1, WithLp.toLp 2 q.2) with hm'_def
  have hm' := isBoundaryCoeff_comp_toLp hm hL
  have hL' : 0 ≤ L * Flatten.eucC n := mul_nonneg hL (Flatten.eucC n).coe_nonneg
  have hψ1' : ContDiff ℝ 1 ψ := hψ.of_le (by norm_num)
  have hη1 : ContDiff ℝ 1 η := hη.of_le (by norm_num)
  have hFc : ContDiff ℝ 1 fun z => extProd ψ m' (splitMap 0 z) :=
    (contDiff_extProd hm' hθ hH hL' hψ1' hψc hψ1).comp (splitMap 0).contDiff
  have hE : ContDiff ℝ 1 fun z => Real.exp (extProd ψ m' (splitMap 0 z)) :=
    Real.contDiff_exp.comp hFc
  have hf : ContDiff ℝ 1 f := hη1.mul hE
  have hDηc : ContDiff ℝ 1 (dX η 0) :=
    (hη.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const
  have hh : ContDiff ℝ 1 h := hDηc.mul hE
  have hR := lemmaR_boundary_neumannCyl_all hm' hθ hH hL' hψ hψc hψ1 hη hηR 0 T hηk hp1 hp hv
    (g := g) (by
      refine hB.congr_ae (Eventually.of_forall fun z => ?_)
      simp only [toLp_succAbove_zero])
  have hGD := gaugeData_isLiftClassG_le_neumannCyl hp1 hp (k := 0) (T : WithBot ℝ) hlam hg hv
    hf hh (B := B) hBd.abs_le hBd.absT_le hBd.absX_le hBd.h_abs_le hBd.h_absT_le
    hBd.h_absX_le
  refine ⟨hGD.1, ?_, ?_⟩
  · refine hR.congr_ae (Eventually.of_forall fun z => ?_)
    simp only [f, h, robinMul, extExpMul]
    push_cast
    ring
  · refine hGD.2.trans_eq ?_
    have e : ((n + 1 : ℕ) : ℝ) + 2 = (n : ℝ) + 3 := by push_cast; ring
    rw [e]

/-- **The boundary piece with a Robin condition for a given gauge bound** (`T ∈ ℝ`): as
`exists_robin_piece_le`, with the gauge bound `B` an input (`IsRobinGaugeBound`) instead of being
chosen after `m` and `η`. With `exists_isRobinGaugeBound_unif`, `B`, hence `C_f`, is uniform in the
base point. -/
theorem robin_piece_le_of_bound {ψ V1 : ℝ × EuclideanSpace ℝ (Fin n) → ℝ}
    {V' : Fin n → ℝ × EuclideanSpace ℝ (Fin n) → ℝ} {θ K L H : ℝ}
    (hV : IsBoundaryCoeff θ K L H V1) (hV' : ∀ j, IsBoundaryCoeff θ K L H (V' j))
    (hθ : 1 / 2 < θ) (hH : 0 ≤ H) (hL : 0 ≤ L) (hψ : ContDiff ℝ 2 ψ)
    (hψc : HasCompactSupport ψ) (hψ0 : ∀ q, 0 ≤ ψ q) (hψ1 : ∫ q, ψ q = 1) {c : ℝ}
    (hc0 : 0 < c) (hc : ∀ q, c ≤ 1 + V1 q) {κ : ℝ} (hκ : 0 < κ ∧ κ < 1) {p : ℝ≥0∞}
    (hp : 1 < p) (hp' : p < ∞) :
    ∃ r τ : ℝ, 0 < r ∧ r ≤ 1 / 3 ∧ 0 < τ ∧ ∃ C N : ℝ≥0,
      ∀ t₀ (y₀ : EuclideanSpace ℝ (Fin n)) {Km Lm Hm : ℝ}
        {m : ℝ × EuclideanSpace ℝ (Fin n) → ℝ}, IsBoundaryCoeff θ Km Lm Hm m → 0 ≤ Hm →
        0 ≤ Lm → ∀ {ψg : ℝ × (Fin n → ℝ) → ℝ}, ContDiff ℝ 2 ψg → HasCompactSupport ψg →
        ∫ q, ψg q = 1 → ∀ {η : ℝ × (Fin (n + 1) → ℝ) → ℝ}, ContDiff ℝ 2 η → ∀ {R : ℝ},
        (∀ z, R < ‖z‖ → η z = 0) → (∀ z, 1 ≤ |z.2 0| → η z = 0) →
      ∀ {B : ℝ}, IsRobinGaugeBound ψg m η B → ∀ (T lam : ℝ), 1 ≤ lam →
      ∀ {u ut : ℝ × (Fin (n + 1) → ℝ) → ℂ} {ux : Fin (n + 1) → ℝ × (Fin (n + 1) → ℝ) → ℂ}
        {uxx : Fin (n + 1) → Fin (n + 1) → ℝ × (Fin (n + 1) → ℝ) → ℂ},
        IsW12pSobolev p (neumannCyl 0 (T : WithBot ℝ)) u ut ux uxx →
      ∀ {v vt : ℝ × (Fin (n + 1) → ℝ) → ℂ} {vx : Fin (n + 1) → ℝ × (Fin (n + 1) → ℝ) → ℂ}
        {vxx : Fin (n + 1) → Fin (n + 1) → ℝ × (Fin (n + 1) → ℝ) → ℂ},
        v = (fun z => u (timeMap (straightenGlob ψ V1 V' r τ t₀ y₀) z)) →
        vt = chainDTT ut ux (straightenGlob ψ V1 V' r τ t₀ y₀)
          (straightenGlobT ψ V1 V' r τ t₀ y₀) →
        vx = chainDXT ux (straightenGlob ψ V1 V' r τ t₀ y₀)
          (straightenGlobD ψ V1 V' r τ t₀ y₀) →
        vxx = chainDXXT ux uxx (straightenGlob ψ V1 V' r τ t₀ y₀)
          (straightenGlobD ψ V1 V' r τ t₀ y₀) →
      ∀ (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ), IsCh4Coeff κ (fun _ => A) →
      ∀ (a : ℝ × (Fin (n + 1) → ℝ) → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
        (b : Fin (n + 1) → ℝ × (Fin (n + 1) → ℝ) → ℝ) (cc : ℝ × (Fin (n + 1) → ℝ) → ℝ)
        {ε Kb : ℝ}, 0 ≤ ε → 0 ≤ Kb →
        (∀ᵐ z ∂(volume.restrict (neumannCyl 0 (T : WithBot ℝ))), ∀ i j, |A i j - a z i j| ≤ ε) →
        (∀ᵐ z ∂(volume.restrict (neumannCyl 0 (T : WithBot ℝ))), ∀ i, |b i z| ≤ Kb) →
        (∀ᵐ z ∂(volume.restrict (neumannCyl 0 (T : WithBot ℝ))), |cc z| ≤ Kb) →
        AEStronglyMeasurable (fun z => vt z + ∑ i, ∑ j, (a z i j : ℂ) * vxx i j z +
          ∑ i, (b i z : ℂ) * vx i z + (cc z : ℂ) * v z - (lam : ℂ) * v z)
          (volume.restrict (neumannCyl 0 (T : WithBot ℝ))) →
      ∀ {g gt : ℝ × (Fin (n + 1) → ℝ) → ℂ} {gx : Fin (n + 1) → ℝ × (Fin (n + 1) → ℝ) → ℂ},
        IsLiftClassG p (neumannCyl (0 : Fin (n + 1)) (T : WithBot ℝ)) g gt gx →
        IsW01pZero p (neumannCyl (0 : Fin (n + 1)) (T : WithBot ℝ)) (fun z =>
          vx 0 z + (m (z.1, WithLp.toLp 2 (Fin.tail z.2)) : ℂ) * v z - g z) →
      ∀ {Lu Cop E' Cf : ℝ≥0∞}, 1 ≤ Cf → ENNReal.ofReal B ≤ Cf →
        wNormLam p (neumannCyl 0 (T : WithBot ℝ)) lam v vt vx vxx ≤
          Cf * wNormLam p (neumannCyl 0 (T : WithBot ℝ)) lam
            (fun z => v z * robinMul ψg m η z)
            (fun z => vt z * robinMul ψg m η z + v z * dT (robinMul ψg m η) z)
            (fun i z => vx i z * robinMul ψg m η z + v z * dX (robinMul ψg m η) i z)
            (fun i j z => vxx i j z * robinMul ψg m η z + vx i z * dX (robinMul ψg m η) j z +
              (vx j z * dX (robinMul ψg m η) i z +
                v z * sliceDeriv (dX (robinMul ψg m η) i) j z)) →
        eLpNorm (fun z => vt z + ∑ i, ∑ j, (a z i j : ℂ) * vxx i j z +
          ∑ i, (b i z : ℂ) * vx i z + (cc z : ℂ) * v z - (lam : ℂ) * v z) p
          (volume.restrict (neumannCyl 0 (T : WithBot ℝ))) ≤ Cop * Lu + E' →
        Cf * N * (Cf * ENNReal.ofReal (((n + 1 : ℕ) : ℝ) ^ 2 * ε +
          ((n + 1 : ℕ) : ℝ) * Kb * (Real.sqrt lam)⁻¹ + Kb * lam⁻¹) +
          2 * ENNReal.ofReal (robinDeltaConst n κ * B * (Real.sqrt lam)⁻¹)) ≤ 2⁻¹ →
        wNormLam p (neumannCyl 0 (T : WithBot ℝ)) lam u ut ux uxx ≤
          2 * C * (Cf * N * Cf * (Cop * Lu + E' +
            ENNReal.ofReal ((n + 3) * B) *
              gNormH p (neumannCyl 0 (T : WithBot ℝ)) lam g gt gx)) := by
  obtain ⟨r, τ, hr0, hr3, hτ0, C, hC⟩ :=
    exists_straightenGlob_wNormLam_equiv_sob hV hV' hθ.le hH hL hψ hψc hψ0 hψ1 hc0 hc hp.le
      hp'.ne
  obtain ⟨N, hN⟩ := model_wNormLam_le (n := n) hκ hp hp'
  refine ⟨r, τ, hr0, hr3, hτ0, C, N, fun t₀ y₀ Km Lm Hm m hm hHm hLm ψg hψg hψgc hψg1 η hη R
    hηR hηk B hBd T lam hlam u ut ux uxx hu v vt vx vxx ev evt evx evxx A hA a b cc ε Kb
    hε hKb hosc hb hcc hLmeas g gt gx hg hBdry Lu Cop E' Cf hCf1 hCfB hinv hop hsmall => ?_⟩
  have hm' := isBoundaryCoeff_comp_toLp hm hLm
  have hLm' : 0 ≤ Lm * Flatten.eucC n := mul_nonneg hLm (Flatten.eucC n).coe_nonneg
  have hB0 : 0 ≤ B := hBd.nonneg
  have hκ0 := hκ.1
  have hκi : 0 ≤ κ⁻¹ := (inv_pos.2 hκ0).le
  have hs : 0 ≤ (Real.sqrt lam)⁻¹ := inv_nonneg.2 (Real.sqrt_nonneg _)
  have hlam0 : 0 < lam := zero_lt_one.trans_le hlam
  obtain ⟨hv, hback⟩ := hC t₀ y₀ T lam hlam hu
  rw [← ev, ← evt, ← evx, ← evxx] at hv hback
  have hVs := isW12pSobolev_mul_extExpMul hm' hθ hHm hLm' hψg hψgc hψg1 hη hηR 0 hηk hp.le
    hp'.ne hv
  obtain ⟨hgG, hVB, hGh⟩ :=
    robin_gauge_neumann_of_bound hm hθ hHm hLm hψg hψgc hψg1 hη hηR hηk hBd hp.le hp'.ne T
      hlam hv hg hBdry
  have hmodel := hN A hA lam hlam T _ _ _ _ hVs _ _ _ hgG hVB
  have hfreeze := eLpNorm_frozenOp_le_wNormH hp.le A a b cc hε hKb hosc hb hcc hlam0 hv hLmeas
  have hWH := wNormH_le_wNormLam (lam := lam) hp.le v vt
    (fun i => (hv.2.2.1 i).aestronglyMeasurable) (fun i j => (hv.2.2.2.1 i j).aestronglyMeasurable)
  obtain ⟨-, hsymm, hell⟩ := hA
  have hAK : ∀ i j, |A i j| ≤ κ⁻¹ := abs_entry_le_of_ell hκ0 (hsymm 0) (hell 0)
  set a₁ : ℝ := ((n + 1 : ℕ) : ℝ) with ha₁
  have hLV : eLpNorm (fun z => (vt z * robinMul ψg m η z + v z * dT (robinMul ψg m η) z) +
      ∑ i, ∑ j, (A i j : ℂ) * (vxx i j z * robinMul ψg m η z +
        vx i z * dX (robinMul ψg m η) j z +
        (vx j z * dX (robinMul ψg m η) i z +
          v z * sliceDeriv (dX (robinMul ψg m η) i) j z)) -
      (lam : ℂ) * (v z * robinMul ψg m η z)) p (volume.restrict (neumannCyl 0 (T : WithBot ℝ)))
      ≤ ENNReal.ofReal B * eLpNorm (fun z => vt z + ∑ i, ∑ j, (A i j : ℂ) * vxx i j z -
          (lam : ℂ) * v z) p (volume.restrict (neumannCyl 0 (T : WithBot ℝ))) +
        ENNReal.ofReal ((B + a₁ * a₁ * κ⁻¹ * B + 2 * a₁ * κ⁻¹ * B) * (Real.sqrt lam)⁻¹) *
          wNormLam p (neumannCyl 0 (T : WithBot ℝ)) lam v vt vx vxx := by
    have h := eLpNorm_frozenOp_mul_le hp.le (Ω := neumannCyl 0 (T : WithBot ℝ)) hlam hκi hB0
      hB0 A hAK (v := v) (vt := vt) (vx := vx) (vxx := vxx) hBd.meas hBd.measT hBd.measX
      hBd.measXX hBd.abs_le hBd.absT_le hBd.absX_le hBd.absXX_le
    rw [ha₁]
    push_cast at h ⊢
    simp only [add_assoc] at h ⊢
    exact h
  have hn3 : (0 : ℝ) ≤ n + 3 := by positivity
  have hk : 0 ≤ 1 + a₁ * a₁ * κ⁻¹ + 2 * a₁ * κ⁻¹ := by positivity
  have hc1 : B + a₁ * a₁ * κ⁻¹ * B + 2 * a₁ * κ⁻¹ * B ≤ robinDeltaConst n κ * B := by
    unfold robinDeltaConst
    rw [← ha₁]
    nlinarith
  have hc2 : (n + 3) * B ≤ robinDeltaConst n κ * B := by
    unfold robinDeltaConst
    rw [← ha₁]
    nlinarith
  set δ := ENNReal.ofReal (robinDeltaConst n κ * B * (Real.sqrt lam)⁻¹) with hδ
  have hδ1 : ENNReal.ofReal ((B + a₁ * a₁ * κ⁻¹ * B + 2 * a₁ * κ⁻¹ * B) *
      (Real.sqrt lam)⁻¹) ≤ δ :=
    ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hc1 hs)
  have hδ2 : ENNReal.ofReal ((n + 3) * B) * ENNReal.ofReal (Real.sqrt lam)⁻¹ ≤ δ := by
    rw [← ENNReal.ofReal_mul (by positivity)]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hc2 hs)
  have mr : ∀ {x y : ℝ≥0∞} (w : ℝ≥0∞), x ≤ y → x * w ≤ y * w := fun w h => by gcongr
  have hLV' := hLV.trans (add_le_add (mr _ hCfB) (mr _ hδ1))
  set G := gNormH p (neumannCyl 0 (T : WithBot ℝ)) lam g gt gx with hG
  have hGg : ENNReal.ofReal ((n + 3) * B) * G ≤ Cf * (ENNReal.ofReal ((n + 3) * B) * G) := by
    calc _ = 1 * _ := (one_mul _).symm
      _ ≤ _ := mr _ hCf1
  have hGh' := hGh.trans (add_le_add hGg (mr _ hδ2))
  refine gauge_piece_le hback hinv (by simpa using hmodel) hLV' hGh' ?_ (wNormLam_lt_top hv).ne
    hsmall
  refine hfreeze.trans ?_
  gcongr

end ReactionDiffusionLib.ParabolicOblique.Assembly

end

/-!
## Multipliers with a leading constant depending only on `sup |f|`

Boundary piece of the bounded-domain assembly, Robin step. For a multiplier `f` with `|f| ≤ B₀`
and `|f_t|, |D_i f|, |D_{ij} f| ≤ B₁`, and `λ ≥ 1`,

`‖v f‖_{W,λ} ≤ B₀ ‖v‖_{W,λ} + ((d + 1)² + 1) B₁ λ^{−1/2} ‖v‖_{W,λ}` (`wNormLam_mul_le_sup`),

`‖f g‖_{G,λ} ≤ (B₀ + (d + 1) B₁ λ^{−1/2}) ‖g‖_{G,λ}` (`gNormH_ofReal_mul_le_sup`):
the derivative bounds of `f` enter only with the factor `λ^{−1/2}`. For a cut-off `φ` at a
small scale this keeps `sup |φ|` as the leading constant, while the scale of `φ` only enters the
coefficients of `λ^{−1/2}`.

### References

* N. V. Krylov, *Lectures on Elliptic and Parabolic Equations in Sobolev Spaces*, GSM 96,
  §§8.3–8.5 (localisation, flattening, freezing and absorption; elliptic case).
-/

@[expose] public section

namespace ReactionDiffusionLib.ParabolicOblique.Assembly

open MeasureTheory Filter Topology Set Function ReactionDiffusionLib.Krylov
  ReactionDiffusionLib.ParabolicOblique.ChangeOfVariables
  ReactionDiffusionLib.ParabolicOblique.BoundaryStraightening
  ReactionDiffusionLib.ParabolicOblique.HalfSpaceNeumann
open scoped ENNReal NNReal

section Generic

variable {d : ℕ}

/-- The `W^{1,2}_p` norm with parameter `λ` is subadditive. -/
theorem wNormLam_add_le {p : ℝ≥0∞} (hp : 1 ≤ p) {Ω : Set (ℝ × (Fin d → ℝ))} {lam : ℝ}
    {u ut u' ut' : ℝ × (Fin d → ℝ) → ℂ} {ux ux' : Fin d → ℝ × (Fin d → ℝ) → ℂ}
    {uxx uxx' : Fin d → Fin d → ℝ × (Fin d → ℝ) → ℂ} :
    wNormLam p Ω lam (fun z => u z + u' z) (fun z => ut z + ut' z)
        (fun i z => ux i z + ux' i z) (fun i j z => uxx i j z + uxx' i j z) ≤
      wNormLam p Ω lam u ut ux uxx + wNormLam p Ω lam u' ut' ux' uxx' := by
  set μ := volume.restrict Ω
  have h2 : ∑ i, ∑ j, eLpNorm (fun z => uxx i j z + uxx' i j z) p μ ≤
      ∑ i, ∑ j, eLpNorm (uxx i j) p μ + ∑ i, ∑ j, eLpNorm (uxx' i j) p μ := by
    rw [← Finset.sum_add_distrib]
    gcongr with i _
    rw [← Finset.sum_add_distrib]
    gcongr with j _
    exact eLpNorm_add_le hp
  have h3 : ∑ i, eLpNorm (fun z => ux i z + ux' i z) p μ ≤
      ∑ i, eLpNorm (ux i) p μ + ∑ i, eLpNorm (ux' i) p μ := by
    rw [← Finset.sum_add_distrib]
    gcongr with i _
    exact eLpNorm_add_le hp
  have h1 : eLpNorm (fun z => ut z + ut' z) p μ ≤ eLpNorm ut p μ + eLpNorm ut' p μ :=
    eLpNorm_add_le hp
  have h4 : eLpNorm (fun z => u z + u' z) p μ ≤ eLpNorm u p μ + eLpNorm u' p μ :=
    eLpNorm_add_le hp
  unfold wNormLam
  calc _ ≤ (eLpNorm ut p μ + eLpNorm ut' p μ) +
        (∑ i, ∑ j, eLpNorm (uxx i j) p μ + ∑ i, ∑ j, eLpNorm (uxx' i j) p μ) +
        ENNReal.ofReal (Real.sqrt lam) * (∑ i, eLpNorm (ux i) p μ + ∑ i, eLpNorm (ux' i) p μ) +
        ENNReal.ofReal lam * (eLpNorm u p μ + eLpNorm u' p μ) := by gcongr
    _ = _ := by ring

/-- Multiplication of all components by a function bounded by `B₀`. -/
theorem wNormLam_mul_ofReal_le {p : ℝ≥0∞} {Ω : Set (ℝ × (Fin d → ℝ))} {lam B₀ : ℝ}
    (hB₀ : 0 ≤ B₀) {f : ℝ × (Fin d → ℝ) → ℝ} (hf : Measurable f) (bf : ∀ z, |f z| ≤ B₀)
    (u ut : ℝ × (Fin d → ℝ) → ℂ) (ux : Fin d → ℝ × (Fin d → ℝ) → ℂ)
    (uxx : Fin d → Fin d → ℝ × (Fin d → ℝ) → ℂ) :
    wNormLam p Ω lam (fun z => u z * (f z : ℂ)) (fun z => ut z * (f z : ℂ))
        (fun i z => ux i z * (f z : ℂ)) (fun i j z => uxx i j z * (f z : ℂ)) ≤
      ENNReal.ofReal B₀ * wNormLam p Ω lam u ut ux uxx := by
  set μ := volume.restrict Ω
  set b := ENNReal.ofReal B₀
  have hm : ∀ g : ℝ × (Fin d → ℝ) → ℂ, eLpNorm (fun z => g z * (f z : ℂ)) p μ ≤
      b * eLpNorm g p μ := fun g => eLpNorm_mul_ofReal_le hB₀ hf bf
  unfold wNormLam
  calc _ ≤ b * eLpNorm ut p μ + ∑ i, ∑ j, b * eLpNorm (uxx i j) p μ +
        ENNReal.ofReal (Real.sqrt lam) * ∑ i, b * eLpNorm (ux i) p μ +
        ENNReal.ofReal lam * (b * eLpNorm u p μ) := by
        gcongr with i _ j _ i _
        · exact hm _
        · exact hm _
        · exact hm _
        · exact hm _
    _ = _ := by simp only [← Finset.mul_sum]; ring

/-- **Multiplier bound with a `sup`-only leading constant** (`λ ≥ 1`): for `|f| ≤ B₀` and
`|f_t|, |D_i f|, |D_{ij} f| ≤ B₁` (all measurable),
`‖v f‖_{W,λ} ≤ B₀ ‖v‖_{W,λ} + ((d + 1)² + 1) B₁ λ^{−1/2} ‖v‖_{W,λ}`. -/
theorem wNormLam_mul_le_sup {p : ℝ≥0∞} (hp : 1 ≤ p) {Ω : Set (ℝ × (Fin d → ℝ))}
    {lam B₀ B₁ : ℝ} (hlam : 1 ≤ lam) (hB₀ : 0 ≤ B₀) (hB₁ : 0 ≤ B₁)
    {u ut : ℝ × (Fin d → ℝ) → ℂ} {ux : Fin d → ℝ × (Fin d → ℝ) → ℂ}
    {uxx : Fin d → Fin d → ℝ × (Fin d → ℝ) → ℂ}
    {f ft : ℝ × (Fin d → ℝ) → ℝ} {fx : Fin d → ℝ × (Fin d → ℝ) → ℝ}
    {fxx : Fin d → Fin d → ℝ × (Fin d → ℝ) → ℝ}
    (hf : Measurable f) (hft : Measurable ft) (hfx : ∀ i, Measurable (fx i))
    (hfxx : ∀ i j, Measurable (fxx i j))
    (bf : ∀ z, |f z| ≤ B₀) (bft : ∀ z, |ft z| ≤ B₁)
    (bfx : ∀ i z, |fx i z| ≤ B₁) (bfxx : ∀ i j z, |fxx i j z| ≤ B₁) :
    wNormLam p Ω lam (fun z => u z * (f z : ℂ))
        (fun z => ut z * (f z : ℂ) + u z * (ft z : ℂ))
        (fun i z => ux i z * (f z : ℂ) + u z * (fx i z : ℂ))
        (fun i j z => uxx i j z * (f z : ℂ) + ux i z * (fx j z : ℂ) +
          ux j z * (fx i z : ℂ) + u z * (fxx i j z : ℂ)) ≤
      ENNReal.ofReal (B₀ + ((d + 1) ^ 2 + 1) * B₁ * (Real.sqrt lam)⁻¹) *
        wNormLam p Ω lam u ut ux uxx := by
  have hs1 : 1 ≤ Real.sqrt lam := Real.one_le_sqrt.2 hlam
  have hs0 : 0 < Real.sqrt lam := zero_lt_one.trans_le hs1
  have hD := wNormLam_mul_le hp (Ω := Ω) hlam hB₁ (u := u) (ut := ut) (ux := ux) (uxx := uxx)
    (f := fun _ => (0 : ℝ)) (ft := ft) (fx := fx) (fxx := fxx) measurable_const hft hfx hfxx
    (fun _ => by simp only [abs_zero]; positivity) bft bfx
    (fun i j z => (bfxx i j z).trans (le_mul_of_one_le_right hB₁ hs1))
  have hF := wNormLam_mul_ofReal_le (p := p) (Ω := Ω) (lam := lam) hB₀ hf bf u ut ux uxx
  have e : wNormLam p Ω lam (fun z => u z * (f z : ℂ))
        (fun z => ut z * (f z : ℂ) + u z * (ft z : ℂ))
        (fun i z => ux i z * (f z : ℂ) + u z * (fx i z : ℂ))
        (fun i j z => uxx i j z * (f z : ℂ) + ux i z * (fx j z : ℂ) +
          ux j z * (fx i z : ℂ) + u z * (fxx i j z : ℂ)) =
      wNormLam p Ω lam (fun z => u z * (f z : ℂ) + u z * ((0 : ℝ) : ℂ))
        (fun z => ut z * (f z : ℂ) + (ut z * ((0 : ℝ) : ℂ) + u z * (ft z : ℂ)))
        (fun i z => ux i z * (f z : ℂ) + (ux i z * ((0 : ℝ) : ℂ) + u z * (fx i z : ℂ)))
        (fun i j z => uxx i j z * (f z : ℂ) + (uxx i j z * ((0 : ℝ) : ℂ) +
          ux i z * (fx j z : ℂ) + ux j z * (fx i z : ℂ) + u z * (fxx i j z : ℂ))) := by
    congr 1
    · funext z; push_cast; ring
    · funext z; push_cast; ring
    · funext i z; push_cast; ring
    · funext i j z; push_cast; ring
  rw [e]
  refine (wNormLam_add_le hp).trans ?_
  rw [ENNReal.ofReal_add hB₀ (by positivity), add_mul]
  refine add_le_add hF (hD.trans_eq ?_)
  rw [div_eq_mul_inv]

/-- `|D(f g)| ≤ d B₁ |g| + B₀ |Dg|` pointwise, for `|f| ≤ B₀`, `|D_i f| ≤ B₁`. -/
theorem gradNorm_ofReal_mul_le_sup {X : Type*} {f : X → ℝ} {fx : Fin d → X → ℝ} {B₀ B₁ : ℝ}
    (hfB : ∀ z, |f z| ≤ B₀) (hfX : ∀ i z, |fx i z| ≤ B₁) (g : X → ℂ) (gx : Fin d → X → ℂ)
    (z : X) :
    gradNorm (fun i z => (fx i z : ℂ) * g z + (f z : ℂ) * gx i z) z ≤
      (d * B₁) * ‖g z‖ + B₀ * gradNorm gx z := by
  refine (gradNorm_add_le _ _ z).trans (add_le_add ?_ ?_)
  · refine (gradNorm_le_sum _ z).trans ?_
    calc ∑ i, ‖(fx i z : ℂ) * g z‖ ≤ ∑ _i : Fin d, B₁ * ‖g z‖ :=
          Finset.sum_le_sum fun i _ => by
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
            exact mul_le_mul_of_nonneg_right (hfX i z) (norm_nonneg _)
      _ = (d * B₁) * ‖g z‖ := by simp [Finset.sum_const, nsmul_eq_mul, mul_assoc]
  · have e : ∑ i, ‖(f z : ℂ) * gx i z‖ ^ 2 = f z ^ 2 * ∑ i, ‖gx i z‖ ^ 2 := by
      simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs,
        Finset.mul_sum]
    rw [gradNorm, gradNorm, e, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs]
    exact mul_le_mul_of_nonneg_right (hfB z) (Real.sqrt_nonneg _)

/-- `‖g‖_{L_p} ≤ λ^{−1/2} ‖g‖_{G,λ}`. -/
theorem eLpNorm_le_gNormH {p : ℝ≥0∞} {Q : Set (ℝ × (Fin d → ℝ))} {lam : ℝ} (hlam : 0 < lam)
    (g gt : ℝ × (Fin d → ℝ) → ℂ) (gx : Fin d → ℝ × (Fin d → ℝ) → ℂ) :
    eLpNorm g p (volume.restrict Q) ≤
      ENNReal.ofReal (Real.sqrt lam)⁻¹ * gNormH p Q lam g gt gx := by
  have hs : 0 < Real.sqrt lam := Real.sqrt_pos.2 hlam
  have e1 : ENNReal.ofReal (Real.sqrt lam)⁻¹ * ENNReal.ofReal (Real.sqrt lam) = 1 := by
    rw [← ENNReal.ofReal_mul (inv_nonneg.2 hs.le), inv_mul_cancel₀ hs.ne', ENNReal.ofReal_one]
  calc eLpNorm g p (volume.restrict Q) =
        ENNReal.ofReal (Real.sqrt lam)⁻¹ *
          (ENNReal.ofReal (Real.sqrt lam) * eLpNorm g p (volume.restrict Q)) := by
        rw [← mul_assoc, e1, one_mul]
    _ ≤ _ := by
        gcongr
        unfold gNormH
        exact le_add_right le_add_self

/-- **The `G`-norm of a product with a `sup`-only leading constant** (`λ ≥ 1`): for
`|f| ≤ B₀`, `|f_t|, |D_i f| ≤ B₁` (measurable),
`‖f g‖_{G,λ} ≤ (B₀ + (d + 1) B₁ λ^{−1/2}) ‖g‖_{G,λ}`. -/
theorem gNormH_ofReal_mul_le_sup {p : ℝ≥0∞} (hp1 : 1 ≤ p) {Q : Set (ℝ × (Fin d → ℝ))}
    {lam : ℝ} (hlam : 1 ≤ lam) {g gt : ℝ × (Fin d → ℝ) → ℂ}
    {gx : Fin d → ℝ × (Fin d → ℝ) → ℂ} (hgm : AEStronglyMeasurable g (volume.restrict Q))
    (hgxm : ∀ i, AEStronglyMeasurable (gx i) (volume.restrict Q))
    {f ft : ℝ × (Fin d → ℝ) → ℝ} {fx : Fin d → ℝ × (Fin d → ℝ) → ℝ} {B₀ B₁ : ℝ}
    (hB₀ : 0 ≤ B₀) (hB₁ : 0 ≤ B₁) (hf : Measurable f) (hft : Measurable ft)
    (hfx : ∀ i, Measurable (fx i)) (hfB : ∀ z, |f z| ≤ B₀) (hfT : ∀ z, |ft z| ≤ B₁)
    (hfX : ∀ i z, |fx i z| ≤ B₁) :
    gNormH p Q lam (fun z => (f z : ℂ) * g z)
      (fun z => (ft z : ℂ) * g z + (f z : ℂ) * gt z)
      (fun i z => (fx i z : ℂ) * g z + (f z : ℂ) * gx i z) ≤
      ENNReal.ofReal (B₀ + (d + 1) * B₁ * (Real.sqrt lam)⁻¹) * gNormH p Q lam g gt gx := by
  set μ := volume.restrict Q
  have hlam0 : 0 < lam := zero_lt_one.trans_le hlam
  have hm : AEStronglyMeasurable (gradNorm fun i z => (fx i z : ℂ) * g z + (f z : ℂ) * gx i z)
      μ := aestronglyMeasurable_gradNorm fun i =>
    ((Complex.measurable_ofReal.comp (hfx i)).aestronglyMeasurable.mul hgm).add
      ((Complex.measurable_ofReal.comp hf).aestronglyMeasurable.mul (hgxm i))
  have h1 : eLpNorm (gradNorm fun i z => (fx i z : ℂ) * g z + (f z : ℂ) * gx i z) p μ ≤
      ENNReal.ofReal (d * B₁) * eLpNorm g p μ +
        ENNReal.ofReal B₀ * eLpNorm (gradNorm gx) p μ := by
    calc _ ≤ eLpNorm (fun z => (d * B₁) * ‖g z‖ + B₀ * gradNorm gx z) p μ :=
          eLpNorm_mono_real hm fun z => by
            rw [Real.norm_of_nonneg (gradNorm_nonneg _ _)]
            exact gradNorm_ofReal_mul_le_sup hfB hfX g gx z
      _ ≤ eLpNorm (fun z => (d * B₁) * ‖g z‖) p μ +
            eLpNorm (fun z => B₀ * gradNorm gx z) p μ :=
          eLpNorm_add_le (f := fun z => (d * B₁) * ‖g z‖) (g := fun z => B₀ * gradNorm gx z)
            hp1
      _ = _ := by
          rw [eLpNorm_const_mul_real (by positivity), eLpNorm_const_mul_real hB₀,
            eLpNorm_norm g hgm]
  have h2 : eLpNorm (fun z => (f z : ℂ) * g z) p μ ≤ ENNReal.ofReal B₀ * eLpNorm g p μ :=
    eLpNorm_ofReal_mul_le hf hfB g
  have h3 : eLpNorm (fun z => (ft z : ℂ) * g z + (f z : ℂ) * gt z) p μ ≤
      ENNReal.ofReal B₁ * eLpNorm g p μ + ENNReal.ofReal B₀ * eLpNorm gt p μ :=
    (eLpNorm_add_le hp1).trans (add_le_add (eLpNorm_ofReal_mul_le hft hfT g)
      (eLpNorm_ofReal_mul_le hf hfB gt))
  have hs' : ENNReal.ofReal (Real.sqrt lam)⁻¹ ≤ 1 :=
    ENNReal.ofReal_le_one.2 (inv_le_one_of_one_le₀ (Real.one_le_sqrt.2 hlam))
  have hb := eLpNorm_le_gNormH (p := p) (Q := Q) hlam0 g gt gx
  have hadd : ENNReal.ofReal (B₀ + (d + 1) * B₁ * (Real.sqrt lam)⁻¹) = ENNReal.ofReal B₀ +
      (ENNReal.ofReal (d * B₁) + ENNReal.ofReal B₁) * ENNReal.ofReal (Real.sqrt lam)⁻¹ := by
    rw [← ENNReal.ofReal_add (by positivity) hB₁, ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_add hB₀ (by positivity)]
    congr 1
    ring
  set G := gNormH p Q lam g gt gx
  set s := ENNReal.ofReal (Real.sqrt lam)
  set s' := ENNReal.ofReal (Real.sqrt lam)⁻¹
  set b := eLpNorm g p μ
  set Bf := ENNReal.ofReal B₀
  have hG : G = eLpNorm (gradNorm gx) p μ + s * b + s' * eLpNorm gt p μ := rfl
  unfold gNormH
  calc _ ≤ (ENNReal.ofReal (d * B₁) * b + Bf * eLpNorm (gradNorm gx) p μ) + s * (Bf * b) +
        s' * (ENNReal.ofReal B₁ * b + Bf * eLpNorm gt p μ) := by gcongr
    _ ≤ (ENNReal.ofReal (d * B₁) * b + Bf * eLpNorm (gradNorm gx) p μ) + s * (Bf * b) +
        (ENNReal.ofReal B₁ * b + s' * (Bf * eLpNorm gt p μ)) :=
        add_le_add_right (le_of_eq_of_le (mul_add _ _ _)
          (add_le_add_left (mul_le_of_le_one_left zero_le hs') _)) _
    _ = Bf * G + (ENNReal.ofReal (d * B₁) + ENNReal.ofReal B₁) * b := by rw [hG]; ring
    _ ≤ Bf * G + (ENNReal.ofReal (d * B₁) + ENNReal.ofReal B₁) * (s' * G) := by gcongr
    _ = _ := by rw [hadd]; ring

end Generic

end ReactionDiffusionLib.ParabolicOblique.Assembly

end
