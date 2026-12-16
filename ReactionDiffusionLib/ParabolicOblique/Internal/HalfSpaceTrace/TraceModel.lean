/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.ParabolicOblique.Internal.HalfSpaceTrace.TraceUniqShear
public import ReactionDiffusionLib.ParabolicOblique.Internal.HalfSpaceTrace.EvenTraceT
public import ReactionDiffusionLib.ParabolicOblique.Internal.Assembly.FunctionSpaces
public import ReactionDiffusionLib.ParabolicOblique.Internal.HalfSpaceOblique.ObliqueModel
public import ReactionDiffusionLib.ParabolicOblique.Internal.HalfSpaceOblique.StripLinear
public import ReactionDiffusionLib.ParabolicOblique.Internal.HalfSpaceOblique.ObliqueEstimateConstUnif
public import ReactionDiffusionLib.Krylov.Internal.Ch04b.Half
public import ReactionDiffusionLib.ParabolicOblique.IsLiftClassG

/-!
# The half-space model with the Neumann condition in trace form

Let `Q_T = {t > T, x_k > 0}` (`neumannCyl k T`), `1 < p < ∞`, `κ ∈ (0, 1)`. Assume a lift of the
boundary data: for every `λ ≥ 1` and `g ∈ G(Q_T)` there is `w_g ∈ W^{1,2}_p(Q_T)` with
`D_k w_g − g ∈ W̊^{0,1}_p(Q_T)` and
`‖∂_t w_g‖ + ‖D²w_g‖ + √λ‖Dw_g‖ + λ‖w_g‖ ≤ N_L (‖Dg‖ + √λ‖g‖ + λ^{-1/2}‖∂_t g‖)`
(`HasHalfSpaceLift`, an explicit hypothesis). Then there is `N` such that for every constant
Chapter 4 coefficient `A` (with constant `κ`), every `λ ≥ 1` and every `T ∈ [−∞, ∞)`, with
`Lw = A^{ij} D_{ij} w + ∂_t w − λw` (`trace_model`):

* (i) for `f ∈ L_p(Q_T)` and `g ∈ G(Q_T)` there is `w ∈ W^{1,2}_p(Q_T)` with `Lw = f` a.e. in
  `Q_T` and `D_k w − g ∈ W̊^{0,1}_p(Q_T)`;
* (ii) every `w ∈ W^{1,2}_p(Q_T)` with `D_k w − g ∈ W̊^{0,1}_p(Q_T)`, `g ∈ G(Q_T)`, satisfies
  `‖∂_t w‖ + ‖D²w‖ + λ‖w‖ ≤ N (‖Lw‖ + ‖Dg‖ + √λ‖g‖ + λ^{-1/2}‖∂_t g‖)` in `L_p(Q_T)`.

Proof. The even solution `U` of the model problem with the reflection `σ_k`
(`HalfSpaceOblique.halfSpaceOblique_const` with direction `e_k`) has
`D_k U ∈ W̊^{0,1}_p(Q_T)` (`isW01pZeroWith_dK_of_even_neumannCyl`); trace-form uniqueness
(`ae_eq_zero_of_trace`) identifies `w = w_g + U`, where `U` solves the model problem with
right-hand side `Lw − Lw_g`.

## References

* N. V. Krylov, *Lectures on Elliptic and Parabolic Equations in Sobolev Spaces*, Graduate
  Studies in Mathematics 96, AMS, 2008 (Theorem 4.3.8 and the class `G` of §9.3).
-/

@[expose] public section

namespace ReactionDiffusionLib.ParabolicOblique.HalfSpaceTrace

open MeasureTheory Filter Topology Set ReactionDiffusionLib.Krylov
  ReactionDiffusionLib.ParabolicOblique.HalfSpaceNeumann
  ReactionDiffusionLib.ParabolicOblique.HalfSpaceOblique
  ReactionDiffusionLib.ParabolicOblique.Assembly
open scoped ENNReal NNReal

variable {d : ℕ}

/-- **The lift hypothesis** on `Q_T`: every `g ∈ G(Q_T)` has a lift `w_g ∈ W^{1,2}_p(Q_T)` with
`D_k w_g − g ∈ W̊^{0,1}_p(Q_T)` and the `λ`-weighted bound with constant `N`, for every `λ ≥ 1`. -/
def HasHalfSpaceLift (p : ℝ≥0∞) (k : Fin d) (T : WithBot ℝ) (N : ℝ≥0) : Prop :=
  ∀ lam : ℝ, 1 ≤ lam → ∀ g gt : ℝ × (Fin d → ℝ) → ℂ, ∀ gx : Fin d → ℝ × (Fin d → ℝ) → ℂ,
    IsLiftClassG p (neumannCyl k T) g gt gx →
    ∃ (w wt : ℝ × (Fin d → ℝ) → ℂ) (wx : Fin d → ℝ × (Fin d → ℝ) → ℂ)
      (wxx : Fin d → Fin d → ℝ × (Fin d → ℝ) → ℂ),
      IsW12pSobolev p (neumannCyl k T) w wt wx wxx ∧
      IsW01pZero p (neumannCyl k T) (fun z => wx k z - g z) ∧
      wNormH p (neumannCyl k T) lam w wt wx wxx ≤ (N : ℝ≥0∞) * gNormH p (neumannCyl k T) lam g gt gx

/-! ### Pointwise and `L_p` bounds for the model operator -/

theorem hessNorm_add_le {X : Type*} (U V : Fin d → Fin d → X → ℂ) (z : X) :
    hessNorm (U + V) z ≤ hessNorm U z + hessNorm V z := by
  have key : ∀ W : Fin d → Fin d → X → ℂ, hessNorm W z =
      ‖(WithLp.toLp 2 (fun ij : Fin d × Fin d => W ij.1 ij.2 z) :
        EuclideanSpace ℂ (Fin d × Fin d))‖ := by
    intro W
    rw [EuclideanSpace.norm_eq]
    simp [hessNorm, Fintype.sum_prod_type]
  rw [key, key U, key V]
  refine le_trans (le_of_eq ?_) (norm_add_le _ _)
  congr 1

theorem norm_modelOp_le {A : Matrix (Fin d) (Fin d) ℝ} {C : ℝ} (hA : ∀ i j, |A i j| ≤ C)
    (X : Fin d → Fin d → ℝ × (Fin d → ℝ) → ℂ) (z : ℝ × (Fin d → ℝ)) :
    ‖modelOp (fun _ => A) X z‖ ≤ (d : ℝ) ^ 2 * C * hessNorm X z := by
  unfold modelOp
  calc ‖∑ i, ∑ j, ((A i j : ℝ) : ℂ) * X i j z‖ ≤ ∑ i, ∑ j, C * hessNorm X z := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ =>
          (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_))
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        exact mul_le_mul (hA i j) (norm_entry_le_hessNorm' X z i j) (norm_nonneg _)
          ((abs_nonneg _).trans (hA i j))
    _ = (d : ℝ) ^ 2 * C * hessNorm X z := by
        simp [Finset.sum_const, Finset.card_univ]; ring

/-- `‖Lw‖ ≤ ‖∂_t w‖ + d²C ‖D²w‖ + λ‖w‖`. -/
theorem eLpNorm_resid_le {p : ℝ≥0∞} (hp1 : 1 ≤ p) {Q : Set (ℝ × (Fin d → ℝ))}
    {A : Matrix (Fin d) (Fin d) ℝ} {C : ℝ} (hC : 0 ≤ C) (hA : ∀ i j, |A i j| ≤ C) {lam : ℝ}
    (hlam : 0 ≤ lam) {w wt : ℝ × (Fin d → ℝ) → ℂ} {wxx : Fin d → Fin d → ℝ × (Fin d → ℝ) → ℂ}
    (hwxx : ∀ i j, AEStronglyMeasurable (wxx i j) (volume.restrict Q)) :
    eLpNorm (fun z => modelOp (fun _ => A) wxx z + wt z - (lam : ℂ) * w z) p
        (volume.restrict Q) ≤
      ENNReal.ofReal ((d : ℝ) ^ 2 * C) * eLpNorm (hessNorm wxx) p (volume.restrict Q) +
        eLpNorm wt p (volume.restrict Q) +
          ENNReal.ofReal lam * eLpNorm w p (volume.restrict Q) := by
  set μ := volume.restrict Q
  have hm : AEStronglyMeasurable (fun z => modelOp (fun _ => A) wxx z) μ :=
    Finset.aestronglyMeasurable_fun_sum _ fun i _ => Finset.aestronglyMeasurable_fun_sum _
      fun j _ => (hwxx i j).const_mul _
  have e : (fun z => modelOp (fun _ => A) wxx z + wt z - (lam : ℂ) * w z) =
      (fun z => modelOp (fun _ => A) wxx z) + wt + fun z => -((lam : ℂ) * w z) := by
    funext z; simp [sub_eq_add_neg]
  rw [e]
  refine (eLpNorm_add_le hp1).trans (add_le_add ((eLpNorm_add_le hp1).trans
    (add_le_add ?_ le_rfl)) (le_of_eq ?_))
  · calc eLpNorm (fun z => modelOp (fun _ => A) wxx z) p μ
        ≤ eLpNorm (((d : ℝ) ^ 2 * C) • hessNorm wxx) p μ :=
          eLpNorm_mono_real hm fun z => by
            rw [Pi.smul_apply, smul_eq_mul]; exact norm_modelOp_le hA wxx z
      _ = _ := by
          rw [eLpNorm_const_smul, ← ofReal_norm, Real.norm_of_nonneg (by positivity)]
  · have : (fun z => -((lam : ℂ) * w z)) = -((lam : ℂ) • w) := by
      funext z; simp
    rw [this, eLpNorm_neg, eLpNorm_const_smul, ← ofReal_norm, Complex.norm_real,
      Real.norm_of_nonneg hlam]

/-! ### The model theorem -/

theorem memLp_resid {p : ℝ≥0∞} {Q : Set (ℝ × (Fin d → ℝ))} {A : Matrix (Fin d) (Fin d) ℝ}
    {lam : ℝ} {w wt : ℝ × (Fin d → ℝ) → ℂ} {wx : Fin d → ℝ × (Fin d → ℝ) → ℂ}
    {wxx : Fin d → Fin d → ℝ × (Fin d → ℝ) → ℂ} (hw : IsW12pSobolev p Q w wt wx wxx) :
    MemLp (fun z => modelOp (fun _ => A) wxx z + wt z - (lam : ℂ) * w z) p
      (volume.restrict Q) :=
  ((memLp_finsetSum _ fun i _ => memLp_finsetSum _ fun j _ =>
    (hw.2.2.2.1 i j).const_mul _).add hw.2.1).sub (hw.1.const_mul _)

theorem modelOp_add (a : ℝ → Matrix (Fin d) (Fin d) ℝ)
    (v w : Fin d → Fin d → ℝ × (Fin d → ℝ) → ℂ) (z : ℝ × (Fin d → ℝ)) :
    modelOp a (v + w) z = modelOp a v z + modelOp a w z := by
  simp [modelOp, mul_add, Finset.sum_add_distrib]

/-- **The half-space model in trace form**, with the lift as a hypothesis. -/
theorem trace_model {κ : ℝ} (hκ : 0 < κ ∧ κ < 1) {p : ℝ≥0∞} (hp : 1 < p) (hp' : p < ∞)
    {n : ℕ} (k : Fin (n + 1)) {NL : ℝ≥0} (hlift : ∀ T, HasHalfSpaceLift p k T NL) :
    ∃ N : ℝ≥0, ∀ A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ, IsCh4Coeff κ (fun _ => A) →
      ∀ lam : ℝ, 1 ≤ lam → ∀ T : WithBot ℝ,
      (∀ f : ℝ × (Fin (n + 1) → ℝ) → ℂ, MemLp f p (volume.restrict (neumannCyl k T)) →
        ∀ g gt gx, IsLiftClassG p (neumannCyl k T) g gt gx →
        ∃ w wt wx wxx, IsW12pSobolev p (neumannCyl k T) w wt wx wxx ∧
          (∀ᵐ z ∂volume.restrict (neumannCyl k T),
            modelOp (fun _ => A) wxx z + wt z - (lam : ℂ) * w z = f z) ∧
          IsW01pZero p (neumannCyl k T) (fun z => wx k z - g z)) ∧
      ∀ w wt wx wxx, IsW12pSobolev p (neumannCyl k T) w wt wx wxx →
        ∀ g gt gx, IsLiftClassG p (neumannCyl k T) g gt gx →
        IsW01pZero p (neumannCyl k T) (fun z => wx k z - g z) →
        eLpNorm wt p (volume.restrict (neumannCyl k T)) +
            eLpNorm (hessNorm wxx) p (volume.restrict (neumannCyl k T)) +
            ENNReal.ofReal lam * eLpNorm w p (volume.restrict (neumannCyl k T)) ≤
          (N : ℝ≥0∞) * (eLpNorm (fun z => modelOp (fun _ => A) wxx z + wt z -
              (lam : ℂ) * w z) p (volume.restrict (neumannCyl k T)) +
            gNormH p (neumannCyl k T) lam g gt gx) := by
  have hp1 : 1 ≤ p := hp.le
  have hp0 : p ≠ 0 := (zero_lt_one.trans hp).ne'
  obtain ⟨N0, hN0⟩ := halfSpaceOblique_const hκ hp hp' k (ℓ := Pi.single k 1) (by simp)
  set C : ℝ := ((n + 1 : ℕ) : ℝ) ^ 2 * κ⁻¹
  have hC0 : 0 ≤ C := mul_nonneg (sq_nonneg _) (inv_nonneg.2 hκ.1.le)
  set N : ℝ≥0 := N0 + (1 + N0 * (2 + C.toNNReal)) * NL
  refine ⟨N, fun A hA lam hlam T => ?_⟩
  have hlam0 : 0 < lam := zero_lt_one.trans_le hlam
  have hAb : ∀ i j, |A i j| ≤ κ⁻¹ := abs_coeff_le hκ.1 hA
  set Q := neumannCyl k T
  have hQH : Q ⊆ halfSpace (n + 1) T := inter_subset_left
  have hQo : IsOpen Q := isOpen_neumannCyl k T
  have hHN := hN0 A hA lam hlam0 T
  -- evenness of model solutions gives the trace condition
  have htrace : ∀ {U Ut : ℝ × (Fin (n + 1) → ℝ) → ℂ} {Ux : Fin (n + 1) → _}
      {Uxx : Fin (n + 1) → Fin (n + 1) → _}, IsW12pSobolev p (halfSpace (n + 1) T) U Ut Ux Uxx →
      (fun z => U (linX (obliqueRefl k (Pi.single k 1)) z)) =ᵐ[volume.restrict
        (halfSpace (n + 1) T)] U → IsW01pZero p Q (Ux k) := by
    intro U Ut Ux Uxx hU hinv
    have heven : (fun z => U (reflZ k z)) =ᵐ[volume.restrict (halfSpace (n + 1) T)] U := by
      have e : (fun z => U (reflZ k z)) = fun z => U (linX (obliqueRefl k (Pi.single k 1)) z) := by
        funext z; rw [linX_obliqueRefl_single]
      rw [e]; exact hinv
    exact (isW01pZeroWith_dK_of_even_neumannCyl hp1 hp'.ne k T hU heven).isW01pZero
  -- the residual of the lift is bounded by its norm
  have hLg : ∀ {w wt : ℝ × (Fin (n + 1) → ℝ) → ℂ} {wx : Fin (n + 1) → _}
      {wxx : Fin (n + 1) → Fin (n + 1) → _}, IsW12pSobolev p Q w wt wx wxx →
      eLpNorm (fun z => modelOp (fun _ => A) wxx z + wt z - (lam : ℂ) * w z) p
        (volume.restrict Q) ≤ (1 + ENNReal.ofReal C) * wNormH p Q lam w wt wx wxx := by
    intro w wt wx wxx hw
    refine (eLpNorm_resid_le hp1 (inv_nonneg.2 hκ.1.le) hAb hlam0.le
      fun i j => (hw.2.2.2.1 i j).aestronglyMeasurable).trans ?_
    unfold wNormH
    set a := eLpNorm wt p (volume.restrict Q)
    set b := eLpNorm (hessNorm wxx) p (volume.restrict Q)
    set c := ENNReal.ofReal (Real.sqrt lam) * eLpNorm (gradNorm wx) p (volume.restrict Q)
    set e := ENNReal.ofReal lam * eLpNorm w p (volume.restrict Q)
    calc ENNReal.ofReal C * b + a + e = (a + e) + ENNReal.ofReal C * b := by ring
      _ ≤ (a + b + e) + ENNReal.ofReal C * (a + b + e) :=
          add_le_add (by rw [add_right_comm a b e]; exact le_self_add)
            (mul_le_mul_of_nonneg_left (le_add_self.trans le_self_add) zero_le)
      _ = (1 + ENNReal.ofReal C) * (a + b + e) := by ring
      _ ≤ (1 + ENNReal.ofReal C) * (a + b + c + e) :=
          mul_le_mul_of_nonneg_left (add_le_add_left le_self_add e) zero_le
  refine ⟨fun f hf g gt gx hg => ?_, fun w wt wx wxx hw g gt gx hg hB => ?_⟩
  · -- existence
    obtain ⟨wg, wgt, wgx, wgxx, hwg, hBg, -⟩ := hlift T lam hlam g gt gx hg
    obtain ⟨U, Ut, Ux, Uxx, hU, hinv, hres, -⟩ :=
      hHN.1 _ (hf.sub (memLp_resid (A := A) (lam := lam) hwg))
    have hUQ := hU.mono hQH
    refine ⟨wg + U, wgt + Ut, wgx + Ux, wgxx + Uxx, hwg.add hUQ, ?_, ?_⟩
    · filter_upwards [hres] with z hz
      simp only [Pi.sub_apply] at hz
      simp only [Pi.add_apply, modelOp_add]
      linear_combination hz
    · have := hBg.add' (htrace hU hinv)
      convert this using 1
      funext z; simp only [Pi.add_apply]; ring
  · -- the estimate
    obtain ⟨wg, wgt, wgx, wgxx, hwg, hBg, hNg⟩ := hlift T lam hlam g gt gx hg
    set Lw := fun z => modelOp (fun _ => A) wxx z + wt z - (lam : ℂ) * w z
    set Lg := fun z => modelOp (fun _ => A) wgxx z + wgt z - (lam : ℂ) * wg z
    obtain ⟨U, Ut, Ux, Uxx, hU, hinv, hres, -⟩ := hHN.1 _
      ((memLp_resid (A := A) (lam := lam) hw).sub (memLp_resid (A := A) (lam := lam) hwg))
    have hUQ := hU.mono hQH
    have hUest := hHN.2 U Ut Ux Uxx hU hinv
    -- `w = w_g + U` by trace-form uniqueness
    have hz := (hw.sub hwg).sub hUQ
    have hz0 := ae_eq_zero_of_trace hκ hp hp' k hA hlam0 T hz (by
      filter_upwards [hres] with z hz
      simp only [Pi.sub_apply] at hz
      simp only [Pi.sub_apply, HalfSpaceNeumann.modelOp_sub']
      linear_combination -hz) (by
      have := (hB.sub hBg).sub (htrace hU hinv)
      convert this using 1
      funext z; simp only [Pi.sub_apply]; ring)
    have hweq : w =ᵐ[volume.restrict Q] wg + U := by
      filter_upwards [hz0] with z hz
      simp only [Pi.sub_apply, Pi.zero_apply] at hz
      simp only [Pi.add_apply]; linear_combination hz
    have hw' := HalfSpaceNeumann.IsW12pSobolev.congr_ae (hwg.add hUQ) hweq.symm
    obtain ⟨het, -, hexx⟩ := Krylov.IsW12pSobolev.ae_eq hp1 hQo hw hw'
    -- the three terms
    have e1 : eLpNorm wt p (volume.restrict Q) ≤ eLpNorm wgt p (volume.restrict Q) +
        eLpNorm Ut p (volume.restrict Q) := by
      rw [eLpNorm_congr_ae het]; exact eLpNorm_add_le hp1
    have e2 : eLpNorm (hessNorm wxx) p (volume.restrict Q) ≤
        eLpNorm (hessNorm wgxx) p (volume.restrict Q) +
          eLpNorm (hessNorm Uxx) p (volume.restrict Q) := by
      have hae : hessNorm wxx =ᵐ[volume.restrict Q] hessNorm (wgxx + Uxx) := by
        have : ∀ᵐ z ∂volume.restrict Q, ∀ i j, wxx i j z = (wgxx + Uxx) i j z := by
          rw [ae_all_iff]; intro i; rw [ae_all_iff]; intro j; exact hexx i j
        filter_upwards [this] with z hz
        simp only [hessNorm, hz]
      rw [eLpNorm_congr_ae hae]
      refine (eLpNorm_mono_real (Assembly.aestronglyMeasurable_hessNorm fun i j =>
        (hwg.2.2.2.1 i j).aestronglyMeasurable.add (hUQ.2.2.2.1 i j).aestronglyMeasurable)
        fun z => ?_).trans (eLpNorm_add_le hp1)
      rw [Real.norm_of_nonneg (hessNorm_nonneg _ _)]
      exact hessNorm_add_le wgxx Uxx z
    have e3 : ENNReal.ofReal lam * eLpNorm w p (volume.restrict Q) ≤
        ENNReal.ofReal lam * eLpNorm wg p (volume.restrict Q) +
          ENNReal.ofReal lam * eLpNorm U p (volume.restrict Q) := by
      rw [← mul_add, eLpNorm_congr_ae hweq]
      gcongr
      exact eLpNorm_add_le hp1
    -- the residual of `U`
    have hRU : eLpNorm (fun z => modelOp (fun _ => A) Uxx z + Ut z - (lam : ℂ) * U z) p
        (volume.restrict Q) ≤ eLpNorm Lw p (volume.restrict Q) +
          (1 + ENNReal.ofReal C) * wNormH p Q lam wg wgt wgx wgxx := by
      rw [eLpNorm_congr_ae (hres.mono fun z hz => hz)]
      exact (eLpNorm_sub_le hp1).trans (add_le_add le_rfl (hLg hwg))
    -- assemble
    set W := wNormH p Q lam wg wgt wgx wgxx
    set G := gNormH p Q lam g gt gx
    have hW3 : eLpNorm wgt p (volume.restrict Q) + eLpNorm (hessNorm wgxx) p (volume.restrict Q) +
        ENNReal.ofReal lam * eLpNorm wg p (volume.restrict Q) ≤ W := by
      simp only [W, wNormH]; exact add_le_add le_self_add le_rfl
    have hCN : ENNReal.ofReal C ≤ ((C.toNNReal : ℝ≥0) : ℝ≥0∞) := le_of_eq rfl
    calc eLpNorm wt p (volume.restrict Q) + eLpNorm (hessNorm wxx) p (volume.restrict Q) +
          ENNReal.ofReal lam * eLpNorm w p (volume.restrict Q)
        ≤ (eLpNorm wgt p (volume.restrict Q) + eLpNorm (hessNorm wgxx) p (volume.restrict Q) +
            ENNReal.ofReal lam * eLpNorm wg p (volume.restrict Q)) +
          (eLpNorm Ut p (volume.restrict Q) + eLpNorm (hessNorm Uxx) p (volume.restrict Q) +
            ENNReal.ofReal lam * eLpNorm U p (volume.restrict Q)) := by
          calc _ ≤ (eLpNorm wgt p (volume.restrict Q) + eLpNorm Ut p (volume.restrict Q)) +
                (eLpNorm (hessNorm wgxx) p (volume.restrict Q) +
                  eLpNorm (hessNorm Uxx) p (volume.restrict Q)) +
                (ENNReal.ofReal lam * eLpNorm wg p (volume.restrict Q) +
                  ENNReal.ofReal lam * eLpNorm U p (volume.restrict Q)) := by gcongr
            _ = _ := by ring
      _ ≤ W + (N0 : ℝ≥0∞) * (eLpNorm Lw p (volume.restrict Q) + (1 + ENNReal.ofReal C) * W) := by
          gcongr
          exact hUest.trans (by gcongr)
      _ = (N0 : ℝ≥0∞) * eLpNorm Lw p (volume.restrict Q) +
            (1 + (N0 : ℝ≥0∞) * (1 + ENNReal.ofReal C)) * W := by ring
      _ ≤ (N0 : ℝ≥0∞) * eLpNorm Lw p (volume.restrict Q) +
            (1 + (N0 : ℝ≥0∞) * (2 + ((C.toNNReal : ℝ≥0) : ℝ≥0∞))) * ((NL : ℝ≥0∞) * G) := by
          have hfac : (1 : ℝ≥0∞) + ENNReal.ofReal C ≤ 2 + ((C.toNNReal : ℝ≥0) : ℝ≥0∞) :=
            add_le_add (by norm_num) hCN
          exact add_le_add le_rfl (mul_le_mul' (add_le_add le_rfl
            (mul_le_mul_of_nonneg_left hfac zero_le)) hNg)
      _ = (N0 : ℝ≥0∞) * eLpNorm Lw p (volume.restrict Q) +
            ((1 + (N0 : ℝ≥0∞) * (2 + ((C.toNNReal : ℝ≥0) : ℝ≥0∞))) * NL) * G := by ring
      _ ≤ ((N0 : ℝ≥0∞) + (1 + (N0 : ℝ≥0∞) * (2 + ((C.toNNReal : ℝ≥0) : ℝ≥0∞))) * NL) *
              eLpNorm Lw p (volume.restrict Q) +
            ((N0 : ℝ≥0∞) + (1 + (N0 : ℝ≥0∞) * (2 + ((C.toNNReal : ℝ≥0) : ℝ≥0∞))) * NL) * G :=
          add_le_add (mul_le_mul_of_nonneg_right le_self_add zero_le)
            (mul_le_mul_of_nonneg_right le_add_self zero_le)
      _ = (N : ℝ≥0∞) * (eLpNorm Lw p (volume.restrict Q) + G) := by
          simp only [N]; push_cast; ring

end ReactionDiffusionLib.ParabolicOblique.HalfSpaceTrace

end
