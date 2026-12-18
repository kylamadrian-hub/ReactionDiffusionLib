module

public import PaperLib.Analysis.EllipticPDE.Schauder
public import PaperLib.Analysis.ParabolicEllipticSchauder.TimeShift

/-!
# Stationary Embeddings, Topological Direct-Sum Splitting, and Elliptic–Parabolic Intertwining

Building on `PaperLib.Analysis.ParabolicEllipticSchauder.TimeShift` and
`PaperLib.Analysis.EllipticPDE.Schauder`, this module develops stationary spatial embeddings,
slice-trace retractions, idempotent projections, topological direct-sum splittings, and stationary
elliptic–parabolic operator intertwining on closed space-time slabs:

1. **Stationary embeddings and norm comparisons**: injectivity and exact norm preservation of
   `HolderSpace.compSlabSpaceL` on nonempty slabs (`a ≤ b`), stationary embeddings
   `ParabolicC1HolderSpace.ofCkHolderSpaceL` (with sharp two-sided bounds `[1, 2]`),
   `ParabolicC2HolderSpace.ofCkHolderSpaceLI`, `ParabolicC2HolderSpace.ofCkHolderSpaceL` (exact
   isometry), and `ParabolicC2HolderSpace.ofC2HolderSpaceL` (with sharp bounds `[1, 3]`).
2. **Slice projections and topological direct-sum splitting**: the continuous linear retraction
   `spatialTraceL t ∘L ofCkHolderSpaceL = id`, the idempotent projection
   `ParabolicC2HolderSpace.stationaryProjL` (of operator norm `1` when `Nontrivial F`), the
   topological direct-sum decomposition `Submodule.IsTopCompl` into `range ofCkHolderSpaceL` and
   `ker (spatialTraceL t)`, and characterizations of `timeDerivL u = 0`.
3. **Elliptic–parabolic operator intertwining**: on stationary Euclidean fields `ofC2HolderSpaceL v`
   with time-independent coefficients lifted via `HolderSpace.compSlabSpaceL`,
   `euclideanParabolicOperatorL` equals `-HolderSpace.compSlabSpaceL ∘ c2HolderEllipticOperatorL`
   and `euclideanBackwardParabolicOperatorL` equals
   `HolderSpace.compSlabSpaceL ∘ c2HolderEllipticOperatorL`, together with `Nontrivial` instances
   and separating stationary vs. non-stationary witnesses.

## Main declarations

* `TauCeti.HolderSpace.norm_compSlabSpaceL_le`, `TauCeti.HolderSpace.compSlabSpaceL_injective`,
  `TauCeti.HolderSpace.norm_compSlabSpaceL_apply_eq`: norm and injectivity of `compSlabSpaceL`.
* `TauCeti.ParabolicC1HolderSpace.ofCkHolderSpaceL`,
  `TauCeti.ParabolicC1HolderSpace.norm_le_norm_ofCkHolderSpaceL`,
  `TauCeti.ParabolicC1HolderSpace.norm_ofCkHolderSpaceL_apply_le`: order-one stationary embedding
  and sharp `[1, 2]` norm bounds.
* `TauCeti.ParabolicC2HolderSpace.ofCkHolderSpaceLI`,
  `TauCeti.ParabolicC2HolderSpace.ofCkHolderSpaceL`,
  `TauCeti.ParabolicC2HolderSpace.ofC2HolderSpaceL`,
  `TauCeti.ParabolicC2HolderSpace.stationaryProjL`,
  `TauCeti.ParabolicC2HolderSpace.norm_stationaryProjL_eq_one`,
  `TauCeti.ParabolicC2HolderSpace.isTopCompl_range_ofCkHolderSpaceL_ker_spatialTraceL`: order-two
  stationary embeddings, slice projection, and topological direct sum.
* `TauCeti.ParabolicC2HolderSpace.timeDerivL_eq_zero_iff_forall_spatialTrace_eq`,
  `TauCeti.ParabolicC2HolderSpace.timeDerivL_eq_zero_iff_exists_ofCkHolderSpaceL`,
  `TauCeti.ParabolicC2HolderSpace.stationaryProjL_eq_self_iff_timeDerivL_eq_zero`: characterizations
  of vanishing time derivative.
* `TauCeti.ParabolicC2HolderSpace.euclideanParabolicOperatorL_ofC2HolderSpaceL`,
  `TauCeti.ParabolicC2HolderSpace.euclideanBackwardParabolicOperatorL_ofC2HolderSpaceL`,
  `TauCeti.ParabolicC2HolderSpace.euclideanParabolicOperatorL_ofC2HolderSpaceL_eq_iff`: stationary
  intertwining of forward and backward parabolic operators with `PDE.c2HolderEllipticOperatorL`.
-/

public section

noncomputable section

open Set Metric
open scoped NNReal ENNReal BoundedContinuousFunction

namespace TauCeti

/-! ### Slab Hölder Stationary Lifts -/

namespace HolderSpace

open ParabolicSpaceTime

section SlabOperations

variable {α : ℝ≥0} {E F : Type*} [MetricSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Lifting a spatial `α`-Hölder function to any slab `E × [a, b]` does not increase its norm. -/
theorem norm_compSlabSpaceL_apply_le_stationary {a b : ℝ} (f : HolderSpace α E F) :
    ‖compSlabSpaceL (a := a) (b := b) f‖ ≤ ‖f‖ := by
  have heq : compSlabSpaceL (a := a) (b := b) f =
      compLipschitzL (fun p : slab (E := E) a b ↦ (p : ParabolicSpaceTime E).space)
        lipschitzWith_slabSpace f := by ext p; simp
  rw [heq]
  simpa using (compLipschitzL _ lipschitzWith_slabSpace).le_of_opNorm_le
    (norm_compLipschitzL_le_one lipschitzWith_slabSpace) f

/-- The spatial-lifting operator `compSlabSpaceL` has operator norm at most `1`. -/
theorem norm_compSlabSpaceL_le {a b : ℝ} :
    ‖compSlabSpaceL (α := α) (E := E) (Y := F) (a := a) (b := b)‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun f ↦ by
    simpa using norm_compSlabSpaceL_apply_le_stationary f

/-- On a nonempty closed time slab (`a ≤ b`), `compSlabSpaceL` is injective. -/
theorem compSlabSpaceL_injective {a b : ℝ} (hab : a ≤ b) :
    Function.Injective (compSlabSpaceL (α := α) (E := E) (Y := F) (a := a) (b := b)) := by
  intro f g hfg; ext x
  simpa using congrArg (fun h : HolderSpace α (slab (E := E) a b) F ↦
    h (slabMk x ⟨a, left_mem_Icc.mpr hab⟩)) hfg

/-- On a nonempty closed time slab (`a ≤ b`), `compSlabSpaceL` preserves norms exactly. -/
@[simp] theorem norm_compSlabSpaceL_apply_eq {a b : ℝ} (hab : a ≤ b) (f : HolderSpace α E F) :
    ‖compSlabSpaceL (a := a) (b := b) f‖ = ‖f‖ := by
  refine le_antisymm (norm_compSlabSpaceL_apply_le_stationary f) ?_
  let t₀ : Icc a b := ⟨a, left_mem_Icc.mpr hab⟩
  have hlip : LipschitzWith 1 (fun x : E ↦ slabMk x t₀) :=
    LipschitzWith.of_edist_le fun x y ↦ by simp [edist_slabMk]
  have hret : compLipschitzL (fun x : E ↦ slabMk x t₀) hlip
      (compSlabSpaceL (a := a) (b := b) f) = f := by ext x; simp
  calc ‖f‖ = ‖compLipschitzL (fun x : E ↦ slabMk x t₀) hlip
        (compSlabSpaceL (a := a) (b := b) f)‖ := by rw [hret]
    _ ≤ ‖compSlabSpaceL (a := a) (b := b) f‖ := by
      simpa using (compLipschitzL (fun x : E ↦ slabMk x t₀) hlip).le_of_opNorm_le
        (norm_compLipschitzL_le_one hlip) _

end SlabOperations

end HolderSpace

/-! ### Order-One Stationary Embeddings -/

namespace ParabolicC1HolderSpace

open ParabolicSpaceTime

section StationaryEmbedding

variable {α : ℝ≥0} {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {a b : ℝ}

private local instance instNormedAddCommGroupBCFMultilinear1 (n : ℕ) :
    NormedAddCommGroup (E →ᵇ (E [×n]→L[ℝ] F)) := inferInstance

private def ofC1Aux (v : C1HolderSpace α E F) : ParabolicC1HolderSpace α E F a b :=
  let u := v.toBoundedContinuousFunction.compContinuous ⟨_, lipschitzWith_slabSpace.continuous⟩
  have ht0 : timeEHolderNorm ((1 + α) / 2) (u : slab (E := E) a b → F) = 0 :=
    le_antisymm (timeEHolderNorm_le_iff.mpr fun x t s ↦ by simp [u]) zero_le
  mk u (HolderSpace.compSlabSpaceL v.fderiv)
    (fun t x ↦ by simpa [u] using v.hasFDerivAt x)
    (by rw [ht0]; exact ENNReal.zero_lt_top)

private theorem ofC1Aux_apply (v : C1HolderSpace α E F) (p : slab (E := E) a b) :
    ofC1Aux v p = v (p : ParabolicSpaceTime E).space := by
  rw [ofC1Aux, mk_apply]; simp

private theorem norm_ofC1Aux_equiv_le (g : CkHolderSpace 1 α E F) :
    ‖ofC1Aux (a := a) (b := b) (CkHolderSpace.equivC1HolderSpaceCLE g)‖ ≤ 2 * ‖g‖ := by
  let v := CkHolderSpace.equivC1HolderSpaceCLE g
  set u := v.toBoundedContinuousFunction.compContinuous
    ⟨fun p : slab (E := E) a b ↦ (p : ParabolicSpaceTime E).space,
      lipschitzWith_slabSpace.continuous⟩
  have ht0 : timeEHolderNorm ((1 + α) / 2) (u : slab (E := E) a b → F) = 0 :=
    le_antisymm (timeEHolderNorm_le_iff.mpr fun x t s ↦ by simp [u]) zero_le
  have hmk := norm_mk_le u (HolderSpace.compSlabSpaceL v.fderiv)
    (fun t x ↦ by simpa [u] using v.hasFDerivAt x) (by rw [ht0]; exact ENNReal.zero_lt_top)
  have htr : (timeEHolderNorm ((1 + α) / 2) (u : slab (E := E) a b → F)).toReal = 0 := by
    rw [ht0, ENNReal.toReal_zero]
  have hu : ‖u‖ ≤ ‖g.iteratedFDeriv 0‖ :=
    (BoundedContinuousFunction.norm_compContinuous_le _ _).trans
      ((BoundedContinuousFunction.norm_le (norm_nonneg (g.iteratedFDeriv 0))).mpr fun x ↦ by
        rw [v.toBoundedContinuousFunction_apply, CkHolderSpace.equivC1HolderSpaceCLE_apply]
        exact CkHolderSpace.norm_apply_le_iteratedFDeriv_zero g x)
  have hf_eq : v.fderiv =
      HolderSpace.compLeftLIE (continuousMultilinearCurryFin1 ℝ E F) g.iteratedFDerivHolder := by
    ext x w
    rw [← C1HolderSpace.fderiv_eq, CkHolderSpace.equivC1HolderSpaceCLE_def,
      HolderSpace.compLeftLIE_apply, CkHolderSpace.iteratedFDerivHolder_apply,
      continuousMultilinearCurryFin1_apply, iteratedFDeriv_one_apply]
    simp
  have hux : ‖HolderSpace.compSlabSpaceL (a := a) (b := b) v.fderiv‖ ≤
      ‖g.iteratedFDeriv 1‖ + nnHolderNorm α (_root_.iteratedFDeriv ℝ 1 g) := by
    refine (HolderSpace.norm_compSlabSpaceL_apply_le_stationary _).trans ?_
    rw [hf_eq, HolderSpace.norm_compLeftLIE, HolderSpace.norm_def,
      HolderSpace.coe_toBoundedContinuousFunction, CkHolderSpace.coe_iteratedFDerivHolder,
      CkHolderSpace.toBoundedContinuousFunction_iteratedFDerivHolder]; rfl
  have hg := CkHolderSpace.norm_eq g; rw [Fin.sum_univ_two] at hg
  rw [ofC1Aux]
  linarith [norm_nonneg (g.iteratedFDeriv 1),
    NNReal.coe_nonneg (nnHolderNorm α (_root_.iteratedFDeriv ℝ 1 g))]

/-- Stationary embedding `g ↦ ((x, t) ↦ g x)` of `CkHolderSpace 1 α E F` into
`ParabolicC1HolderSpace α E F a b`, with operator norm at most `2`. -/
def ofCkHolderSpaceL : CkHolderSpace 1 α E F →L[ℝ] ParabolicC1HolderSpace α E F a b :=
  LinearMap.mkContinuous
    { toFun g := ofC1Aux (CkHolderSpace.equivC1HolderSpaceCLE g)
      map_add' f g := by ext p; simp [ofC1Aux_apply]
      map_smul' c f := by ext p; simp [ofC1Aux_apply] }
    2 norm_ofC1Aux_equiv_le

private theorem ofCkHolderSpaceL_eq_aux (g : CkHolderSpace 1 α E F) :
    ofCkHolderSpaceL (a := a) (b := b) g = ofC1Aux (CkHolderSpace.equivC1HolderSpaceCLE g) := by rfl

/-- Definitional unfolding of `ofCkHolderSpaceL` as the time-independent lift `p ↦ g p.space`. -/
theorem ofCkHolderSpaceL_def (g : CkHolderSpace 1 α E F) :
    (ofCkHolderSpaceL (a := a) (b := b) g : slab (E := E) a b → F) =
      fun p : slab (E := E) a b ↦ g (p : ParabolicSpaceTime E).space :=
  funext fun p ↦ by rw [ofCkHolderSpaceL_eq_aux, ofC1Aux_apply]; simp

/-- Pointwise evaluation of `ofCkHolderSpaceL g` at a slab point `p`. -/
@[simp, grind =] theorem ofCkHolderSpaceL_apply (g : CkHolderSpace 1 α E F)
    (p : slab (E := E) a b) :
    ofCkHolderSpaceL (a := a) (b := b) g p = g (p : ParabolicSpaceTime E).space :=
  congrFun (ofCkHolderSpaceL_def g) p

/-- The spatial Fréchet derivative of `ofCkHolderSpaceL g` at `p` equals `fderiv ℝ g p.space`. -/
@[simp] theorem spatialFDerivL_ofCkHolderSpaceL (g : CkHolderSpace 1 α E F)
    (p : slab (E := E) a b) :
    spatialFDerivL (ofCkHolderSpaceL (a := a) (b := b) g) p =
      fderiv ℝ g (p : ParabolicSpaceTime E).space := by
  rw [ofCkHolderSpaceL_eq_aux, ofC1Aux, spatialFDerivL_mk, HolderSpace.compSlabSpaceL_apply,
    ← C1HolderSpace.fderiv_eq, CkHolderSpace.equivC1HolderSpaceCLE_def]

/-- Every spatial trace of `ofCkHolderSpaceL g` recovers `g`. -/
@[simp] theorem spatialTrace_ofCkHolderSpaceL (g : CkHolderSpace 1 α E F) (t : Icc a b) :
    (ofCkHolderSpaceL (a := a) (b := b) g).spatialTrace t = g := by ext x; simp

/-- `spatialTraceL t` is a continuous linear retraction of `ofCkHolderSpaceL`. -/
@[simp] theorem spatialTraceL_comp_ofCkHolderSpaceL (t : Icc a b) :
    (spatialTraceL t).comp (ofCkHolderSpaceL (α := α) (E := E) (F := F) (a := a) (b := b)) =
      ContinuousLinearMap.id ℝ (CkHolderSpace 1 α E F) := by ext g x; simp

/-- On a nonempty slab (`a ≤ b`), `‖g‖ ≤ ‖ofCkHolderSpaceL g‖`. -/
theorem norm_le_norm_ofCkHolderSpaceL (hab : a ≤ b) (g : CkHolderSpace 1 α E F) :
    ‖g‖ ≤ ‖ofCkHolderSpaceL (a := a) (b := b) g‖ := by
  let t₀ : Icc a b := ⟨a, left_mem_Icc.mpr hab⟩
  calc ‖g‖ = ‖(ofCkHolderSpaceL (a := a) (b := b) g).spatialTrace t₀‖ := by simp
    _ ≤ ‖ofCkHolderSpaceL (a := a) (b := b) g‖ := norm_spatialTrace_le _ t₀

/-- Stationary lift into `ParabolicC1HolderSpace` increases the `CkHolderSpace 1` norm by at most
a factor of `2`. -/
theorem norm_ofCkHolderSpaceL_apply_le (g : CkHolderSpace 1 α E F) :
    ‖ofCkHolderSpaceL (a := a) (b := b) g‖ ≤ 2 * ‖g‖ := by
  rw [ofCkHolderSpaceL_eq_aux]
  exact norm_ofC1Aux_equiv_le g

/-- On a nonempty slab (`a ≤ b`), `ParabolicC1HolderSpace.ofCkHolderSpaceL` is injective. -/
theorem ofCkHolderSpaceL_injective (hab : a ≤ b) :
    Function.Injective (ofCkHolderSpaceL (α := α) (E := E) (F := F) (a := a) (b := b)) := by
  intro f g hfg; ext x
  simpa using congrArg (fun u : ParabolicC1HolderSpace α E F a b ↦
    u (slabMk x ⟨a, left_mem_Icc.mpr hab⟩)) hfg

/-- On a nonempty slab (`a ≤ b`) with nontrivial target `F`, `ParabolicC1HolderSpace α E F a b`
is nontrivial. -/
theorem nontrivial_of_le [Nontrivial F] (hab : a ≤ b) :
    Nontrivial (ParabolicC1HolderSpace α E F a b) :=
  (ofCkHolderSpaceL_injective (α := α) (E := E) (F := F) hab).nontrivial

/-- Typeclass instance for `Nontrivial (ParabolicC1HolderSpace α E F a b)` under `Fact (a ≤ b)`. -/
instance instNontrivial [Nontrivial F] [Fact (a ≤ b)] :
    Nontrivial (ParabolicC1HolderSpace α E F a b) := nontrivial_of_le Fact.out

end StationaryEmbedding

end ParabolicC1HolderSpace

/-! ### Stationary Embeddings and Direct-Sum Splitting on `ParabolicC2HolderSpace` -/

namespace ParabolicC2HolderSpace

open ParabolicSpaceTime

section StationarySplitting

variable {α : ℝ≥0} {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {a b : ℝ} {hab : a < b}

private local instance instNormedAddCommGroupBCFMultilinear2 (n : ℕ) :
    NormedAddCommGroup (E →ᵇ (E [×n]→L[ℝ] F)) := inferInstance

private def ofC2Aux (hab : a < b) (v : C2HolderSpace α E F) :
    ParabolicC2HolderSpace α E F hab :=
  mk (v.toBoundedContinuousFunction.compContinuous ⟨_, lipschitzWith_slabSpace.continuous⟩)
    (v.fderiv.compContinuous ⟨_, lipschitzWith_slabSpace.continuous⟩)
    (HolderSpace.compSlabSpaceL v.secondFDeriv) 0
    (fun t x ↦ by simpa using v.hasFDerivAt x)
    (fun t x ↦ by simpa using v.hasFDerivAt_fderiv x)
    (fun x t ↦ by
      simpa [timeExtension_def] using hasDerivWithinAt_const (t : ℝ) (Icc a b) (v x))

private theorem ofC2Aux_apply (hab : a < b) (v : C2HolderSpace α E F) (p : slab (E := E) a b) :
    ofC2Aux hab v p = v (p : ParabolicSpaceTime E).space := by
  rw [ofC2Aux, mk_apply]; simp

private def ofCkHolderAux (hab : a < b) (g : CkHolderSpace 2 α E F) :
    ParabolicC2HolderSpace α E F hab :=
  ofC2Aux hab (CkHolderSpace.equivC2HolderSpaceCLE g)

private theorem ofCkHolderAux_apply (hab : a < b) (g : CkHolderSpace 2 α E F)
    (p : slab (E := E) a b) :
    ofCkHolderAux hab g p = g (p : ParabolicSpaceTime E).space := by
  rw [ofCkHolderAux, ofC2Aux_apply, CkHolderSpace.equivC2HolderSpaceCLE_apply]

private theorem norm_ofCkHolderAux_eq (hab : a < b) (g : CkHolderSpace 2 α E F) :
    ‖ofCkHolderAux hab g‖ = ‖g‖ := by
  set v := CkHolderSpace.equivC2HolderSpaceCLE g
  have hcoe : (v : E → F) = g := CkHolderSpace.equivC2HolderSpaceCLE_def g
  refine le_antisymm ?_ ?_
  · rw [ofCkHolderAux, ofC2Aux, norm_eq, valueL_mk, spatialFDerivL_mk, spatialSecondFDerivL_mk,
      timeDerivL_mk, norm_zero, add_zero]
    have h0 : ‖v.toBoundedContinuousFunction.compContinuous
        ⟨_, (lipschitzWith_slabSpace (a := a) (b := b)).continuous⟩‖ ≤ ‖g.iteratedFDeriv 0‖ :=
      (BoundedContinuousFunction.norm_compContinuous_le _ _).trans
        ((BoundedContinuousFunction.norm_le (norm_nonneg _)).mpr fun x ↦ by
          rw [v.toBoundedContinuousFunction_apply, hcoe]
          exact CkHolderSpace.norm_apply_le_iteratedFDeriv_zero g x)
    have h1 : ‖v.fderiv.compContinuous
        ⟨_, (lipschitzWith_slabSpace (a := a) (b := b)).continuous⟩‖ ≤ ‖g.iteratedFDeriv 1‖ :=
      (BoundedContinuousFunction.norm_compContinuous_le _ _).trans
        ((BoundedContinuousFunction.norm_le (norm_nonneg _)).mpr fun x ↦ by
          rw [← v.fderiv_eq, hcoe]; exact CkHolderSpace.norm_fderiv_le_iteratedFDeriv_one g x)
    have hsec_fun : (v.secondFDeriv : E → E →L[ℝ] E →L[ℝ] F) = fderiv ℝ (fderiv ℝ g) :=
      funext fun x ↦ by rw [← v.fderiv_fderiv_eq, ← v.fderiv_eq_fderiv, hcoe]
    have h2 : ‖HolderSpace.compSlabSpaceL (a := a) (b := b) v.secondFDeriv‖ ≤
        ‖g.iteratedFDeriv 2‖ + nnHolderNorm α (_root_.iteratedFDeriv ℝ 2 g) :=
      (HolderSpace.norm_compSlabSpaceL_apply_le_stationary _).trans
        (HolderSpace.norm_le_of_norm_le_of_holderWith (norm_nonneg _)
          (fun x ↦ by
            rw [hsec_fun]; exact CkHolderSpace.norm_fderiv_fderiv_le_iteratedFDeriv_two g x)
          (by rw [hsec_fun]; exact CkHolderSpace.holderWith_fderiv_fderiv g))
    have hg := CkHolderSpace.norm_eq g; rw [Fin.sum_univ_three] at hg; linarith
  · have htr : (ofCkHolderAux hab g).spatialTrace ⟨a, left_mem_Icc.mpr hab.le⟩ = g := by
      ext x; simp [ofCkHolderAux_apply]
    calc ‖g‖ = ‖(ofCkHolderAux hab g).spatialTrace ⟨a, left_mem_Icc.mpr hab.le⟩‖ := by rw [htr]
      _ ≤ ‖ofCkHolderAux hab g‖ :=
        norm_spatialTrace_le (ofCkHolderAux hab g) ⟨a, left_mem_Icc.mpr hab.le⟩

/-- Isometric stationary embedding `g ↦ ((x, t) ↦ g x)` of `CkHolderSpace 2 α E F` into
`ParabolicC2HolderSpace α E F hab`, with `timeDerivL = 0`. -/
def ofCkHolderSpaceLI : CkHolderSpace 2 α E F →ₗᵢ[ℝ] ParabolicC2HolderSpace α E F hab where
  toFun := ofCkHolderAux hab
  map_add' f g := by ext p; simp [ofCkHolderAux_apply]
  map_smul' c f := by ext p; simp [ofCkHolderAux_apply]
  norm_map' := norm_ofCkHolderAux_eq hab

private theorem ofCkHolderSpaceLI_eq_aux (g : CkHolderSpace 2 α E F) :
    ofCkHolderSpaceLI (hab := hab) g = ofCkHolderAux hab g := by rfl

/-- Definitional unfolding of `ofCkHolderSpaceLI` as the time-independent lift `p ↦ g p.space`. -/
theorem ofCkHolderSpaceLI_def (g : CkHolderSpace 2 α E F) :
    (ofCkHolderSpaceLI (hab := hab) g : slab (E := E) a b → F) =
      fun p : slab (E := E) a b ↦ g (p : ParabolicSpaceTime E).space :=
  funext (ofCkHolderAux_apply hab g)

/-- Pointwise evaluation of `ofCkHolderSpaceLI g` at a slab point `p`. -/
@[simp, grind =] theorem ofCkHolderSpaceLI_apply (g : CkHolderSpace 2 α E F)
    (p : slab (E := E) a b) :
    ofCkHolderSpaceLI (hab := hab) g p = g (p : ParabolicSpaceTime E).space := by
  rw [ofCkHolderSpaceLI_eq_aux, ofCkHolderAux_apply]

/-- Stationary embedding `g ↦ ((x, t) ↦ g x)` as a continuous `ℝ`-linear map from
`CkHolderSpace 2 α E F` to `ParabolicC2HolderSpace α E F hab`. -/
def ofCkHolderSpaceL : CkHolderSpace 2 α E F →L[ℝ] ParabolicC2HolderSpace α E F hab :=
  (ofCkHolderSpaceLI (hab := hab)).toContinuousLinearMap

private theorem ofCkHolderSpaceL_eq_aux (g : CkHolderSpace 2 α E F) :
    ofCkHolderSpaceL (hab := hab) g = ofCkHolderAux hab g := by rfl

/-- Definitional unfolding of `ofCkHolderSpaceL` as `ofCkHolderSpaceLI.toContinuousLinearMap`. -/
theorem ofCkHolderSpaceL_def :
    ofCkHolderSpaceL (α := α) (E := E) (F := F) (hab := hab) =
      (ofCkHolderSpaceLI (hab := hab)).toContinuousLinearMap := by rfl

/-- Pointwise evaluation of `ofCkHolderSpaceL g` at a slab point `p`. -/
@[simp, grind =] theorem ofCkHolderSpaceL_apply (g : CkHolderSpace 2 α E F)
    (p : slab (E := E) a b) :
    ofCkHolderSpaceL (hab := hab) g p = g (p : ParabolicSpaceTime E).space := by
  rw [ofCkHolderSpaceL_eq_aux, ofCkHolderAux_apply]

/-- The first spatial Fréchet derivative of `ofCkHolderSpaceL g` at `p` equals
`fderiv ℝ g p.space`. -/
@[simp] theorem spatialFDerivL_ofCkHolderSpaceL (g : CkHolderSpace 2 α E F)
    (p : slab (E := E) a b) :
    spatialFDerivL (ofCkHolderSpaceL (hab := hab) g) p =
      fderiv ℝ g (p : ParabolicSpaceTime E).space := by
  rw [ofCkHolderSpaceL_eq_aux, ofCkHolderAux, ofC2Aux, spatialFDerivL_mk,
    BoundedContinuousFunction.compContinuous_apply, ContinuousMap.coe_mk, ← C2HolderSpace.fderiv_eq,
    CkHolderSpace.equivC2HolderSpaceCLE_def]

/-- The second spatial Fréchet derivative of `ofCkHolderSpaceL g` at `p` equals
`fderiv ℝ (fderiv ℝ g) p.space`. -/
@[simp] theorem spatialSecondFDerivL_ofCkHolderSpaceL (g : CkHolderSpace 2 α E F)
    (p : slab (E := E) a b) :
    spatialSecondFDerivL (ofCkHolderSpaceL (hab := hab) g) p =
      fderiv ℝ (fderiv ℝ g) (p : ParabolicSpaceTime E).space := by
  rw [ofCkHolderSpaceL_eq_aux, ofCkHolderAux, ofC2Aux, spatialSecondFDerivL_mk,
    HolderSpace.compSlabSpaceL_apply, ← C2HolderSpace.fderiv_fderiv_eq,
    ← C2HolderSpace.fderiv_eq_fderiv, CkHolderSpace.equivC2HolderSpaceCLE_def]

/-- The time derivative of the stationary lift `ofCkHolderSpaceL g` vanishes identically. -/
@[simp] theorem timeDerivL_ofCkHolderSpaceL (g : CkHolderSpace 2 α E F) :
    timeDerivL (ofCkHolderSpaceL (hab := hab) g) = 0 := by
  rw [ofCkHolderSpaceL_eq_aux, ofCkHolderAux, ofC2Aux, timeDerivL_mk]

/-- `ofCkHolderSpaceL` preserves norms exactly (`‖ofCkHolderSpaceL g‖ = ‖g‖`). -/
@[simp] theorem norm_ofCkHolderSpaceL_apply (g : CkHolderSpace 2 α E F) :
    ‖ofCkHolderSpaceL (hab := hab) g‖ = ‖g‖ := by
  rw [ofCkHolderSpaceL_eq_aux, norm_ofCkHolderAux_eq]

/-- `ofCkHolderSpaceL` has operator norm at most `1`. -/
theorem norm_ofCkHolderSpaceL_le :
    ‖ofCkHolderSpaceL (α := α) (E := E) (F := F) (hab := hab)‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun g ↦ by simp

/-- `ofCkHolderSpaceL` is injective. -/
theorem ofCkHolderSpaceL_injective :
    Function.Injective (ofCkHolderSpaceL (α := α) (E := E) (F := F) (hab := hab)) := by
  intro f g hfg; ext x
  simpa using congrArg (fun u : ParabolicC2HolderSpace α E F hab ↦
    u (slabMk x ⟨a, left_mem_Icc.mpr hab.le⟩)) hfg

/-- Every spatial trace of `ofCkHolderSpaceL g` recovers `g`. -/
@[simp] theorem spatialTrace_ofCkHolderSpaceL (g : CkHolderSpace 2 α E F) (t : Icc a b) :
    (ofCkHolderSpaceL (hab := hab) g).spatialTrace t = g := by ext x; simp

/-- `spatialTraceL t` is a continuous linear retraction of `ofCkHolderSpaceL`. -/
@[simp] theorem spatialTraceL_comp_ofCkHolderSpaceL (t : Icc a b) :
    (spatialTraceL t).comp (ofCkHolderSpaceL (α := α) (E := E) (F := F) (hab := hab)) =
      ContinuousLinearMap.id ℝ (CkHolderSpace 2 α E F) := by ext g x; simp

/-- Idempotent continuous linear stationary projection `u ↦ ((x, s) ↦ u (x, t))` onto
`ker timeDerivL`, obtained as `ofCkHolderSpaceL ∘L spatialTraceL t`. -/
def stationaryProjL (t : Icc a b) :
    ParabolicC2HolderSpace α E F hab →L[ℝ] ParabolicC2HolderSpace α E F hab :=
  (ofCkHolderSpaceL (hab := hab)).comp (spatialTraceL t)

private theorem stationaryProjL_eq (t : Icc a b) (u : ParabolicC2HolderSpace α E F hab) :
    stationaryProjL t u = ofCkHolderSpaceL (hab := hab) (spatialTraceL t u) := by rfl

/-- Definitional unfolding of `stationaryProjL t` as `ofCkHolderSpaceL ∘L spatialTraceL t`. -/
theorem stationaryProjL_def (t : Icc a b) :
    stationaryProjL (α := α) (E := E) (F := F) (hab := hab) t =
      (ofCkHolderSpaceL (hab := hab)).comp (spatialTraceL t) := by rfl

/-- Pointwise evaluation of `stationaryProjL t u` at a slab point `p`. -/
@[simp, grind =] theorem stationaryProjL_apply (t : Icc a b)
    (u : ParabolicC2HolderSpace α E F hab) (p : slab (E := E) a b) :
    stationaryProjL t u p = u (slabMk (p : ParabolicSpaceTime E).space t) := by
  rw [stationaryProjL_eq, ofCkHolderSpaceL_apply, spatialTraceL_apply, spatialTrace_apply]

/-- The time derivative of `stationaryProjL t u` vanishes identically. -/
@[simp] theorem timeDerivL_stationaryProjL (t : Icc a b) (u : ParabolicC2HolderSpace α E F hab) :
    timeDerivL (stationaryProjL t u) = 0 := by
  rw [stationaryProjL_eq, timeDerivL_ofCkHolderSpaceL]

/-- Every spatial trace of `stationaryProjL t u` equals `u.spatialTrace t`. -/
@[simp] theorem spatialTrace_stationaryProjL (t s : Icc a b)
    (u : ParabolicC2HolderSpace α E F hab) :
    (stationaryProjL t u).spatialTrace s = u.spatialTrace t := by
  rw [stationaryProjL_eq, spatialTrace_ofCkHolderSpaceL, spatialTraceL_apply]

/-- `stationaryProjL t` fixes every stationary lift `ofCkHolderSpaceL g`. -/
@[simp] theorem stationaryProjL_ofCkHolderSpaceL (t : Icc a b) (g : CkHolderSpace 2 α E F) :
    stationaryProjL t (ofCkHolderSpaceL (hab := hab) g) = ofCkHolderSpaceL (hab := hab) g := by
  rw [stationaryProjL_eq, spatialTraceL_apply, spatialTrace_ofCkHolderSpaceL]

/-- `stationaryProjL` is idempotent on `ParabolicC2HolderSpace`. -/
@[simp] theorem stationaryProjL_comp_stationaryProjL (t : Icc a b) :
    (stationaryProjL (α := α) (E := E) (F := F) (hab := hab) t).comp (stationaryProjL t) =
      stationaryProjL t := by ext u p; simp

/-- Every stationary projection `stationaryProjL t` has operator norm at most `1`. -/
theorem norm_stationaryProjL_le_one (t : Icc a b) :
    ‖stationaryProjL (α := α) (E := E) (F := F) (hab := hab) t‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun u ↦ by
    rw [one_mul, stationaryProjL_eq, norm_ofCkHolderSpaceL_apply, spatialTraceL_apply]
    exact norm_spatialTrace_le u t

/-- When `F` is nontrivial, `stationaryProjL t` has operator norm equal to `1`. -/
@[simp] theorem norm_stationaryProjL_eq_one [Nontrivial F] (t : Icc a b) :
    ‖stationaryProjL (α := α) (E := E) (F := F) (hab := hab) t‖ = 1 := by
  refine le_antisymm (norm_stationaryProjL_le_one t) ?_
  obtain ⟨y, hy⟩ := exists_ne (0 : F)
  have hy_pos : 0 < ‖y‖ := norm_pos_iff.mpr hy
  let u : ParabolicC2HolderSpace α E F hab := const y
  have hu_pos : 0 < ‖u‖ := by
    have hp : ‖y‖ ≤ ‖valueL u‖ := by simpa [u] using (valueL u).norm_coe_le_norm (slabMk (0 : E) t)
    exact hy_pos.trans_le (hp.trans (norm_valueL_le u))
  have hfix : stationaryProjL t u = u := by ext p; simp [u]
  have hle := (stationaryProjL t).le_opNorm u
  rw [hfix] at hle; exact (le_mul_iff_one_le_left hu_pos).mp hle

/-- Topological direct-sum decomposition `C_b^{2+α,1+α/2} = range(ofCkHolderSpaceL) ⊕ ker(tr_t)`. -/
theorem isTopCompl_range_ofCkHolderSpaceL_ker_spatialTraceL (t : Icc a b) :
    Submodule.IsTopCompl
      (LinearMap.range (ofCkHolderSpaceL (α := α) (E := E) (F := F) (hab := hab) :
        CkHolderSpace 2 α E F →ₗ[ℝ] ParabolicC2HolderSpace α E F hab))
      (LinearMap.ker (spatialTraceL (α := α) (E := E) (F := F) (hab := hab) t :
        ParabolicC2HolderSpace α E F hab →ₗ[ℝ] CkHolderSpace 2 α E F)) :=
  (ofCkHolderSpaceL (α := α) (E := E) (F := F) (hab := hab)).isTopCompl_range_ker_of_leftInverse
    (spatialTraceL t) fun g ↦ by simp

/-- `timeDerivL u = 0` holds if and only if all spatial traces `u.spatialTrace t` coincide across
`t ∈ [a, b]`. -/
theorem timeDerivL_eq_zero_iff_forall_spatialTrace_eq (u : ParabolicC2HolderSpace α E F hab) :
    timeDerivL u = 0 ↔ ∀ t s : Icc a b, u.spatialTrace t = u.spatialTrace s := by
  constructor
  · intro hu t s; ext x; simp only [spatialTrace_apply]
    have hd : ∀ τ ∈ Icc a b,
        HasFDerivWithinAt (timeExtension hab.le u x) (0 : ℝ →L[ℝ] F) (Icc a b) τ := fun τ hτ ↦ by
      have h1 := u.hasTimeDerivWithinAt x ⟨τ, hτ⟩
      rw [hu, HolderSpace.zero_apply] at h1; simpa using h1.hasFDerivWithinAt
    have hdiff : DifferentiableOn ℝ (timeExtension hab.le u x) (Icc a b) :=
      fun τ hτ ↦ (hd τ hτ).differentiableWithinAt
    have hf0 : ∀ τ ∈ Icc a b, fderivWithin ℝ (timeExtension hab.le u x) (Icc a b) τ = 0 :=
      fun τ hτ ↦ (hd τ hτ).fderivWithin (uniqueDiffOn_Icc hab τ hτ)
    simpa only [timeExtension_of_mem] using
      (convex_Icc a b).is_const_of_fderivWithin_eq_zero hdiff hf0 t.2 s.2
  · intro hconst
    have heq : stationaryProjL ⟨a, left_mem_Icc.mpr hab.le⟩ u = u := by
      ext p; obtain ⟨x, t, rfl⟩ : ∃ x t, slabMk x t = p := ⟨_, _, slabMk_space_slabTime p⟩
      simpa using congrArg (fun g : CkHolderSpace 2 α E F ↦ g x)
        (hconst ⟨a, left_mem_Icc.mpr hab.le⟩ t)
    rw [← heq, timeDerivL_stationaryProjL]

/-- `timeDerivL u = 0` holds if and only if `u` lies in the range of `ofCkHolderSpaceL`. -/
theorem timeDerivL_eq_zero_iff_exists_ofCkHolderSpaceL (u : ParabolicC2HolderSpace α E F hab) :
    timeDerivL u = 0 ↔ ∃ g : CkHolderSpace 2 α E F, ofCkHolderSpaceL (hab := hab) g = u := by
  constructor
  · intro hu
    have htr := (timeDerivL_eq_zero_iff_forall_spatialTrace_eq u).mp hu
    refine ⟨u.spatialTrace ⟨a, left_mem_Icc.mpr hab.le⟩, ?_⟩
    ext p; obtain ⟨x, t, rfl⟩ : ∃ x t, slabMk x t = p := ⟨_, _, slabMk_space_slabTime p⟩
    simpa using congrArg (fun g : CkHolderSpace 2 α E F ↦ g x)
      (htr ⟨a, left_mem_Icc.mpr hab.le⟩ t)
  · rintro ⟨g, rfl⟩; exact timeDerivL_ofCkHolderSpaceL g

/-- `stationaryProjL t u = u` holds if and only if `timeDerivL u = 0`. -/
theorem stationaryProjL_eq_self_iff_timeDerivL_eq_zero (t : Icc a b)
    (u : ParabolicC2HolderSpace α E F hab) :
    stationaryProjL t u = u ↔ timeDerivL u = 0 := by
  refine ⟨fun h ↦ by rw [← h, timeDerivL_stationaryProjL], fun hu ↦ ?_⟩
  have htr := (timeDerivL_eq_zero_iff_forall_spatialTrace_eq u).mp hu
  ext p; obtain ⟨x, s, rfl⟩ : ∃ x s, slabMk x s = p := ⟨_, _, slabMk_space_slabTime p⟩
  simpa using congrArg (fun g : CkHolderSpace 2 α E F ↦ g x) (htr t s)

/-- Continuous linear stationary embedding `v ↦ ((x, t) ↦ v x)` from `C2HolderSpace α E F` into
`ParabolicC2HolderSpace α E F hab` via `ofCkHolderSpaceL ∘L equivC2HolderSpaceCLE.symm`. -/
def ofC2HolderSpaceL : C2HolderSpace α E F →L[ℝ] ParabolicC2HolderSpace α E F hab :=
  (ofCkHolderSpaceL (hab := hab)).comp
    (CkHolderSpace.equivC2HolderSpaceCLE (α := α) (E := E) (F := F)).symm.toContinuousLinearMap

private theorem ofC2HolderSpaceL_eq (v : C2HolderSpace α E F) :
    ofC2HolderSpaceL (hab := hab) v =
      ofCkHolderSpaceL (hab := hab) (CkHolderSpace.equivC2HolderSpaceCLE.symm v) := by rfl

/-- Definitional unfolding of `ofC2HolderSpaceL` as
`ofCkHolderSpaceL ∘L CkHolderSpace.equivC2HolderSpaceCLE.symm`. -/
theorem ofC2HolderSpaceL_def :
    ofC2HolderSpaceL (α := α) (E := E) (F := F) (hab := hab) =
      (ofCkHolderSpaceL (hab := hab)).comp
        ((CkHolderSpace.equivC2HolderSpaceCLE (α := α) (E := E) (F := F)).symm :
          C2HolderSpace α E F →L[ℝ] CkHolderSpace 2 α E F) := by rfl

/-- Pointwise evaluation of `ofC2HolderSpaceL v` at a slab point `p`. -/
@[simp, grind =] theorem ofC2HolderSpaceL_apply (v : C2HolderSpace α E F)
    (p : slab (E := E) a b) :
    ofC2HolderSpaceL (hab := hab) v p = v (p : ParabolicSpaceTime E).space := by
  rw [ofC2HolderSpaceL_eq, ofCkHolderSpaceL_apply, CkHolderSpace.equivC2HolderSpaceCLE_symm_apply]

/-- The first spatial Fréchet derivative of `ofC2HolderSpaceL v` at `p` equals
`v.fderiv p.space`. -/
@[simp] theorem spatialFDerivL_ofC2HolderSpaceL (v : C2HolderSpace α E F)
    (p : slab (E := E) a b) :
    spatialFDerivL (ofC2HolderSpaceL (hab := hab) v) p =
      v.fderiv (p : ParabolicSpaceTime E).space := by
  have hcoe : ((CkHolderSpace.equivC2HolderSpaceCLE.symm v : CkHolderSpace 2 α E F) : E → F) =
      (v : E → F) := funext fun x ↦ CkHolderSpace.equivC2HolderSpaceCLE_symm_apply v x
  rw [ofC2HolderSpaceL_eq, spatialFDerivL_ofCkHolderSpaceL, hcoe, v.fderiv_eq]

/-- The second spatial Fréchet derivative of `ofC2HolderSpaceL v` is the stationary lift of
`v.secondFDeriv`. -/
@[simp] theorem spatialSecondFDerivL_ofC2HolderSpaceL (v : C2HolderSpace α E F) :
    spatialSecondFDerivL (ofC2HolderSpaceL (hab := hab) v) =
      HolderSpace.compSlabSpaceL v.secondFDeriv := by
  apply HolderSpace.ext; intro p
  have hcoe : ((CkHolderSpace.equivC2HolderSpaceCLE.symm v : CkHolderSpace 2 α E F) : E → F) =
      (v : E → F) := funext fun x ↦ CkHolderSpace.equivC2HolderSpaceCLE_symm_apply v x
  rw [ofC2HolderSpaceL_eq, spatialSecondFDerivL_ofCkHolderSpaceL, HolderSpace.compSlabSpaceL_apply,
    hcoe, v.fderiv_eq_fderiv, v.fderiv_fderiv_eq]

/-- The time derivative of the stationary lift `ofC2HolderSpaceL v` vanishes identically. -/
@[simp] theorem timeDerivL_ofC2HolderSpaceL (v : C2HolderSpace α E F) :
    timeDerivL (ofC2HolderSpaceL (hab := hab) v) = 0 := by
  rw [ofC2HolderSpaceL_eq, timeDerivL_ofCkHolderSpaceL]

/-- Every spatial trace of `ofC2HolderSpaceL v` equals
`CkHolderSpace.equivC2HolderSpaceCLE.symm v`. -/
@[simp] theorem spatialTrace_ofC2HolderSpaceL (v : C2HolderSpace α E F) (t : Icc a b) :
    (ofC2HolderSpaceL (hab := hab) v).spatialTrace t =
      CkHolderSpace.equivC2HolderSpaceCLE.symm v := by
  rw [ofC2HolderSpaceL_eq, spatialTrace_ofCkHolderSpaceL]

/-- Applying `CkHolderSpace.equivC2HolderSpaceCLE` to `(ofC2HolderSpaceL v).spatialTrace t`
recovers `v`. -/
theorem equivC2HolderSpaceCLE_spatialTrace_ofC2HolderSpaceL (v : C2HolderSpace α E F)
    (t : Icc a b) :
    CkHolderSpace.equivC2HolderSpaceCLE ((ofC2HolderSpaceL (hab := hab) v).spatialTrace t) = v := by
  simp

/-- `ofC2HolderSpaceL` increases norms by a factor of at most `3`. -/
theorem norm_ofC2HolderSpaceL_apply_le (v : C2HolderSpace α E F) :
    ‖ofC2HolderSpaceL (hab := hab) v‖ ≤ 3 * ‖v‖ := by
  rw [ofC2HolderSpaceL_eq, norm_ofCkHolderSpaceL_apply]
  exact CkHolderSpace.norm_equivC2HolderSpaceCLE_symm_le v

/-- `ofC2HolderSpaceL` has operator norm at most `3`. -/
theorem norm_ofC2HolderSpaceL_le :
    ‖ofC2HolderSpaceL (α := α) (E := E) (F := F) (hab := hab)‖ ≤ 3 := by
  rw [ofC2HolderSpaceL_def]
  exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
    ((mul_le_mul norm_ofCkHolderSpaceL_le
      CkHolderSpace.norm_equivC2HolderSpaceCLE_symm_opNorm_le_three (norm_nonneg _)
      zero_le_one).trans_eq (one_mul 3))

/-- The max-normed `C2HolderSpace` norm is bounded above by `‖ofC2HolderSpaceL v‖`. -/
theorem norm_le_norm_ofC2HolderSpaceL (v : C2HolderSpace α E F) :
    ‖v‖ ≤ ‖ofC2HolderSpaceL (hab := hab) v‖ := by
  rw [ofC2HolderSpaceL_eq, norm_ofCkHolderSpaceL_apply]
  simpa only [ContinuousLinearEquiv.apply_symm_apply] using
    CkHolderSpace.norm_equivC2HolderSpaceCLE_le (CkHolderSpace.equivC2HolderSpaceCLE.symm v)

/-- `ofC2HolderSpaceL` is injective. -/
theorem ofC2HolderSpaceL_injective :
    Function.Injective (ofC2HolderSpaceL (α := α) (E := E) (F := F) (hab := hab)) :=
  ofCkHolderSpaceL_injective.comp CkHolderSpace.equivC2HolderSpaceCLE.symm.injective

/-- When the target space `F` is nontrivial, `ParabolicC2HolderSpace α E F hab` is nontrivial. -/
instance instNontrivial [Nontrivial F] : Nontrivial (ParabolicC2HolderSpace α E F hab) :=
  (ofCkHolderSpaceL_injective (α := α) (E := E) (F := F) (hab := hab)).nontrivial

end StationarySplitting

/-! ### Elliptic–Parabolic Operator Intertwining -/

section EllipticIntertwining

variable {α : ℝ≥0} {ι : Type*} [Fintype ι] [DecidableEq ι] {t₀ t₁ : ℝ} {ht : t₀ < t₁}

/-- On stationary Euclidean fields `ofC2HolderSpaceL v` with time-independent scalar coefficients
`a, b, c` lifted via `HolderSpace.compSlabSpaceL`, `euclideanParabolicOperatorL` equals
`-HolderSpace.compSlabSpaceL (PDE.c2HolderEllipticOperatorL hα a b c v)`. -/
theorem euclideanParabolicOperatorL_ofC2HolderSpaceL (hα : α ≤ 1)
    (a : ι → ι → HolderSpace α (EuclideanSpace ℝ ι) ℝ)
    (b : ι → HolderSpace α (EuclideanSpace ℝ ι) ℝ)
    (c : HolderSpace α (EuclideanSpace ℝ ι) ℝ)
    (v : C2HolderSpace α (EuclideanSpace ℝ ι) ℝ) :
    euclideanParabolicOperatorL (ht := ht) hα
        (fun i j ↦ HolderSpace.compSlabSpaceL (a i j))
        (fun i ↦ HolderSpace.compSlabSpaceL (b i))
        (HolderSpace.compSlabSpaceL c)
        (ofC2HolderSpaceL (hab := ht) v) =
      -HolderSpace.compSlabSpaceL (PDE.c2HolderEllipticOperatorL hα a b c v) := by
  ext p
  simp only [euclideanParabolicOperatorL_apply, timeDerivL_ofC2HolderSpaceL,
    HolderSpace.zero_apply, HolderSpace.compSlabSpaceL_apply,
    spatialSecondFDerivL_ofC2HolderSpaceL, spatialFDerivL_ofC2HolderSpaceL,
    ofC2HolderSpaceL_apply, HolderSpace.neg_apply, PDE.c2HolderEllipticOperatorL_apply, zero_sub]
  rw [v.fderiv_eq_fderiv, v.fderiv_fderiv_eq]

/-- On stationary Euclidean fields `ofC2HolderSpaceL v` with time-independent scalar coefficients,
`euclideanBackwardParabolicOperatorL` equals
`HolderSpace.compSlabSpaceL (PDE.c2HolderEllipticOperatorL hα a b c v)`. -/
theorem euclideanBackwardParabolicOperatorL_ofC2HolderSpaceL (hα : α ≤ 1)
    (a : ι → ι → HolderSpace α (EuclideanSpace ℝ ι) ℝ)
    (b : ι → HolderSpace α (EuclideanSpace ℝ ι) ℝ)
    (c : HolderSpace α (EuclideanSpace ℝ ι) ℝ)
    (v : C2HolderSpace α (EuclideanSpace ℝ ι) ℝ) :
    euclideanBackwardParabolicOperatorL (ht := ht) hα
        (fun i j ↦ HolderSpace.compSlabSpaceL (a i j))
        (fun i ↦ HolderSpace.compSlabSpaceL (b i))
        (HolderSpace.compSlabSpaceL c)
        (ofC2HolderSpaceL (hab := ht) v) =
      HolderSpace.compSlabSpaceL (PDE.c2HolderEllipticOperatorL hα a b c v) := by
  ext p
  simp only [euclideanBackwardParabolicOperatorL_apply, timeDerivL_ofC2HolderSpaceL,
    HolderSpace.zero_apply, HolderSpace.compSlabSpaceL_apply,
    spatialSecondFDerivL_ofC2HolderSpaceL, spatialFDerivL_ofC2HolderSpaceL,
    ofC2HolderSpaceL_apply, PDE.c2HolderEllipticOperatorL_apply, zero_add]
  rw [v.fderiv_eq_fderiv, v.fderiv_fderiv_eq]

/-- A stationary lift `ofC2HolderSpaceL v` solves the parabolic equation with stationary forcing
`HolderSpace.compSlabSpaceL f` if and only if `PDE.c2HolderEllipticOperatorL hα a b c v = -f`. -/
theorem euclideanParabolicOperatorL_ofC2HolderSpaceL_eq_iff (hα : α ≤ 1)
    (a : ι → ι → HolderSpace α (EuclideanSpace ℝ ι) ℝ)
    (b : ι → HolderSpace α (EuclideanSpace ℝ ι) ℝ)
    (c : HolderSpace α (EuclideanSpace ℝ ι) ℝ)
    (v : C2HolderSpace α (EuclideanSpace ℝ ι) ℝ)
    (f : HolderSpace α (EuclideanSpace ℝ ι) ℝ) :
    euclideanParabolicOperatorL (ht := ht) hα
        (fun i j ↦ HolderSpace.compSlabSpaceL (a i j))
        (fun i ↦ HolderSpace.compSlabSpaceL (b i))
        (HolderSpace.compSlabSpaceL c)
        (ofC2HolderSpaceL (hab := ht) v) =
      HolderSpace.compSlabSpaceL f ↔
    PDE.c2HolderEllipticOperatorL hα a b c v = -f := by
  rw [euclideanParabolicOperatorL_ofC2HolderSpaceL, ← map_neg HolderSpace.compSlabSpaceL,
    (HolderSpace.compSlabSpaceL_injective ht.le).eq_iff, neg_eq_iff_eq_neg]

end EllipticIntertwining

section Witnesses

/-- Concrete separating witnesses on `EuclideanSpace ℝ (Fin 1)` over the unit slab `[0, 1]`
(`0 < 1`): exhibits a nonzero stationary element `u₀ = ofC2HolderSpaceL (const 1)` with
`timeDerivL u₀ = 0` and elliptic–parabolic intertwining image `const 1` at `c = -1`, alongside a
nonzero genuinely time-dependent element `u₁ = expTimeWeight hα 1` (`(x, t) ↦ exp t`) with
`timeDerivL u₁ ≠ 0` (hence outside `Set.range ofCkHolderSpaceL`) whose gauge transform
`expTimeGaugeCLE hα (-1) u₁` is stationary. -/
theorem exists_stationary_and_nonstationary_witness {α : ℝ≥0} (hα : α ≤ 1) :
    ∃ u₀ u₁ : ParabolicC2HolderSpace α (EuclideanSpace ℝ (Fin 1)) ℝ zero_lt_one,
      u₀ ≠ 0 ∧ timeDerivL u₀ = 0 ∧
      euclideanParabolicOperatorL (ht := zero_lt_one) hα
          (fun i j ↦ HolderSpace.compSlabSpaceL
            (HolderSpace.const ((1 : Matrix (Fin 1) (Fin 1) ℝ) i j)))
          0
          (HolderSpace.compSlabSpaceL (HolderSpace.const (-1))) u₀ =
        HolderSpace.const 1 ∧
      u₁ ≠ 0 ∧ timeDerivL u₁ ≠ 0 ∧
      (¬ ∃ g : CkHolderSpace 2 α (EuclideanSpace ℝ (Fin 1)) ℝ,
        ofCkHolderSpaceL (hab := zero_lt_one) g = u₁) ∧
      timeDerivL (expTimeGaugeCLE hα (-1) u₁) = 0 := by
  let u₀ : ParabolicC2HolderSpace α (EuclideanSpace ℝ (Fin 1)) ℝ zero_lt_one :=
    ofC2HolderSpaceL (hab := zero_lt_one) (C2HolderSpace.const 1)
  let u₁ : ParabolicC2HolderSpace α (EuclideanSpace ℝ (Fin 1)) ℝ zero_lt_one :=
    expTimeWeight (E := EuclideanSpace ℝ (Fin 1)) (ht := zero_lt_one) hα 1
  let p₀ : slab (E := EuclideanSpace ℝ (Fin 1)) 0 1 := slabMk 0 ⟨0, left_mem_Icc.mpr zero_le_one⟩
  have hdt₁ : timeDerivL u₁ ≠ 0 := fun hdt ↦ by
    have hp : timeDerivL u₁ p₀ = 0 := by rw [hdt, HolderSpace.zero_apply]
    simp [u₁, p₀] at hp
  refine ⟨u₀, u₁, ?_, timeDerivL_ofC2HolderSpaceL _, ?_, ?_, hdt₁, ?_, ?_⟩
  · intro h0
    have hp : u₀ p₀ = 0 := by rw [h0, zero_apply]
    simp [u₀] at hp
  · ext p; simp [u₀]
  · intro h0
    have hp : u₁ p₀ = 0 := by rw [h0, zero_apply]
    simp [u₁, p₀] at hp
  · rwa [← timeDerivL_eq_zero_iff_exists_ofCkHolderSpaceL]
  · have hg : expTimeGaugeCLE hα (-1) u₁ = const 1 := by
      ext p
      simp only [u₁, expTimeGaugeCLE_apply, expTimeWeight_apply, const_apply, sub_zero,
        smul_eq_mul, ← Real.exp_add]
      have hexp : -1 * (p : ParabolicSpaceTime (EuclideanSpace ℝ (Fin 1))).time +
          1 * (p : ParabolicSpaceTime (EuclideanSpace ℝ (Fin 1))).time = 0 := by ring
      rw [hexp, Real.exp_zero]
    rw [hg, timeDerivL_const]

end Witnesses

end ParabolicC2HolderSpace

end TauCeti

end
