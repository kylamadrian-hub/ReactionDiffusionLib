module

public import PaperLib.Analysis.ParabolicEllipticSchauder.BoundaryStraightening
public import PaperLib.Analysis.ParabolicEllipticSchauder.NeumannSpaces
public import TauCeti.Analysis.PDE.Parabolic.Holder.Bilinear
public import TauCeti.Analysis.PDE.Parabolic.Holder.DuhamelPotential.Basic
public import TauCeti.Analysis.PDE.Parabolic.Holder.Interpolation

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import TauCeti.Analysis.PDE.Parabolic.Holder.ConstantCoefficient.CauchyProblem

/-!
# Cylinder Hölder Bridge and Even-Reflection Heat Potential

Provides two core analytical building blocks for the parabolic Neumann parametrix:

1. **Cylinder Hölder Banach space bridge (`CylHolder`)**: identifies `MemParabolicHolder α Ω τ`
   and `parabolicHolderNorm α Ω τ` isometrically with `HolderSpace α (closure Q_τ) ℝ`, along with
   contractive slab-to-cylinder restriction `restrictToCyl`.
2. **Even-reflection Duhamel potential**: proves orthogonal equivariance of `heatDuhamelPotential`
   and deduces that reflection-even forcing yields a Duhamel potential satisfying the homogeneous
   vertical Neumann condition on $\{w_n = 0\}$, together with small-time decay bounds for values,
   gradients, and Hessians.
-/

public section

noncomputable section

open MeasureTheory Metric Set Filter Topology TauCeti ParabolicSpaceTime ParabolicC2HolderSpace
open scoped ContDiff Convolution ENNReal NNReal Gradient InnerProductSpace Laplacian
  BoundedContinuousFunction

namespace TauCeti.PDE

/-! ### Cylinder Hölder Banach Space Bridge -/

section CylinderHolderBridge

variable {n : ℕ}

/-- The Banach space of parabolic `α`-Hölder functions on the closed cylinder
$\overline{Q_\tau} = \overline{\Omega} \times [0, \tau]$. -/
abbrev CylHolder (α : ℝ≥0) (Ω : Set (EuclideanSpace ℝ (Fin n))) (τ : ℝ) : Type :=
  HolderSpace α (closure (parabolicCylinder Ω τ)) ℝ

/-- Inclusion of the closed parabolic cylinder $\overline{Q_\tau}$ into the closed slab
$\mathbb{R}^n \times [0, \tau]$ for $\tau > 0$. -/
def cylToSlab {Ω : Set (EuclideanSpace ℝ (Fin n))} {τ : ℝ} (hτ : 0 < τ)
    (p : closure (parabolicCylinder Ω τ)) :
    slab (E := EuclideanSpace ℝ (Fin n)) 0 τ :=
  ⟨p.1, mem_slab.mpr ((mem_closure_parabolicCylinder_iff hτ).mp p.2).2⟩

@[simp]
theorem coe_cylToSlab {Ω : Set (EuclideanSpace ℝ (Fin n))} {τ : ℝ} (hτ : 0 < τ)
    (p : closure (parabolicCylinder Ω τ)) :
    (cylToSlab hτ p : ParabolicSpaceTime (EuclideanSpace ℝ (Fin n))) = p.1 := by
  rfl

theorem isometry_cylToSlab {Ω : Set (EuclideanSpace ℝ (Fin n))} {τ : ℝ} (hτ : 0 < τ) :
    Isometry (cylToSlab (Ω := Ω) hτ) := fun _ _ ↦ rfl

/-- Contractive restriction from the global slab Hölder space to `CylHolder α Ω τ`. -/
def restrictToCyl (α : ℝ≥0) (Ω : Set (EuclideanSpace ℝ (Fin n))) {τ : ℝ} (hτ : 0 < τ) :
    HolderSpace α (slab (E := EuclideanSpace ℝ (Fin n)) 0 τ) ℝ →L[ℝ] CylHolder α Ω τ :=
  HolderSpace.compLipschitzL (cylToSlab hτ) (isometry_cylToSlab hτ).lipschitzWith

@[simp]
theorem restrictToCyl_apply (α : ℝ≥0) (Ω : Set (EuclideanSpace ℝ (Fin n))) {τ : ℝ} (hτ : 0 < τ)
    (f : HolderSpace α (slab (E := EuclideanSpace ℝ (Fin n)) 0 τ) ℝ)
    (p : closure (parabolicCylinder Ω τ)) :
    restrictToCyl α Ω hτ f p = f (cylToSlab hτ p) :=
  HolderSpace.compLipschitzL_apply (isometry_cylToSlab hτ).lipschitzWith f p

theorem norm_restrictToCyl_le (α : ℝ≥0) (Ω : Set (EuclideanSpace ℝ (Fin n))) {τ : ℝ}
    (hτ : 0 < τ) :
    ‖restrictToCyl α Ω hτ‖ ≤ 1 :=
  HolderSpace.norm_compLipschitzL_le_one (isometry_cylToSlab hτ).lipschitzWith

private lemma holderWith_iff_iSup_le {α : ℝ≥0}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {τ : ℝ}
    {f : ParabolicSpaceTime (EuclideanSpace ℝ (Fin n)) → ℝ}
    {g : closure (parabolicCylinder Ω τ) → ℝ}
    (hfg : ∀ p : closure (parabolicCylinder Ω τ), f p.1 = g p) (C : ℝ≥0) :
    HolderWith C α g ↔
      (⨆ p ∈ closure (parabolicCylinder Ω τ),
        ⨆ q ∈ closure (parabolicCylinder Ω τ) \ {p},
          ENNReal.ofReal (|f p - f q| / dist p q ^ (α : ℝ))) ≤ (C : ℝ≥0∞) := by
  constructor
  · intro hC
    refine iSup₂_le fun p hp ↦ iSup₂_le fun q hq ↦ ?_
    have hne : q ≠ p := hq.2
    have hdp : 0 < dist p q := dist_pos.mpr hne.symm
    have hdp_pow : 0 < dist p q ^ (α : ℝ) := Real.rpow_pos_of_pos hdp (α : ℝ)
    have h1 := hC ⟨p, hp⟩ ⟨q, hq.1⟩
    rw [edist_dist, edist_dist, Real.dist_eq, ← hfg ⟨p, hp⟩, ← hfg ⟨q, hq.1⟩] at h1
    change ENNReal.ofReal |f p - f q| ≤ (C : ℝ≥0∞) * ENNReal.ofReal (dist p q) ^ (α : ℝ) at h1
    rw [ENNReal.ofReal_rpow_of_pos hdp, ← ENNReal.ofReal_coe_nnreal,
      ← ENNReal.ofReal_mul C.coe_nonneg] at h1
    have hreal : |f p - f q| ≤ (C : ℝ) * dist p q ^ (α : ℝ) :=
      (ENNReal.ofReal_le_ofReal_iff (mul_nonneg C.coe_nonneg hdp_pow.le)).mp h1
    rw [← ENNReal.ofReal_coe_nnreal]
    exact ENNReal.ofReal_le_ofReal ((div_le_iff₀ hdp_pow).mpr hreal)
  · intro hle p q
    by_cases hpq : p = q
    · subst hpq; simp
    · have hne : q.1 ≠ p.1 := fun h ↦ hpq (Subtype.ext h).symm
      have hdp : 0 < dist p.1 q.1 := dist_pos.mpr hne.symm
      have hdp_pow : 0 < dist p.1 q.1 ^ (α : ℝ) := Real.rpow_pos_of_pos hdp (α : ℝ)
      have hqmem : q.1 ∈ closure (parabolicCylinder Ω τ) \ {p.1} := ⟨q.2, hne⟩
      have hq_le : ENNReal.ofReal (|f p.1 - f q.1| / dist p.1 q.1 ^ (α : ℝ)) ≤
          ⨆ q' ∈ closure (parabolicCylinder Ω τ) \ {p.1},
            ENNReal.ofReal (|f p.1 - f q'| / dist p.1 q' ^ (α : ℝ)) :=
        le_iSup₂_of_le q.1 hqmem le_rfl
      have h1 : ENNReal.ofReal (|f p.1 - f q.1| / dist p.1 q.1 ^ (α : ℝ)) ≤ (C : ℝ≥0∞) :=
        le_trans (le_iSup₂_of_le p.1 p.2 hq_le) hle
      rw [← ENNReal.ofReal_coe_nnreal] at h1
      have hdiv : |f p.1 - f q.1| / dist p.1 q.1 ^ (α : ℝ) ≤ C :=
        (ENNReal.ofReal_le_ofReal_iff C.coe_nonneg).mp h1
      have hreal : |f p.1 - f q.1| ≤ (C : ℝ) * dist p.1 q.1 ^ (α : ℝ) :=
        (div_le_iff₀ hdp_pow).mp hdiv
      rw [edist_dist, edist_dist, Real.dist_eq, ← hfg p, ← hfg q]
      change ENNReal.ofReal |f p.1 - f q.1| ≤
        (C : ℝ≥0∞) * ENNReal.ofReal (dist p.1 q.1) ^ (α : ℝ)
      rw [ENNReal.ofReal_rpow_of_pos hdp, ← ENNReal.ofReal_coe_nnreal,
        ← ENNReal.ofReal_mul C.coe_nonneg]
      exact ENNReal.ofReal_le_ofReal hreal

private lemma eHolderNorm_eq_iSup {α : ℝ≥0}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {τ : ℝ}
    {f : ParabolicSpaceTime (EuclideanSpace ℝ (Fin n)) → ℝ}
    {g : closure (parabolicCylinder Ω τ) → ℝ}
    (hfg : ∀ p : closure (parabolicCylinder Ω τ), f p.1 = g p) :
    eHolderNorm α g =
      ⨆ p ∈ closure (parabolicCylinder Ω τ),
        ⨆ q ∈ closure (parabolicCylinder Ω τ) \ {p},
          ENNReal.ofReal (|f p - f q| / dist p q ^ (α : ℝ)) := by
  set H := ⨆ p ∈ closure (parabolicCylinder Ω τ),
    ⨆ q ∈ closure (parabolicCylinder Ω τ) \ {p},
      ENNReal.ofReal (|f p - f q| / dist p q ^ (α : ℝ))
  apply le_antisymm
  · by_cases htop : H = ⊤
    · rw [htop]; exact le_top
    · have hH_eq : (H.toNNReal : ℝ≥0∞) = H := ENNReal.coe_toNNReal htop
      have hhold : HolderWith H.toNNReal α g :=
        (holderWith_iff_iSup_le hfg H.toNNReal).mpr hH_eq.ge
      exact (iInf₂_le H.toNNReal hhold).trans_eq hH_eq
  · exact le_iInf₂ fun C hC ↦ (holderWith_iff_iSup_le hfg C).mp hC

private lemma supENorm_eq_ofReal_bcf {Ω : Set (EuclideanSpace ℝ (Fin n))} {τ : ℝ}
    {f : ParabolicSpaceTime (EuclideanSpace ℝ (Fin n)) → ℝ}
    (g : closure (parabolicCylinder Ω τ) →ᵇ ℝ)
    (hfg : ∀ p : closure (parabolicCylinder Ω τ), f p.1 = g p) :
    (⨆ p ∈ closure (parabolicCylinder Ω τ), ENNReal.ofReal |f p|) = ENNReal.ofReal ‖g‖ := by
  apply le_antisymm
  · refine iSup₂_le fun p hp ↦ ?_
    rw [hfg ⟨p, hp⟩]
    exact ENNReal.ofReal_le_ofReal (by simpa [Real.norm_eq_abs] using g.norm_coe_le_norm ⟨p, hp⟩)
  · by_cases htop : (⨆ p ∈ closure (parabolicCylinder Ω τ), ENNReal.ofReal |f p|) = ⊤
    · rw [htop]; exact le_top
    · set M := (⨆ p ∈ closure (parabolicCylinder Ω τ), ENNReal.ofReal |f p|).toReal
      have hM_nn : 0 ≤ M := ENNReal.toReal_nonneg
      have hM_eq : ENNReal.ofReal M =
          ⨆ p ∈ closure (parabolicCylinder Ω τ), ENNReal.ofReal |f p| :=
        ENNReal.ofReal_toReal htop
      rw [← hM_eq]
      refine ENNReal.ofReal_le_ofReal ((BoundedContinuousFunction.norm_le hM_nn).mpr fun p ↦ ?_)
      have hp : ENNReal.ofReal |f p.1| ≤ ENNReal.ofReal M :=
        (le_iSup₂_of_le p.1 p.2 le_rfl).trans_eq hM_eq.symm
      rw [Real.norm_eq_abs, ← hfg p]
      exact (ENNReal.ofReal_le_ofReal_iff hM_nn).mp hp

/-- Promote a `MemParabolicHolder (α : ℝ) Ω τ` function to an element of `CylHolder α Ω τ`. -/
def toCylHolder {α : ℝ≥0} {Ω : Set (EuclideanSpace ℝ (Fin n))} {τ : ℝ}
    {f : ParabolicSpaceTime (EuclideanSpace ℝ (Fin n)) → ℝ}
    (hf : MemParabolicHolder (α : ℝ) Ω τ f) : CylHolder α Ω τ := by
  obtain ⟨_, _, hcont, hfin⟩ := memParabolicHolder_iff.mp hf
  rw [parabolicHolderENorm_apply] at hfin
  have hsup_lt : (⨆ p ∈ closure (parabolicCylinder Ω τ), ENNReal.ofReal |f p|) < ⊤ :=
    lt_of_le_of_lt le_self_add hfin
  have hhold_lt : (⨆ p ∈ closure (parabolicCylinder Ω τ),
      ⨆ q ∈ closure (parabolicCylinder Ω τ) \ {p},
        ENNReal.ofReal (|f p - f q| / dist p q ^ (α : ℝ))) < ⊤ :=
    lt_of_le_of_lt le_add_self hfin
  set M := (⨆ p ∈ closure (parabolicCylinder Ω τ), ENNReal.ofReal |f p|).toReal
  have hM_eq : ENNReal.ofReal M =
      ⨆ p ∈ closure (parabolicCylinder Ω τ), ENNReal.ofReal |f p| :=
    ENNReal.ofReal_toReal hsup_lt.ne
  let gBCF : closure (parabolicCylinder Ω τ) →ᵇ ℝ :=
    BoundedContinuousFunction.ofNormedAddCommGroup (fun p ↦ f p.1)
      (continuousOn_iff_continuous_domRestrict.mp hcont) M fun p ↦ by
        rw [Real.norm_eq_abs]
        have hp : ENNReal.ofReal |f p.1| ≤ ENNReal.ofReal M :=
          (le_iSup₂_of_le p.1 p.2 le_rfl).trans_eq hM_eq.symm
        exact (ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg).mp hp
  have hmem : MemHolder α (gBCF : closure (parabolicCylinder Ω τ) → ℝ) := by
    rw [← eHolderNorm_lt_top]
    have heq : eHolderNorm α (gBCF : closure (parabolicCylinder Ω τ) → ℝ) =
        ⨆ p ∈ closure (parabolicCylinder Ω τ),
          ⨆ q ∈ closure (parabolicCylinder Ω τ) \ {p},
            ENNReal.ofReal (|f p - f q| / dist p q ^ (α : ℝ)) :=
      eHolderNorm_eq_iSup fun _ ↦ rfl
    rwa [heq]
  exact HolderSpace.ofBoundedContinuousFunction gBCF hmem

@[simp]
theorem toCylHolder_apply {α : ℝ≥0} {Ω : Set (EuclideanSpace ℝ (Fin n))} {τ : ℝ}
    {f : ParabolicSpaceTime (EuclideanSpace ℝ (Fin n)) → ℝ}
    (hf : MemParabolicHolder (α : ℝ) Ω τ f) (p : closure (parabolicCylinder Ω τ)) :
    toCylHolder hf p = f p.1 := by
  simp [toCylHolder]; rfl

/-- `toCylHolder` preserves the parabolic Hölder norm exactly. -/
theorem norm_toCylHolder {α : ℝ≥0} {Ω : Set (EuclideanSpace ℝ (Fin n))} {τ : ℝ}
    {f : ParabolicSpaceTime (EuclideanSpace ℝ (Fin n)) → ℝ}
    (hf : MemParabolicHolder (α : ℝ) Ω τ f) :
    ‖toCylHolder hf‖ = parabolicHolderNorm (α : ℝ) Ω τ f := by
  have hfg : ∀ p : closure (parabolicCylinder Ω τ),
      f p.1 = (toCylHolder hf).toBoundedContinuousFunction p := fun p ↦ by
    rw [HolderSpace.coe_toBoundedContinuousFunction]; exact (toCylHolder_apply hf p).symm
  have hsup := supENorm_eq_ofReal_bcf (toCylHolder hf).toBoundedContinuousFunction hfg
  have hhold := eHolderNorm_eq_iSup (α := α)
    (g := ((toCylHolder hf).toBoundedContinuousFunction :
      closure (parabolicCylinder Ω τ) → ℝ)) hfg
  rw [parabolicHolderNorm_apply, parabolicHolderENorm_apply, hsup, ← hhold,
    ← (toCylHolder hf).memHolder.coe_nnHolderNorm_eq_eHolderNorm,
    ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_add (norm_nonneg _) NNReal.zero_le_coe,
    ENNReal.toReal_ofReal (add_nonneg (norm_nonneg _) NNReal.zero_le_coe),
    HolderSpace.norm_def]

/-- Any function agreeing on $\overline{Q_\tau}$ with a `CylHolder` element satisfies
`MemParabolicHolder` with exact norm equality. -/
theorem memParabolicHolder_of_cylHolder {α : ℝ≥0} (hα₀ : 0 < α) (hα₁ : α < 1)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {τ : ℝ}
    (g : CylHolder α Ω τ)
    {f : ParabolicSpaceTime (EuclideanSpace ℝ (Fin n)) → ℝ}
    (hfg : ∀ p : closure (parabolicCylinder Ω τ), f p.1 = g p) :
    MemParabolicHolder (α : ℝ) Ω τ f ∧ parabolicHolderNorm (α : ℝ) Ω τ f = ‖g‖ := by
  have hfg' : ∀ p : closure (parabolicCylinder Ω τ),
      f p.1 = g.toBoundedContinuousFunction p := fun p ↦ by
    rw [HolderSpace.coe_toBoundedContinuousFunction]; exact hfg p
  have hsup := supENorm_eq_ofReal_bcf g.toBoundedContinuousFunction hfg'
  have hhold := eHolderNorm_eq_iSup (α := α)
    (g := (g.toBoundedContinuousFunction : closure (parabolicCylinder Ω τ) → ℝ)) hfg'
  have henorm : parabolicHolderENorm (α : ℝ) Ω τ f =
      ENNReal.ofReal (‖g.toBoundedContinuousFunction‖ +
        (nnHolderNorm α (g.toBoundedContinuousFunction : _ → _) : ℝ)) := by
    rw [parabolicHolderENorm_apply, hsup, ← hhold, ← g.memHolder.coe_nnHolderNorm_eq_eHolderNorm,
      ← ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_add (norm_nonneg _) NNReal.zero_le_coe]
  have hcont : ContinuousOn f (closure (parabolicCylinder Ω τ)) := by
    rw [continuousOn_iff_continuous_domRestrict]
    have heq : (closure (parabolicCylinder Ω τ)).domRestrict f = g := funext hfg
    rw [heq]; exact g.continuous
  have hmem : MemParabolicHolder (α : ℝ) Ω τ f := by
    rw [memParabolicHolder_iff]
    exact ⟨hα₀, hα₁, hcont, henorm.symm ▸ ENNReal.ofReal_lt_top⟩
  refine ⟨hmem, ?_⟩
  rw [parabolicHolderNorm_apply, henorm,
    ENNReal.toReal_ofReal (add_nonneg (norm_nonneg _) NNReal.zero_le_coe), HolderSpace.norm_def]

end CylinderHolderBridge

/-! ### Even Reflection Symmetry and Small-Time Duhamel Estimates -/

section EvenHeatDuhamel

variable {n : ℕ}

/-- Linear isometry reflection across the hyperplane $\{w_n = 0\}$ in $\mathbb{R}^n$. -/
def verticalReflect (hn : 0 < n) :
    EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n) where
  toFun := fun w ↦ WithLp.toLp 2 (fun i ↦ if i = ⟨n - 1, Nat.sub_lt hn one_pos⟩ then -w i else w i)
  map_add' := fun x y ↦ by
    ext i; simp only [PiLp.add_apply]; split_ifs <;> ring
  map_smul' := fun c x ↦ by
    ext i; simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]
    split_ifs <;> ring
  invFun := fun w ↦ WithLp.toLp 2 (fun i ↦ if i = ⟨n - 1, Nat.sub_lt hn one_pos⟩ then -w i else w i)
  left_inv := fun w ↦ by
    ext i; dsimp only; split_ifs <;> ring
  right_inv := fun w ↦ by
    ext i; dsimp only; split_ifs <;> ring
  norm_map' := fun w ↦ by
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    change ‖if i = ⟨n - 1, Nat.sub_lt hn one_pos⟩ then -w i else w i‖ ^ 2 = ‖w i‖ ^ 2
    split_ifs <;> simp

theorem verticalReflect_apply (hn : 0 < n) (w : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    verticalReflect hn w i =
      if i = ⟨n - 1, Nat.sub_lt hn one_pos⟩ then -w i else w i := by
  rfl

@[simp]
theorem verticalReflect_verticalReflect (hn : 0 < n) (w : EuclideanSpace ℝ (Fin n)) :
    verticalReflect hn (verticalReflect hn w) = w := by
  ext i; simp only [verticalReflect_apply]; split_ifs <;> ring

theorem tangentialCoord_verticalReflect (hn : 0 < n) (w : EuclideanSpace ℝ (Fin n)) :
    tangentialCoord (verticalReflect hn w) = tangentialCoord w := by
  ext i
  rw [tangentialCoord_apply, tangentialCoord_apply, verticalReflect_apply]
  have hne : (⟨i.1, lt_of_lt_of_le i.2 (Nat.sub_le n 1)⟩ : Fin n) ≠
      ⟨n - 1, Nat.sub_lt hn one_pos⟩ := fun h ↦
    Nat.ne_of_lt i.2 (congrArg Fin.val h)
  simp [hne]

theorem verticalCoord_verticalReflect (hn : 0 < n) (w : EuclideanSpace ℝ (Fin n)) :
    verticalCoord (verticalReflect hn w) = -verticalCoord w := by
  rw [verticalCoord_apply_of_pos hn, verticalCoord_apply_of_pos hn, verticalReflect_apply]
  simp

theorem verticalReflect_verticalBasisVec (hn : 0 < n) :
    verticalReflect hn (verticalBasisVec hn) = -verticalBasisVec hn := by
  rw [← euclideanSplitJoin_tangentialCoord_verticalCoord (verticalReflect hn (verticalBasisVec hn)),
    ← euclideanSplitJoin_tangentialCoord_verticalCoord (-verticalBasisVec hn)]
  congr 1
  · rw [tangentialCoord_verticalReflect, tangentialCoord_verticalBasisVec]
    ext i
    rw [tangentialCoord_apply, PiLp.neg_apply, ← tangentialCoord_apply,
      tangentialCoord_verticalBasisVec, PiLp.zero_apply, neg_zero]
  · rw [verticalCoord_verticalReflect, verticalCoord_apply_of_pos hn, verticalCoord_apply_of_pos hn,
      PiLp.neg_apply]

theorem verticalReflect_of_verticalCoord_zero (hn : 0 < n) {w : EuclideanSpace ℝ (Fin n)}
    (hw : verticalCoord w = 0) : verticalReflect hn w = w := by
  ext i
  rw [verticalReflect_apply]
  split_ifs with hi
  · have hwi : w i = 0 := by
      rw [hi, ← verticalCoord_apply_of_pos hn w]; exact hw
    simp [hwi]
  · rfl

/-- Even folding map $w \mapsto (w', |w_n|)$ sending $\mathbb{R}^n$ onto $\{w_n \ge 0\}$. -/
def pnsEvenRefl (hn : 0 < n) (w : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (fun i ↦ if i = ⟨n - 1, Nat.sub_lt hn one_pos⟩ then |w i| else w i)

theorem evenReflect_apply (hn : 0 < n) (w : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    pnsEvenRefl hn w i =
      if i = ⟨n - 1, Nat.sub_lt hn one_pos⟩ then |w i| else w i := by
  rfl

theorem evenReflect_verticalReflect (hn : 0 < n) (w : EuclideanSpace ℝ (Fin n)) :
    pnsEvenRefl hn (verticalReflect hn w) = pnsEvenRefl hn w := by
  ext i
  rw [evenReflect_apply, evenReflect_apply, verticalReflect_apply]
  split_ifs <;> simp

theorem evenReflect_of_verticalCoord_nonneg (hn : 0 < n) {w : EuclideanSpace ℝ (Fin n)}
    (hw : 0 ≤ verticalCoord w) : pnsEvenRefl hn w = w := by
  ext i
  rw [evenReflect_apply]
  split_ifs with hi
  · rw [hi]; exact abs_of_nonneg (by rwa [← verticalCoord_apply_of_pos hn w])
  · rfl

theorem norm_evenReflect (hn : 0 < n) (w : EuclideanSpace ℝ (Fin n)) :
    ‖pnsEvenRefl hn w‖ = ‖w‖ := by
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [evenReflect_apply]; split_ifs <;> simp

theorem verticalCoord_evenReflect_nonneg (hn : 0 < n) (w : EuclideanSpace ℝ (Fin n)) :
    0 ≤ verticalCoord (pnsEvenRefl hn w) := by
  rw [verticalCoord_apply_of_pos hn, evenReflect_apply]
  simp only [ite_true]; exact abs_nonneg _

theorem lipschitzWith_evenReflect (hn : 0 < n) : LipschitzWith 1 (pnsEvenRefl hn) := by
  refine LipschitzWith.of_dist_le_mul fun a b ↦ ?_
  rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm,
    EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ ↦ ?_)
  rw [PiLp.sub_apply, PiLp.sub_apply, evenReflect_apply, evenReflect_apply]
  split_ifs
  · simp only [Real.norm_eq_abs, sq_abs]
    exact sq_le_sq.mpr (abs_abs_sub_abs_le_abs_sub (a i) (b i))
  · exact le_rfl

/-- Convolution with the radial heat kernel commutes with every linear isometry equivalence. -/
theorem heatKernel_convolution_comp_linearIsometryEquiv {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    (L : E ≃ₗᵢ[ℝ] E) (t : ℝ) (g : E → ℝ) (x : E) :
    (heatKernel t ⋆ (g ∘ L)) x = (heatKernel t ⋆ g) (L x) := by
  rw [convolution_def, convolution_def]
  have hmp : MeasurePreserving L volume volume := L.measurePreserving
  have hme : MeasurableEmbedding L := L.toHomeomorph.measurableEmbedding
  have h1 := hmp.integral_comp hme (fun z ↦ heatKernel t z * g (L x - z))
  simp only [ContinuousLinearMap.lsmul_apply, smul_eq_mul, Function.comp_apply]
  rw [← h1]
  refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
  dsimp only
  rw [heatKernel_apply t y, heatKernel_apply t (L y), L.norm_map, map_sub]

/-- The Duhamel heat potential commutes with every linear isometry equivalence. -/
theorem heatDuhamelPotential_comp_linearIsometryEquiv {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    (L : E ≃ₗᵢ[ℝ] E) (f : ℝ → E → ℝ) (t : ℝ) (x : E) :
    heatDuhamelPotential (fun s y ↦ f s (L y)) t x = heatDuhamelPotential f t (L x) := by
  rw [heatDuhamelPotential_def, heatDuhamelPotential_def]
  refine intervalIntegral.integral_congr fun s _ ↦ ?_
  exact heatKernel_convolution_comp_linearIsometryEquiv L (t - s) (f s) x

/-- Reflection-even forcing produces a reflection-even Duhamel potential. -/
theorem heatDuhamelPotentialL_verticalReflect_eq {α τ : ℝ≥0}
    (hn : 0 < n) (hα₀ : 0 < α) (hα₁ : α < 1) (hτ : (0 : ℝ) < τ)
    (g : HolderSpace α (slab (E := EuclideanSpace ℝ (Fin n)) 0 τ) ℝ)
    (hge : ∀ p, g (slabSpaceMap (verticalReflect hn) p) = g p)
    (p : slab (E := EuclideanSpace ℝ (Fin n)) 0 τ) :
    heatDuhamelPotentialL hα₀ hα₁ hτ g (slabSpaceMap (verticalReflect hn) p) =
      heatDuhamelPotentialL hα₀ hα₁ hτ g p := by
  obtain ⟨x, t, rfl⟩ : ∃ x t, slabMk x t = p := ⟨_, _, slabMk_space_slabTime p⟩
  rw [slabSpaceMap_slabMk, heatDuhamelPotentialL_apply, heatDuhamelPotentialL_apply,
    space_slabMk, time_slabMk, space_slabMk, time_slabMk,
    ← heatDuhamelPotential_comp_linearIsometryEquiv (verticalReflect hn)]
  congr 1
  funext s y
  simp only [timeExtension_def]
  simpa only [slabSpaceMap_slabMk] using hge (slabMk y (projIcc 0 (τ : ℝ) τ.coe_nonneg s))

/-- Reflection-even forcing yields zero vertical normal derivative of the Duhamel potential on
$\{w_n = 0\}$. -/
theorem spatialFDerivL_heatDuhamelPotentialL_verticalBasisVec_eq_zero {α τ : ℝ≥0}
    (hn : 0 < n) (hα₀ : 0 < α) (hα₁ : α < 1) (hτ : (0 : ℝ) < τ)
    (g : HolderSpace α (slab (E := EuclideanSpace ℝ (Fin n)) 0 τ) ℝ)
    (hge : ∀ p, g (slabSpaceMap (verticalReflect hn) p) = g p)
    (t : Icc (0 : ℝ) τ) {w : EuclideanSpace ℝ (Fin n)} (hw : verticalCoord w = 0) :
    spatialFDerivL (heatDuhamelPotentialL hα₀ hα₁ hτ g) (slabMk w t) (verticalBasisVec hn) = 0 := by
  set v := heatDuhamelPotentialL hα₀ hα₁ hτ g
  have hsym : (fun y ↦ v (slabMk (verticalReflect hn y) t)) = fun y ↦ v (slabMk y t) :=
    funext fun y ↦ by
      simpa only [slabSpaceMap_slabMk] using
        heatDuhamelPotentialL_verticalReflect_eq hn hα₀ hα₁ hτ g hge (slabMk y t)
  have h1 : HasFDerivAt (fun y ↦ v (slabMk y t)) (spatialFDerivL v (slabMk w t)) w :=
    v.hasSpatialFDerivAt t w
  have h2 : HasFDerivAt (fun y ↦ v (slabMk (verticalReflect hn y) t))
      ((spatialFDerivL v (slabMk (verticalReflect hn w) t)).comp
        (verticalReflect hn).toContinuousLinearMap) w :=
    (v.hasSpatialFDerivAt t (verticalReflect hn w)).comp w
      (verticalReflect hn).toContinuousLinearMap.hasFDerivAt
  rw [hsym, verticalReflect_of_verticalCoord_zero hn hw] at h2
  have heq := h1.unique h2
  have happ := congrArg (fun L : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ ↦ L (verticalBasisVec hn)) heq
  change spatialFDerivL v (slabMk w t) (verticalBasisVec hn) =
    spatialFDerivL v (slabMk w t) (verticalReflect hn (verticalBasisVec hn)) at happ
  rw [verticalReflect_verticalBasisVec hn, map_neg] at happ
  linarith

/-- Uniform short-time operator norm bound for `heatDuhamelPotentialL` on $0 < \tau \le 1$. -/
theorem exists_duhamel_short_time_const (n : ℕ) {α : ℝ≥0} (hα₀ : 0 < α) (hα₁ : α < 1) :
    ∃ C_D : ℝ, 0 ≤ C_D ∧ ∀ (τ : ℝ≥0) (hτ : (0 : ℝ) < τ), (τ : ℝ) ≤ 1 →
      ∀ g : HolderSpace α (slab (E := EuclideanSpace ℝ (Fin n)) 0 τ) ℝ,
        ‖heatDuhamelPotentialL hα₀ hα₁ hτ g‖ ≤ C_D * ‖g‖ := by
  obtain ⟨C, hC0, hC⟩ :=
    exists_norm_le_euclideanParabolicOperatorL_const (ι := Fin n) (α := α) hα₀ hα₁
      (lam := 1) (Lam := 1) one_pos
  have hquad : ∀ ξ : EuclideanSpace ℝ (Fin n),
      (1 : Matrix (Fin n) (Fin n) ℝ).toQuadraticForm' ξ = ‖ξ‖ ^ 2 := fun ξ ↦ by
    rw [Matrix.toQuadraticForm'_apply, Matrix.one_mulVec, EuclideanSpace.norm_sq_eq]
    simp only [dotProduct, Real.norm_eq_abs, sq_abs]
    exact Finset.sum_congr rfl fun i _ ↦ (sq (ξ i)).symm
  refine ⟨2 * C, by positivity, fun τ hτ hτ1 g ↦ ?_⟩
  have h1 := hC 1 (fun ξ ↦ by rw [hquad, one_mul]) (fun ξ ↦ by rw [hquad, one_mul]) τ hτ
    (heatDuhamelPotentialL hα₀ hα₁ hτ g)
  rw [euclideanParabolicOperatorL_heatDuhamelPotentialL,
    spatialTrace_heatDuhamelPotentialL_zero, norm_zero, add_zero] at h1
  have h2 : C * (1 + (τ : ℝ)) ≤ 2 * C := by nlinarith [τ.coe_nonneg]
  exact h1.trans (mul_le_mul_of_nonneg_right h2 (norm_nonneg g))

/-- Value supremum decay for the Duhamel potential: `‖v‖_∞ ≤ τ ‖g‖`. -/
theorem norm_valueL_heatDuhamelPotentialL_le {α τ : ℝ≥0}
    (hα₀ : 0 < α) (hα₁ : α < 1) (hτ : (0 : ℝ) < τ)
    (g : HolderSpace α (slab (E := EuclideanSpace ℝ (Fin n)) 0 τ) ℝ) :
    ‖valueL (heatDuhamelPotentialL hα₀ hα₁ hτ g)‖ ≤ (τ : ℝ) * ‖g‖ := by
  refine (BoundedContinuousFunction.norm_le (by positivity)).mpr fun p ↦ ?_
  rw [valueL_apply, heatDuhamelPotentialL_apply]
  have hp := (mem_slab.mp p.2)
  have h1 := norm_heatDuhamelPotential_le hp.1
    (ae_of_all _ fun s ↦ ae_of_all _ fun y ↦
      norm_timeExtension_holderSpace_le τ.coe_nonneg g s y) (p : ParabolicSpaceTime _).space
  exact (h1.trans (mul_le_mul_of_nonneg_left hp.2 (norm_nonneg g))).trans_eq (mul_comm _ _)

/-- Hessian supremum decay for the Duhamel potential: `‖D² v‖_∞ ≤ τ^(α/2) ‖v‖`. -/
theorem norm_spatialSecondFDerivL_bcf_heatDuhamelPotentialL_le {α τ : ℝ≥0}
    (hα₀ : 0 < α) (hα₁ : α < 1) (hτ : (0 : ℝ) < τ)
    (g : HolderSpace α (slab (E := EuclideanSpace ℝ (Fin n)) 0 τ) ℝ) :
    ‖(spatialSecondFDerivL (heatDuhamelPotentialL hα₀ hα₁ hτ g)).toBoundedContinuousFunction‖ ≤
      (τ : ℝ) ^ ((α : ℝ) / 2) * ‖heatDuhamelPotentialL hα₀ hα₁ hτ g‖ := by
  set v := heatDuhamelPotentialL hα₀ hα₁ hτ g
  refine (BoundedContinuousFunction.norm_le (by positivity)).mpr fun p ↦ ?_
  obtain ⟨x, t, rfl⟩ : ∃ x t, slabMk x t = p := ⟨_, _, slabMk_space_slabTime p⟩
  have h0 : spatialSecondFDerivL v (slabMk x ⟨0, left_mem_Icc.mpr hτ.le⟩) = 0 := by
    simp [v]
  have hhold := (spatialSecondFDerivL v).holderWith (slabMk x t)
    (slabMk x ⟨0, left_mem_Icc.mpr hτ.le⟩)
  rw [h0, edist_dist, dist_zero_right, edist_slabMk_same_space_rpow] at hhold
  have hdist_t : edist t ⟨0, left_mem_Icc.mpr hτ.le⟩ = ENNReal.ofReal (t : ℝ) := by
    rw [edist_dist]
    change ENNReal.ofReal (dist (t : ℝ) 0) = ENNReal.ofReal (t : ℝ)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg t.2.1]
  rw [hdist_t, ENNReal.ofReal_rpow_of_nonneg t.2.1 (by positivity),
    ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (NNReal.coe_nonneg _)] at hhold
  have hreal : ‖spatialSecondFDerivL v (slabMk x t)‖ ≤
      (nnHolderNorm α (spatialSecondFDerivL v : _ → _) : ℝ) * (t : ℝ) ^ ((α : ℝ) / 2) := by
    have hnn : 0 ≤ (nnHolderNorm α (spatialSecondFDerivL v : _ → _) : ℝ) *
        (t : ℝ) ^ ((α : ℝ) / 2) :=
      mul_nonneg (NNReal.coe_nonneg _) (Real.rpow_nonneg t.2.1 _)
    have h := (ENNReal.ofReal_le_ofReal_iff hnn).mp hhold
    simpa [NNReal.coe_div] using h
  have ht_pow : (t : ℝ) ^ ((α : ℝ) / 2) ≤ (τ : ℝ) ^ ((α : ℝ) / 2) :=
    Real.rpow_le_rpow t.2.1 t.2.2 (by positivity)
  have hnn_le : (nnHolderNorm α (spatialSecondFDerivL v : _ → _) : ℝ) ≤ ‖v‖ := by
    have h1 := (spatialSecondFDerivL v).nnHolderNorm_le
    rw [HolderSpace.coe_toBoundedContinuousFunction] at h1
    have h2 : ‖spatialSecondFDerivL v‖ ≤ ‖v‖ := by
      rw [ParabolicC2HolderSpace.norm_eq]
      linarith [norm_nonneg (valueL v), norm_nonneg (spatialFDerivL v), norm_nonneg (timeDerivL v)]
    exact h1.trans h2
  calc ‖(spatialSecondFDerivL v).toBoundedContinuousFunction (slabMk x t)‖
      = ‖spatialSecondFDerivL v (slabMk x t)‖ := by
          rw [HolderSpace.coe_toBoundedContinuousFunction]
    _ ≤ (nnHolderNorm α (spatialSecondFDerivL v : _ → _) : ℝ) * (t : ℝ) ^ ((α : ℝ) / 2) := hreal
    _ ≤ ‖v‖ * (τ : ℝ) ^ ((α : ℝ) / 2) :=
        mul_le_mul hnn_le ht_pow (Real.rpow_nonneg t.2.1 _) (norm_nonneg v)
    _ = (τ : ℝ) ^ ((α : ℝ) / 2) * ‖v‖ := mul_comm _ _

/-- Small-time absorption for the value and spatial gradient of the Duhamel potential. -/
theorem exists_small_time_duhamel_lower_bound (n : ℕ) {α : ℝ≥0} (hα₀ : 0 < α) (hα₁ : α < 1)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ τ₀ : ℝ, 0 < τ₀ ∧ τ₀ ≤ 1 ∧ ∀ (τ : ℝ≥0) (hτ : (0 : ℝ) < τ), (τ : ℝ) ≤ τ₀ →
      ∀ g : HolderSpace α (slab (E := EuclideanSpace ℝ (Fin n)) 0 τ) ℝ,
        ‖valueHolderL hα₁.le (heatDuhamelPotentialL hα₀ hα₁ hτ g)‖ +
          ‖spatialFDerivHolderL hα₁.le (heatDuhamelPotentialL hα₀ hα₁ hτ g)‖ ≤ ε * ‖g‖ := by
  obtain ⟨C_D, hCD_nn, hCD⟩ := exists_duhamel_short_time_const n hα₀ hα₁
  set η := ε / (2 * (C_D + 1))
  have hη : 0 < η := by positivity
  obtain ⟨C_abs, hC_abs⟩ :=
    exists_norm_valueHolderL_add_norm_spatialFDerivHolderL_le
      (E := EuclideanSpace ℝ (Fin n)) (F := ℝ) hα₁ hη
  set τ₀ := min 1 (ε / (2 * (max C_abs 0 + 1)))
  have hτ₀_pos : 0 < τ₀ := lt_min one_pos (by positivity)
  refine ⟨τ₀, hτ₀_pos, min_le_left _ _, fun τ hτ hτ_le g ↦ ?_⟩
  have hτ1 : (τ : ℝ) ≤ 1 := hτ_le.trans (min_le_left _ _)
  have hτ_abs : (τ : ℝ) ≤ ε / (2 * (max C_abs 0 + 1)) := hτ_le.trans (min_le_right _ _)
  have h1 := hC_abs (heatDuhamelPotentialL hα₀ hα₁ hτ g)
  have h2 := hCD τ hτ hτ1 g
  have h3 := norm_valueL_heatDuhamelPotentialL_le hα₀ hα₁ hτ g
  have hη_CD : η * C_D ≤ ε / 2 := by
    have : C_D ≤ C_D + 1 := by linarith
    calc η * C_D ≤ η * (C_D + 1) := mul_le_mul_of_nonneg_left this hη.le
      _ = ε / 2 := by dsimp only [η]; field_simp
  calc ‖valueHolderL hα₁.le (heatDuhamelPotentialL hα₀ hα₁ hτ g)‖ +
        ‖spatialFDerivHolderL hα₁.le (heatDuhamelPotentialL hα₀ hα₁ hτ g)‖
      ≤ η * ‖heatDuhamelPotentialL hα₀ hα₁ hτ g‖ +
        C_abs * ‖valueL (heatDuhamelPotentialL hα₀ hα₁ hτ g)‖ := h1
    _ ≤ η * (C_D * ‖g‖) + max C_abs 0 * ((τ : ℝ) * ‖g‖) := by
        refine add_le_add (mul_le_mul_of_nonneg_left h2 hη.le) ?_
        calc C_abs * ‖valueL (heatDuhamelPotentialL hα₀ hα₁ hτ g)‖
            ≤ max C_abs 0 * ‖valueL (heatDuhamelPotentialL hα₀ hα₁ hτ g)‖ :=
              mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)
          _ ≤ max C_abs 0 * ((τ : ℝ) * ‖g‖) :=
              mul_le_mul_of_nonneg_left h3 (le_max_right _ _)
    _ = (η * C_D + max C_abs 0 * (τ : ℝ)) * ‖g‖ := by ring
    _ ≤ (ε / 2 + ε / 2) * ‖g‖ := by
        refine mul_le_mul_of_nonneg_right (add_le_add hη_CD ?_) (norm_nonneg g)
        calc max C_abs 0 * (τ : ℝ) ≤ (max C_abs 0 + 1) * (τ : ℝ) :=
              mul_le_mul_of_nonneg_right (by linarith) τ.coe_nonneg
          _ ≤ (max C_abs 0 + 1) * (ε / (2 * (max C_abs 0 + 1))) :=
              mul_le_mul_of_nonneg_left hτ_abs (by positivity)
          _ = ε / 2 := by field_simp
    _ = ε * ‖g‖ := by ring

end EvenHeatDuhamel

end TauCeti.PDE
