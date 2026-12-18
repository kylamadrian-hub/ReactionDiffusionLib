module

public import PaperLib.Dynamics.FixedPoints.DyadicIndex
public import PaperLib.Dynamics.FixedPoints.IndexPullback
public import PaperLib.Dynamics.PeriodicPts.HomotopyPeriodicTrace

/-!
# Neighborhood Retracts, Fixed-Point Index Commutativity, and Presentation Independence

Extra-dimension admissibility for `Dynamics.extraDimMap`, the composition fixed-point bijection
$\mathrm{Fix}(g \circ f) \simeq \mathrm{Fix}(f \circ g)$, linear shear homotopies on products of
real topological vector spaces, Dold's commutativity theorem, bundled neighborhood retractions
(`Dynamics.NeighborhoodRetraction`, `Dynamics.EuclideanNeighborhoodRetraction`), shrunk and
unshrunk fixed-point index transfers with presentation independence, compact Hausdorff global
nullhomotopy normalization, and concrete `[-1, 1] ⊆ ℝ` retraction witnesses via `DyadicIndex`.

## Main declarations

- `Dynamics.iterateFixedLocus_extraDimMap`, `Dynamics.IsIterateAdmissiblePair.extraDimMap`,
  `Dynamics.fixedPointsCompEquiv`: extra-dimension admissibility and $\mathrm{Fix}(g \circ f)
  \simeq \mathrm{Fix}(f \circ g)$.
- `Dynamics.commutativityBaseMap`, `Dynamics.commutativityHomotopyOne`,
  `Dynamics.commutativityHomotopyTwo`, `Dynamics.IsExtraDimCompatible`,
  `Dynamics.IsExtraDimCompatible.apply_comp_eq`, `Dynamics.fixedPointIndex_comp_eq`: linear shear
  homotopies and Dold's commutativity theorem.
- `Dynamics.NeighborhoodRetraction`, `Dynamics.EuclideanNeighborhoodRetraction`,
  `Dynamics.NeighborhoodRetraction.shrunkFixedPointIndex`,
  `Dynamics.NeighborhoodRetraction.unshrunkFixedPointIndex`,
  `Dynamics.NeighborhoodRetraction.isFixedPointIndex_shrunkFixedPointIndex`,
  `Dynamics.NeighborhoodRetraction.isFixedPointIndex_unshrunkFixedPointIndex`,
  `Dynamics.NeighborhoodRetraction.shrunkFixedPointIndex_eq_of_isExtraDimCompatible`,
  `Dynamics.NeighborhoodRetraction.unshrunkFixedPointIndex_eq_of_isExtraDimCompatible`.
- `Dynamics.isIterateAdmissiblePair_univ_of_compactSpace`,
  `Dynamics.isIterateAdmissibleHomotopy_univ_of_compactSpace`,
  `Dynamics.IsFixedPointIndex.apply_univ_eq_one_of_nullhomotopic`,
  `Dynamics.fixedPointIndex_univ_eq_one_of_nullhomotopic`, `Dynamics.unitIntervalRetraction`.
-/

@[expose] public section

namespace Dynamics

open Function Set Filter Topology

section ExtraDimAndCompositionEquiv

variable {X Y : Type*}

/-- For $n \ge 1$ and $c \in \overline{W}$, `iterateFixedLocus n (extraDimMap f c) (V ×ˢ W)` equals
`iterateFixedLocus n f V ×ˢ {c}`. -/
theorem iterateFixedLocus_extraDimMap [TopologicalSpace X] [TopologicalSpace Y]
    {n : ℕ} (hn : 0 < n) (f : X → X) (V : Set X) {W : Set Y} {c : Y} (hc : c ∈ closure W) :
    iterateFixedLocus n (extraDimMap f c) (V ×ˢ W) =
      iterateFixedLocus n f V ×ˢ ({c} : Set Y) := by
  ext ⟨x, y⟩; simp only [mem_iterateFixedLocus, iterate_extraDimMap hn, extraDimMap_apply,
    Prod.mk.injEq, closure_prod_eq, mem_prod, mem_singleton_iff]
  exact ⟨fun ⟨⟨hx1, rfl⟩, hx2, _⟩ ↦ ⟨⟨hx1, hx2⟩, rfl⟩,
    fun ⟨⟨hx1, hx2⟩, rfl⟩ ↦ ⟨⟨hx1, rfl⟩, hx2, hc⟩⟩
/-- Extra-dimension admissibility: if $(f, V)$ is $n$-admissible ($n \ge 1$), $W$ is open, and
$c \in W$, then `(extraDimMap f c, V ×ˢ W)` is $n$-admissible. -/
theorem IsIterateAdmissiblePair.extraDimMap [TopologicalSpace X] [TopologicalSpace Y]
    {n : ℕ} (hn : 0 < n) {f : X → X} {V : Set X} (hf : IsIterateAdmissiblePair n f V)
    {W : Set Y} (hW : IsOpen W) {c : Y} (hc : c ∈ W) :
    IsIterateAdmissiblePair n (Dynamics.extraDimMap f c) (V ×ˢ W) := by
  refine ⟨hf.isOpen.prod hW, ?_, ?_, ?_⟩
  · rw [iterate_extraDimMap hn, closure_prod_eq]
    exact (hf.continuousOn.comp continuous_fst.continuousOn
      fun _ (hp : _ ∈ closure V ×ˢ closure W) ↦ hp.1).prodMk continuousOn_const
  · rw [iterateFixedLocus_extraDimMap hn f V (subset_closure hc)]
    exact prod_mono hf.subset (singleton_subset_iff.mpr hc)
  · rw [iterateFixedLocus_extraDimMap hn f V (subset_closure hc)]
    exact hf.isCompact.prod isCompact_singleton
/-- Forward restriction $x \mapsto f(x)$ from $\mathrm{Fix}(g \circ f)$ to
$\mathrm{Fix}(f \circ g)$. -/
def fixedPtMapToComposition (f : X → Y) (g : Y → X) (x : fixedPoints (g ∘ f)) :
    fixedPoints (f ∘ g) := ⟨f x.1, congrArg f x.2.eq⟩
/-- Definitional equality for `Dynamics.fixedPtMapToComposition`. -/
theorem fixedPtMapToComposition_def (f : X → Y) (g : Y → X) :
    fixedPtMapToComposition f g = fun x ↦ ⟨f x.1, congrArg f x.2.eq⟩ := rfl
/-- Coercion of `Dynamics.fixedPtMapToComposition` evaluates $f$ on the underlying point. -/
@[simp, grind =] theorem fixedPtMapToComposition_coe (f : X → Y) (g : Y → X)
    (x : fixedPoints (g ∘ f)) : (fixedPtMapToComposition f g x : Y) = f x.1 := rfl
/-- Backward restriction $y \mapsto g(y)$ from $\mathrm{Fix}(f \circ g)$ to
$\mathrm{Fix}(g \circ f)$. -/
def fixedPtMapFromComposition (f : X → Y) (g : Y → X) (y : fixedPoints (f ∘ g)) :
    fixedPoints (g ∘ f) := ⟨g y.1, congrArg g y.2.eq⟩
/-- Definitional equality for `Dynamics.fixedPtMapFromComposition`. -/
theorem fixedPtMapFromComposition_def (f : X → Y) (g : Y → X) :
    fixedPtMapFromComposition f g = fun y ↦ ⟨g y.1, congrArg g y.2.eq⟩ := rfl
/-- Coercion of `Dynamics.fixedPtMapFromComposition` evaluates $g$ on the underlying point. -/
@[simp, grind =] theorem fixedPtMapFromComposition_coe (f : X → Y) (g : Y → X)
    (y : fixedPoints (f ∘ g)) : (fixedPtMapFromComposition f g y : X) = g y.1 := rfl
/-- Left-inverse identity between `fixedPtMapFromComposition` and `fixedPtMapToComposition`. -/
@[simp, grind =] theorem fixedPtMapFromComposition_fixedPtMapToComposition (f : X → Y) (g : Y → X)
    (x : fixedPoints (g ∘ f)) :
    fixedPtMapFromComposition f g (fixedPtMapToComposition f g x) = x := Subtype.ext x.2.eq
/-- Right-inverse identity between `fixedPtMapToComposition` and `fixedPtMapFromComposition`. -/
@[simp, grind =] theorem fixedPtMapToComposition_fixedPtMapFromComposition (f : X → Y) (g : Y → X)
    (y : fixedPoints (f ∘ g)) :
    fixedPtMapToComposition f g (fixedPtMapFromComposition f g y) = y := Subtype.ext y.2.eq
/-- Canonical bijection $\mathrm{Fix}(g \circ f) \simeq \mathrm{Fix}(f \circ g)$. -/
def fixedPointsCompEquiv (f : X → Y) (g : Y → X) :
    fixedPoints (g ∘ f) ≃ fixedPoints (f ∘ g) :=
  ⟨fixedPtMapToComposition f g, fixedPtMapFromComposition f g,
    fixedPtMapFromComposition_fixedPtMapToComposition f g,
    fixedPtMapToComposition_fixedPtMapFromComposition f g⟩
/-- Forward evaluation of `Dynamics.fixedPointsCompEquiv` coerced to $Y$. -/
@[simp, grind =] theorem fixedPointsCompEquiv_apply (f : X → Y) (g : Y → X)
    (x : fixedPoints (g ∘ f)) : (fixedPointsCompEquiv f g x : Y) = f x.1 := rfl
/-- Inverse evaluation of `Dynamics.fixedPointsCompEquiv` coerced to $X$. -/
@[simp, grind =] theorem fixedPointsCompEquiv_symm_apply (f : X → Y) (g : Y → X)
    (y : fixedPoints (f ∘ g)) : ((fixedPointsCompEquiv f g).symm y : X) = g y.1 := rfl
end ExtraDimAndCompositionEquiv
section CommutativityHomotopies
variable {E₁ E₂ : Type*}
/-- Exchange map $B_{f,g}(x, y) = (g(y), f(x))$ on $E_1 \times E_2$. -/
def commutativityBaseMap (f : E₁ → E₂) (g : E₂ → E₁) (p : E₁ × E₂) : E₁ × E₂ := (g p.2, f p.1)
/-- Definitional equality for `Dynamics.commutativityBaseMap`. -/
theorem commutativityBaseMap_def (f : E₁ → E₂) (g : E₂ → E₁) :
    commutativityBaseMap f g = fun p ↦ (g p.2, f p.1) := rfl
/-- Pointwise evaluation formula for `Dynamics.commutativityBaseMap`. -/
@[simp, grind =] theorem commutativityBaseMap_apply (f : E₁ → E₂) (g : E₂ → E₁) (p : E₁ × E₂) :
    commutativityBaseMap f g p = (g p.2, f p.1) := rfl
section ShearModOne
variable [AddCommGroup E₁] [Module ℝ E₁]
/-- First forward shear homotopy $H^{(1)}_t(x, y) = (t\, g(f(x)) + (1 - t)\, g(y), f(x))$. -/
def commutativityHomotopyOne (f : E₁ → E₂) (g : E₂ → E₁) (t : ℝ) (p : E₁ × E₂) : E₁ × E₂ :=
  (t • g (f p.1) + (1 - t) • g p.2, f p.1)
/-- Definitional equality for `Dynamics.commutativityHomotopyOne`. -/
theorem commutativityHomotopyOne_def (f : E₁ → E₂) (g : E₂ → E₁) :
    commutativityHomotopyOne f g = fun t p ↦ (t • g (f p.1) + (1 - t) • g p.2, f p.1) := rfl
/-- Pointwise evaluation formula for `Dynamics.commutativityHomotopyOne`. -/
@[simp, grind =] theorem commutativityHomotopyOne_apply (f : E₁ → E₂) (g : E₂ → E₁) (t : ℝ)
    (p : E₁ × E₂) :
    commutativityHomotopyOne f g t p = (t • g (f p.1) + (1 - t) • g p.2, f p.1) := rfl
/-- Second symmetric shear homotopy $H^{(2,\mathrm{symm})}_t(x, y) = ((1 - t)\, g(y), f(g(y)))$. -/
def commutativityHomotopySymmTwo (f : E₁ → E₂) (g : E₂ → E₁) (t : ℝ) (p : E₁ × E₂) : E₁ × E₂ :=
  ((1 - t) • g p.2, f (g p.2))
/-- Definitional equality for `Dynamics.commutativityHomotopySymmTwo`. -/
theorem commutativityHomotopySymmTwo_def (f : E₁ → E₂) (g : E₂ → E₁) :
    commutativityHomotopySymmTwo f g = fun t p ↦ ((1 - t) • g p.2, f (g p.2)) := rfl
/-- Pointwise evaluation formula for `Dynamics.commutativityHomotopySymmTwo`. -/
@[simp, grind =] theorem commutativityHomotopySymmTwo_apply (f : E₁ → E₂) (g : E₂ → E₁) (t : ℝ)
    (p : E₁ × E₂) : commutativityHomotopySymmTwo f g t p = ((1 - t) • g p.2, f (g p.2)) := rfl
/-- At $t = 0$, `commutativityHomotopyOne f g 0` equals `commutativityBaseMap f g`. -/
@[simp] theorem commutativityHomotopyOne_zero (f : E₁ → E₂) (g : E₂ → E₁) :
    commutativityHomotopyOne f g 0 = commutativityBaseMap f g := by ext ⟨x, y⟩ <;> simp
/-- At $t = 1$, `commutativityHomotopySymmTwo f g 1` maps $(x, y)$ to $(0, (f \circ g)(y))$. -/
@[simp] theorem commutativityHomotopySymmTwo_one (f : E₁ → E₂) (g : E₂ → E₁) :
    commutativityHomotopySymmTwo f g 1 = fun p : E₁ × E₂ ↦ (0, (f ∘ g) p.2) := by
  ext ⟨x, y⟩ <;> simp
/-- Fixed-point characterization of `commutativityHomotopyOne f g t`. -/
theorem isFixedPt_commutativityHomotopyOne_iff (f : E₁ → E₂) (g : E₂ → E₁) (t : ℝ) (p : E₁ × E₂) :
    IsFixedPt (commutativityHomotopyOne f g t) p ↔ g (f p.1) = p.1 ∧ p.2 = f p.1 := by
  rcases p with ⟨x, y⟩; simp only [IsFixedPt, commutativityHomotopyOne_apply, Prod.ext_iff]
  exact ⟨fun ⟨h1, rfl⟩ ↦ ⟨by rwa [← add_smul, add_sub_cancel, one_smul] at h1, rfl⟩,
    fun ⟨hx, rfl⟩ ↦ ⟨by rw [← add_smul, add_sub_cancel, one_smul, hx], rfl⟩⟩
/-- Fixed-point characterization of `commutativityHomotopySymmTwo f g t`. -/
theorem isFixedPt_commutativityHomotopySymmTwo_iff (f : E₁ → E₂) (g : E₂ → E₁) (t : ℝ)
    (p : E₁ × E₂) :
    IsFixedPt (commutativityHomotopySymmTwo f g t) p ↔
      p.1 = (1 - t) • g p.2 ∧ f (g p.2) = p.2 := by
  rcases p with ⟨x, y⟩; simp [IsFixedPt, Prod.ext_iff, eq_comm (b := x)]
/-- For all $t \in \mathbb{R}$, $\mathrm{Fix}(H^{(1)}_t) = \mathrm{Fix}(B_{f,g})$. -/
theorem fixedPoints_commutativityHomotopyOne (f : E₁ → E₂) (g : E₂ → E₁) (t : ℝ) :
    fixedPoints (commutativityHomotopyOne f g t) = fixedPoints (commutativityBaseMap f g) := by
  ext p; rw [mem_fixedPoints, isFixedPt_commutativityHomotopyOne_iff,
    ← isFixedPt_commutativityHomotopyOne_iff f g 0, commutativityHomotopyOne_zero, mem_fixedPoints]
/-- At $t = 0$, $\mathrm{Fix}(H^{(2,\mathrm{symm})}_0) = \mathrm{Fix}(B_{f,g})$. -/
theorem fixedPoints_commutativityHomotopySymmTwo_zero (f : E₁ → E₂) (g : E₂ → E₁) :
    fixedPoints (commutativityHomotopySymmTwo f g 0) = fixedPoints (commutativityBaseMap f g) := by
  ext ⟨x, y⟩; rw [mem_fixedPoints, isFixedPt_commutativityHomotopySymmTwo_iff, sub_zero, one_smul,
    mem_fixedPoints]; simp only [IsFixedPt, commutativityBaseMap_apply, Prod.ext_iff]
  exact ⟨fun ⟨hx, hy⟩ ↦ ⟨hx.symm, hx ▸ hy⟩, fun ⟨hx, hy⟩ ↦ ⟨hx.symm, hx.symm ▸ hy⟩⟩
end ShearModOne
section ShearModTwo
variable [AddCommGroup E₂] [Module ℝ E₂]
/-- Second forward shear homotopy $H^{(2)}_t(x, y) = (g(f(x)), (1 - t)\, f(x))$. -/
def commutativityHomotopyTwo (f : E₁ → E₂) (g : E₂ → E₁) (t : ℝ) (p : E₁ × E₂) : E₁ × E₂ :=
  (g (f p.1), (1 - t) • f p.1)
/-- Definitional equality for `Dynamics.commutativityHomotopyTwo`. -/
theorem commutativityHomotopyTwo_def (f : E₁ → E₂) (g : E₂ → E₁) :
    commutativityHomotopyTwo f g = fun t p ↦ (g (f p.1), (1 - t) • f p.1) := rfl
/-- Pointwise evaluation formula for `Dynamics.commutativityHomotopyTwo`. -/
@[simp, grind =] theorem commutativityHomotopyTwo_apply (f : E₁ → E₂) (g : E₂ → E₁) (t : ℝ)
    (p : E₁ × E₂) : commutativityHomotopyTwo f g t p = (g (f p.1), (1 - t) • f p.1) := rfl
/-- First symmetric shear homotopy $H^{(1,\mathrm{symm})}_t(x, y)$. -/
def commutativityHomotopySymmOne (f : E₁ → E₂) (g : E₂ → E₁) (t : ℝ) (p : E₁ × E₂) : E₁ × E₂ :=
  (g p.2, (1 - t) • f p.1 + t • f (g p.2))
/-- Definitional equality for `Dynamics.commutativityHomotopySymmOne`. -/
theorem commutativityHomotopySymmOne_def (f : E₁ → E₂) (g : E₂ → E₁) :
    commutativityHomotopySymmOne f g = fun t p ↦ (g p.2, (1 - t) • f p.1 + t • f (g p.2)) := rfl
/-- Pointwise evaluation formula for `Dynamics.commutativityHomotopySymmOne`. -/
@[simp, grind =] theorem commutativityHomotopySymmOne_apply (f : E₁ → E₂) (g : E₂ → E₁) (t : ℝ)
    (p : E₁ × E₂) :
    commutativityHomotopySymmOne f g t p = (g p.2, (1 - t) • f p.1 + t • f (g p.2)) := rfl
/-- At $t = 1$, `commutativityHomotopyTwo f g 1` equals `extraDimMap (g ∘ f) 0`. -/
@[simp] theorem commutativityHomotopyTwo_one (f : E₁ → E₂) (g : E₂ → E₁) :
    commutativityHomotopyTwo f g 1 = extraDimMap (g ∘ f) 0 := by ext ⟨x, y⟩ <;> simp
/-- At $t = 0$, `commutativityHomotopySymmOne f g 0` equals `commutativityBaseMap f g`. -/
@[simp] theorem commutativityHomotopySymmOne_zero (f : E₁ → E₂) (g : E₂ → E₁) :
    commutativityHomotopySymmOne f g 0 = commutativityBaseMap f g := by ext ⟨x, y⟩ <;> simp
/-- At $t = 1$, `commutativityHomotopyOne f g 1` matches `commutativityHomotopyTwo f g 0`. -/
@[simp] theorem commutativityHomotopyOne_one [AddCommGroup E₁] [Module ℝ E₁]
    (f : E₁ → E₂) (g : E₂ → E₁) :
    commutativityHomotopyOne f g 1 = commutativityHomotopyTwo f g 0 := by ext ⟨x, y⟩ <;> simp
/-- At $t = 1$, `commutativityHomotopySymmOne f g 1` matches
`commutativityHomotopySymmTwo f g 0`. -/
@[simp] theorem commutativityHomotopySymmOne_one [AddCommGroup E₁] [Module ℝ E₁]
    (f : E₁ → E₂) (g : E₂ → E₁) :
    commutativityHomotopySymmOne f g 1 = commutativityHomotopySymmTwo f g 0 := by
  ext ⟨x, y⟩ <;> simp
/-- Fixed-point characterization of `commutativityHomotopyTwo f g t`. -/
theorem isFixedPt_commutativityHomotopyTwo_iff (f : E₁ → E₂) (g : E₂ → E₁) (t : ℝ) (p : E₁ × E₂) :
    IsFixedPt (commutativityHomotopyTwo f g t) p ↔ g (f p.1) = p.1 ∧ p.2 = (1 - t) • f p.1 := by
  rcases p with ⟨x, y⟩; simp [IsFixedPt, Prod.ext_iff, eq_comm (b := y)]
/-- Fixed-point characterization of `commutativityHomotopySymmOne f g t`. -/
theorem isFixedPt_commutativityHomotopySymmOne_iff (f : E₁ → E₂) (g : E₂ → E₁) (t : ℝ)
    (p : E₁ × E₂) :
    IsFixedPt (commutativityHomotopySymmOne f g t) p ↔ p.1 = g p.2 ∧ f (g p.2) = p.2 := by
  rcases p with ⟨x, y⟩; simp only [IsFixedPt, commutativityHomotopySymmOne_apply, Prod.ext_iff]
  exact ⟨fun ⟨rfl, h2⟩ ↦ ⟨rfl, by rwa [← add_smul, sub_add_cancel, one_smul] at h2⟩,
    fun ⟨rfl, hy⟩ ↦ ⟨rfl, by rw [← add_smul, sub_add_cancel, one_smul, hy]⟩⟩
/-- At $t = 0$, $\mathrm{Fix}(H^{(2)}_0) = \mathrm{Fix}(B_{f,g})$. -/
theorem fixedPoints_commutativityHomotopyTwo_zero (f : E₁ → E₂) (g : E₂ → E₁) :
    fixedPoints (commutativityHomotopyTwo f g 0) = fixedPoints (commutativityBaseMap f g) := by
  ext ⟨x, y⟩; rw [mem_fixedPoints, isFixedPt_commutativityHomotopyTwo_iff, sub_zero, one_smul,
    mem_fixedPoints]; simp only [IsFixedPt, commutativityBaseMap_apply, Prod.ext_iff]
  exact ⟨fun ⟨hx, hy⟩ ↦ ⟨hy.symm ▸ hx, hy.symm⟩, fun ⟨hx, hy⟩ ↦ ⟨hy ▸ hx, hy.symm⟩⟩
/-- For all $t \in \mathbb{R}$, $\mathrm{Fix}(H^{(1,\mathrm{symm})}_t) = \mathrm{Fix}(B_{f,g})$. -/
theorem fixedPoints_commutativityHomotopySymmOne (f : E₁ → E₂) (g : E₂ → E₁) (t : ℝ) :
    fixedPoints (commutativityHomotopySymmOne f g t) = fixedPoints (commutativityBaseMap f g) := by
  ext p; rw [mem_fixedPoints, isFixedPt_commutativityHomotopySymmOne_iff,
    ← isFixedPt_commutativityHomotopySymmOne_iff f g 0, commutativityHomotopySymmOne_zero,
    mem_fixedPoints]
end ShearModTwo
/-- $1$-admissibility of `commutativityHomotopyOne f g` on $W_1 \times W_2$. -/
theorem isIterateAdmissibleHomotopy_commutativityHomotopyOne
    [TopologicalSpace E₁] [AddCommGroup E₁] [Module ℝ E₁] [IsTopologicalAddGroup E₁]
    [ContinuousSMul ℝ E₁] [TopologicalSpace E₂]
    {f : E₁ → E₂} {g : E₂ → E₁} {W₁ : Set E₁} {W₂ : Set E₂}
    (hgf : IsIterateAdmissiblePair 1 (g ∘ f) W₁) (hW₂ : IsOpen W₂)
    (hf : ContinuousOn f (closure W₁)) (hg : ContinuousOn g (closure W₂))
    (hmaps : MapsTo f (iterateFixedLocus 1 (g ∘ f) W₁) W₂) :
    IsIterateAdmissibleHomotopy 1 (commutativityHomotopyOne f g) (W₁ ×ˢ W₂) := by
  have hlocus : homotopyIterateFixedLocus 1 (commutativityHomotopyOne f g) (W₁ ×ˢ W₂) =
      Icc (0 : ℝ) 1 ×ˢ ((fun x ↦ (x, f x)) '' iterateFixedLocus 1 (g ∘ f) W₁) := by
    ext ⟨t, x, y⟩
    simp only [mem_homotopyIterateFixedLocus, mem_iterateFixedLocus, iterate_one, closure_prod_eq,
      mem_prod, mem_image, Prod.mk.injEq]
    rw [show commutativityHomotopyOne f g t (x, y) = (x, y) ↔
      IsFixedPt (commutativityHomotopyOne f g t) (x, y) from Iff.rfl,
      isFixedPt_commutativityHomotopyOne_iff]
    refine ⟨fun ⟨ht, ⟨hxW, _⟩, hx, hy⟩ ↦ ⟨ht, x, ⟨hx, hxW⟩, rfl, hy.symm⟩, ?_⟩
    rintro ⟨ht, x', ⟨hx', hx'W⟩, rfl, rfl⟩
    exact ⟨ht, ⟨hx'W, subset_closure (hmaps ⟨hx', hx'W⟩)⟩, hx', rfl⟩
  have h1 : ContinuousOn (fun q : ℝ × E₁ × E₂ ↦ q.2.1) (Icc 0 1 ×ˢ closure (W₁ ×ˢ W₂)) :=
    continuous_fst.continuousOn.comp continuousOn_snd fun _ hq ↦ hq.2
  have h2 : ContinuousOn (fun q : ℝ × E₁ × E₂ ↦ q.2.2) (Icc 0 1 ×ˢ closure (W₁ ×ˢ W₂)) :=
    continuous_snd.continuousOn.comp continuousOn_snd fun _ hq ↦ hq.2
  have hp1 : ∀ q ∈ Icc (0 : ℝ) 1 ×ˢ closure (W₁ ×ˢ W₂), q.2.1 ∈ closure W₁ :=
    fun _ hq ↦ ((closure_prod_eq (s := W₁) (t := W₂)).symm ▸ hq.2).1
  have hp2 : ∀ q ∈ Icc (0 : ℝ) 1 ×ˢ closure (W₁ ×ˢ W₂), q.2.2 ∈ closure W₂ :=
    fun _ hq ↦ ((closure_prod_eq (s := W₁) (t := W₂)).symm ▸ hq.2).2
  refine ⟨hgf.isOpen.prod hW₂, (((continuousOn_fst.smul (hgf.continuousOn.comp h1 hp1)).add
      ((continuousOn_const.sub continuousOn_fst).smul (hg.comp h2 hp2))).prodMk (hf.comp h1 hp1)),
    ?_, hlocus ▸ isCompact_Icc.prod
      (hgf.isCompact.image_of_continuousOn (continuousOn_id.prodMk (hf.mono fun _ hx ↦ hx.2)))⟩
  rw [hlocus]; rintro ⟨t, _, _⟩ ⟨ht, x, hx, rfl, rfl⟩; exact ⟨ht, hgf.subset hx, hmaps hx⟩
/-- $1$-admissibility of `commutativityHomotopyTwo f g` on $W_1 \times E_2$. -/
theorem isIterateAdmissibleHomotopy_commutativityHomotopyTwo [TopologicalSpace E₁]
    [TopologicalSpace E₂] [AddCommGroup E₂] [Module ℝ E₂] [ContinuousSMul ℝ E₂]
    {f : E₁ → E₂} {g : E₂ → E₁} {W₁ : Set E₁}
    (hgf : IsIterateAdmissiblePair 1 (g ∘ f) W₁) (hf : ContinuousOn f (closure W₁)) :
    IsIterateAdmissibleHomotopy 1 (commutativityHomotopyTwo f g) (W₁ ×ˢ (univ : Set E₂)) := by
  have hlocus : homotopyIterateFixedLocus 1 (commutativityHomotopyTwo f g) (W₁ ×ˢ univ) =
      (fun p : ℝ × E₁ ↦ (p.1, p.2, (1 - p.1) • f p.2)) ''
        (Icc (0 : ℝ) 1 ×ˢ iterateFixedLocus 1 (g ∘ f) W₁) := by
    ext ⟨t, x, y⟩
    simp only [mem_homotopyIterateFixedLocus, mem_iterateFixedLocus, iterate_one, closure_prod_eq,
      closure_univ, mem_prod, mem_univ, and_true, mem_image, Prod.exists, Prod.mk.injEq]
    rw [show commutativityHomotopyTwo f g t (x, y) = (x, y) ↔
      IsFixedPt (commutativityHomotopyTwo f g t) (x, y) from Iff.rfl,
      isFixedPt_commutativityHomotopyTwo_iff]
    exact ⟨fun ⟨ht, hxW, hx, hy⟩ ↦ ⟨t, x, ⟨ht, hx, hxW⟩, rfl, rfl, hy.symm⟩,
      fun ⟨_, _, ⟨ht, hx, hxW⟩, rfl, rfl, hy⟩ ↦ ⟨ht, hxW, hx, hy.symm⟩⟩
  have h1 : ContinuousOn (fun q : ℝ × E₁ × E₂ ↦ q.2.1) (Icc 0 1 ×ˢ closure (W₁ ×ˢ univ)) :=
    continuous_fst.continuousOn.comp continuousOn_snd fun _ hq ↦ hq.2
  have hp1 : ∀ q ∈ Icc (0 : ℝ) 1 ×ˢ closure (W₁ ×ˢ (univ : Set E₂)), q.2.1 ∈ closure W₁ :=
    fun _ hq ↦ ((closure_prod_eq (s := W₁) (t := (univ : Set E₂))).symm ▸ hq.2).1
  refine ⟨hgf.isOpen.prod isOpen_univ, (hgf.continuousOn.comp h1 hp1).prodMk
      ((continuousOn_const.sub continuousOn_fst).smul (hf.comp h1 hp1)), ?_, ?_⟩
  · rw [hlocus]; rintro _ ⟨⟨t, x⟩, ⟨ht, hx⟩, rfl⟩; exact ⟨ht, hgf.subset hx, trivial⟩
  · rw [hlocus]
    exact (isCompact_Icc.prod hgf.isCompact).image_of_continuousOn
      (continuousOn_fst.prodMk (continuousOn_snd.prodMk
        ((continuousOn_const.sub continuousOn_fst).smul
          (hf.comp continuousOn_snd fun _ hp ↦ hp.2.2))))
/-- $1$-admissibility of `commutativityHomotopySymmOne f g` on $W_1 \times W_2$. -/
theorem isIterateAdmissibleHomotopy_commutativityHomotopySymmOne [TopologicalSpace E₁]
    [TopologicalSpace E₂] [AddCommGroup E₂] [Module ℝ E₂] [IsTopologicalAddGroup E₂]
    [ContinuousSMul ℝ E₂] {f : E₁ → E₂} {g : E₂ → E₁} {W₁ : Set E₁} {W₂ : Set E₂}
    (hfg : IsIterateAdmissiblePair 1 (f ∘ g) W₂) (hW₁ : IsOpen W₁)
    (hf : ContinuousOn f (closure W₁)) (hg : ContinuousOn g (closure W₂))
    (hmaps : MapsTo g (iterateFixedLocus 1 (f ∘ g) W₂) W₁) :
    IsIterateAdmissibleHomotopy 1 (commutativityHomotopySymmOne f g) (W₁ ×ˢ W₂) := by
  have hbase := (isIterateAdmissibleHomotopy_commutativityHomotopyOne hfg hW₁ hg hf hmaps
    ).comapHomeomorph (Homeomorph.prodComm E₂ E₁)
  have hfun : (fun t ↦ ⇑(Homeomorph.prodComm E₂ E₁) ∘ commutativityHomotopyOne g f t ∘
      ⇑(Homeomorph.prodComm E₂ E₁).symm) = commutativityHomotopySymmOne f g := by
    ext t ⟨x, y⟩ <;> simp [add_comm]
  have hset : (⇑(Homeomorph.prodComm E₂ E₁).symm ⁻¹' (W₂ ×ˢ W₁)) = W₁ ×ˢ W₂ := by ext ⟨x, y⟩; simp
  rwa [hfun, hset] at hbase
/-- $1$-admissibility of `commutativityHomotopySymmTwo f g` on $E_1 \times W_2$. -/
theorem isIterateAdmissibleHomotopy_commutativityHomotopySymmTwo
    [TopologicalSpace E₁] [AddCommGroup E₁] [Module ℝ E₁] [ContinuousSMul ℝ E₁]
    [TopologicalSpace E₂] {f : E₁ → E₂} {g : E₂ → E₁} {W₂ : Set E₂}
    (hfg : IsIterateAdmissiblePair 1 (f ∘ g) W₂) (hg : ContinuousOn g (closure W₂)) :
    IsIterateAdmissibleHomotopy 1 (commutativityHomotopySymmTwo f g) ((univ : Set E₁) ×ˢ W₂) := by
  have hbase := (isIterateAdmissibleHomotopy_commutativityHomotopyTwo hfg hg).comapHomeomorph
    (Homeomorph.prodComm E₂ E₁)
  have hfun : (fun t ↦ ⇑(Homeomorph.prodComm E₂ E₁) ∘ commutativityHomotopyTwo g f t ∘
      ⇑(Homeomorph.prodComm E₂ E₁).symm) = commutativityHomotopySymmTwo f g := by
    ext t ⟨x, y⟩ <;> simp
  have hset : (⇑(Homeomorph.prodComm E₂ E₁).symm ⁻¹' (W₂ ×ˢ univ)) = univ ×ˢ W₂ := by
    ext ⟨x, y⟩; simp
  rwa [hfun, hset] at hbase
/-- Homotopy invariance and excision identify `idx₁₂ (extraDimMap (g ∘ f) 0) (W₁ ×ˢ univ)` with
`idx₁₂ (commutativityBaseMap f g) (W₁ ×ˢ W₂)`. -/
theorem IsFixedPointIndex.apply_extraDimMap_univ_eq_commutativityBaseMap
    [TopologicalSpace E₁] [AddCommGroup E₁] [Module ℝ E₁] [IsTopologicalAddGroup E₁]
    [ContinuousSMul ℝ E₁] [TopologicalSpace E₂] [AddCommGroup E₂] [Module ℝ E₂]
    [ContinuousSMul ℝ E₂] {idx₁₂ : (E₁ × E₂ → E₁ × E₂) → Set (E₁ × E₂) → ℤ}
    (hidx₁₂ : IsFixedPointIndex idx₁₂) {f : E₁ → E₂} {g : E₂ → E₁} {W₁ : Set E₁} {W₂ : Set E₂}
    (hgf : IsIterateAdmissiblePair 1 (g ∘ f) W₁) (hW₂ : IsOpen W₂)
    (hf : ContinuousOn f (closure W₁)) (hg : ContinuousOn g (closure W₂))
    (hmaps : MapsTo f (iterateFixedLocus 1 (g ∘ f) W₁) W₂) :
    idx₁₂ (extraDimMap (g ∘ f) 0) (W₁ ×ˢ univ) =
      idx₁₂ (commutativityBaseMap f g) (W₁ ×ˢ W₂) := by
  have hH₁ := isIterateAdmissibleHomotopy_commutativityHomotopyOne hgf hW₂ hf hg hmaps
  have hH₂ := isIterateAdmissibleHomotopy_commutativityHomotopyTwo hgf hf
  have h1 := hidx₁₂.homotopy hH₁
  rw [commutativityHomotopyOne_zero, commutativityHomotopyOne_one] at h1
  have h2 := hidx₁₂.homotopy hH₂; rw [commutativityHomotopyTwo_one] at h2
  have hsub : iterateFixedLocus 1 (commutativityHomotopyTwo f g 0) (W₁ ×ˢ univ) ⊆ W₁ ×ˢ W₂ := by
    rintro ⟨x, y⟩ ⟨hx, hxW⟩
    rw [iterate_one, mem_fixedPoints, isFixedPt_commutativityHomotopyTwo_iff, sub_zero,
      one_smul] at hx
    have hxloc : x ∈ iterateFixedLocus 1 (g ∘ f) W₁ :=
      ⟨hx.1, ((closure_prod_eq (s := W₁) (t := (univ : Set E₂))).symm ▸ hxW).1⟩
    exact ⟨hgf.subset hxloc, hx.2.symm ▸ hmaps hxloc⟩
  have hexc := hidx₁₂.excision hH₂.at_zero
    (hgf.isOpen.prod hW₂) (prod_mono Subset.rfl (subset_univ W₂)) hsub
  exact (h2.symm.trans hexc).trans h1.symm
section ExtraDimCompatibleDefs
variable [TopologicalSpace E₁] [Zero E₁] [TopologicalSpace E₂] [Zero E₂]
/-- Extra-dimension compatibility of fixed-point indices on $(E_1, E_2, E_1 \times E_2)$. -/
def IsExtraDimCompatible (idx₁ : (E₁ → E₁) → Set E₁ → ℤ) (idx₂ : (E₂ → E₂) → Set E₂ → ℤ)
    (idx₁₂ : (E₁ × E₂ → E₁ × E₂) → Set (E₁ × E₂) → ℤ) : Prop :=
  IsFixedPointIndex idx₁ ∧ IsFixedPointIndex idx₂ ∧ IsFixedPointIndex idx₁₂ ∧
    (∀ (h₁ : E₁ → E₁) (W₁ : Set E₁), IsIterateAdmissiblePair 1 h₁ W₁ →
      idx₁ h₁ W₁ = idx₁₂ (extraDimMap h₁ 0) (W₁ ×ˢ univ)) ∧
    (∀ (h₂ : E₂ → E₂) (W₂ : Set E₂), IsIterateAdmissiblePair 1 h₂ W₂ →
      idx₂ h₂ W₂ = idx₁₂ (fun p : E₁ × E₂ ↦ (0, h₂ p.2)) (univ ×ˢ W₂))
/-- Definitional equality for `Dynamics.IsExtraDimCompatible`. -/
theorem isExtraDimCompatible_def (idx₁ : (E₁ → E₁) → Set E₁ → ℤ) (idx₂ : (E₂ → E₂) → Set E₂ → ℤ)
    (idx₁₂ : (E₁ × E₂ → E₁ × E₂) → Set (E₁ × E₂) → ℤ) :
    IsExtraDimCompatible idx₁ idx₂ idx₁₂ =
      (IsFixedPointIndex idx₁ ∧ IsFixedPointIndex idx₂ ∧ IsFixedPointIndex idx₁₂ ∧
        (∀ (h₁ : E₁ → E₁) (W₁ : Set E₁), IsIterateAdmissiblePair 1 h₁ W₁ →
          idx₁ h₁ W₁ = idx₁₂ (extraDimMap h₁ 0) (W₁ ×ˢ univ)) ∧
        (∀ (h₂ : E₂ → E₂) (W₂ : Set E₂), IsIterateAdmissiblePair 1 h₂ W₂ →
          idx₂ h₂ W₂ = idx₁₂ (fun p : E₁ × E₂ ↦ (0, h₂ p.2)) (univ ×ˢ W₂))) := rfl
/-- Unfolded equivalence characterizing `Dynamics.IsExtraDimCompatible`. -/
@[simp, grind =] theorem isExtraDimCompatible_iff (idx₁ : (E₁ → E₁) → Set E₁ → ℤ)
    (idx₂ : (E₂ → E₂) → Set E₂ → ℤ) (idx₁₂ : (E₁ × E₂ → E₁ × E₂) → Set (E₁ × E₂) → ℤ) :
    IsExtraDimCompatible idx₁ idx₂ idx₁₂ ↔
      IsFixedPointIndex idx₁ ∧ IsFixedPointIndex idx₂ ∧ IsFixedPointIndex idx₁₂ ∧
        (∀ (h₁ : E₁ → E₁) (W₁ : Set E₁), IsIterateAdmissiblePair 1 h₁ W₁ →
          idx₁ h₁ W₁ = idx₁₂ (extraDimMap h₁ 0) (W₁ ×ˢ univ)) ∧
        (∀ (h₂ : E₂ → E₂) (W₂ : Set E₂), IsIterateAdmissiblePair 1 h₂ W₂ →
          idx₂ h₂ W₂ = idx₁₂ (fun p : E₁ × E₂ ↦ (0, h₂ p.2)) (univ ×ˢ W₂)) := Iff.rfl
/-- Extracts `IsFixedPointIndex idx₁` from `IsExtraDimCompatible idx₁ idx₂ idx₁₂`. -/
theorem IsExtraDimCompatible.isFixedPointIndex_left {idx₁ : (E₁ → E₁) → Set E₁ → ℤ}
    {idx₂ : (E₂ → E₂) → Set E₂ → ℤ} {idx₁₂ : (E₁ × E₂ → E₁ × E₂) → Set (E₁ × E₂) → ℤ}
    (h : IsExtraDimCompatible idx₁ idx₂ idx₁₂) : IsFixedPointIndex idx₁ := h.1
/-- Extracts `IsFixedPointIndex idx₂` from `IsExtraDimCompatible idx₁ idx₂ idx₁₂`. -/
theorem IsExtraDimCompatible.isFixedPointIndex_right {idx₁ : (E₁ → E₁) → Set E₁ → ℤ}
    {idx₂ : (E₂ → E₂) → Set E₂ → ℤ} {idx₁₂ : (E₁ × E₂ → E₁ × E₂) → Set (E₁ × E₂) → ℤ}
    (h : IsExtraDimCompatible idx₁ idx₂ idx₁₂) : IsFixedPointIndex idx₂ := h.2.1
/-- Extracts `IsFixedPointIndex idx₁₂` from `IsExtraDimCompatible idx₁ idx₂ idx₁₂`. -/
theorem IsExtraDimCompatible.isFixedPointIndex_prod {idx₁ : (E₁ → E₁) → Set E₁ → ℤ}
    {idx₂ : (E₂ → E₂) → Set E₂ → ℤ} {idx₁₂ : (E₁ × E₂ → E₁ × E₂) → Set (E₁ × E₂) → ℤ}
    (h : IsExtraDimCompatible idx₁ idx₂ idx₁₂) : IsFixedPointIndex idx₁₂ := h.2.2.1
end ExtraDimCompatibleDefs
section DoldCommutativity
variable [TopologicalSpace E₁] [AddCommGroup E₁] [Module ℝ E₁] [IsTopologicalAddGroup E₁]
  [ContinuousSMul ℝ E₁] [TopologicalSpace E₂] [AddCommGroup E₂] [Module ℝ E₂]
  [IsTopologicalAddGroup E₂] [ContinuousSMul ℝ E₂]
/-- Dold's commutativity theorem: $I_1(g \circ f, W_1) = I_2(f \circ g, W_2)$. -/
theorem IsExtraDimCompatible.apply_comp_eq
    {idx₁ : (E₁ → E₁) → Set E₁ → ℤ} {idx₂ : (E₂ → E₂) → Set E₂ → ℤ}
    {idx₁₂ : (E₁ × E₂ → E₁ × E₂) → Set (E₁ × E₂) → ℤ}
    (hcompat : IsExtraDimCompatible idx₁ idx₂ idx₁₂)
    {f : E₁ → E₂} {g : E₂ → E₁} {W₁ : Set E₁} {W₂ : Set E₂}
    (hgf : IsIterateAdmissiblePair 1 (g ∘ f) W₁) (hfg : IsIterateAdmissiblePair 1 (f ∘ g) W₂)
    (hf : ContinuousOn f (closure W₁)) (hg : ContinuousOn g (closure W₂))
    (hmaps₁ : MapsTo f (iterateFixedLocus 1 (g ∘ f) W₁) W₂)
    (hmaps₂ : MapsTo g (iterateFixedLocus 1 (f ∘ g) W₂) W₁) :
    idx₁ (g ∘ f) W₁ = idx₂ (f ∘ g) W₂ := by
  have hleft : idx₁ (g ∘ f) W₁ = idx₁₂ (commutativityBaseMap f g) (W₁ ×ˢ W₂) :=
    (hcompat.2.2.2.1 (g ∘ f) W₁ hgf).trans
      (hcompat.isFixedPointIndex_prod.apply_extraDimMap_univ_eq_commutativityBaseMap
        hgf hfg.isOpen hf hg hmaps₁)
  let e := Homeomorph.prodComm E₂ E₁
  have hright_swap := (hcompat.isFixedPointIndex_prod.comapHomeomorph
    e).apply_extraDimMap_univ_eq_commutativityBaseMap hfg hgf.isOpen hg hf hmaps₂
  have hs1 : (⇑e.symm ⁻¹' (W₂ ×ˢ univ)) = (univ : Set E₁) ×ˢ W₂ := by ext ⟨_, _⟩; simp [e]
  have hs2 : (⇑e.symm ⁻¹' (W₂ ×ˢ W₁)) = W₁ ×ˢ W₂ := by ext ⟨_, _⟩; simp [e]
  rw [indexComapHomeomorph_apply, hs1, indexComapHomeomorph_apply, hs2] at hright_swap
  change idx₁₂ (fun p : E₁ × E₂ ↦ (0, (f ∘ g) p.2)) (univ ×ˢ W₂) =
    idx₁₂ (commutativityBaseMap f g) (W₁ ×ˢ W₂) at hright_swap
  exact hleft.trans ((hcompat.2.2.2.2 (f ∘ g) W₂ hfg).trans hright_swap).symm
/-- Typeclass form of Dold's commutativity theorem for `fixedPointIndex`. -/
theorem fixedPointIndex_comp_eq [FixedPointIndexTheory E₁] [FixedPointIndexTheory E₂]
    [FixedPointIndexTheory (E₁ × E₂)]
    (hcompat : IsExtraDimCompatible (fixedPointIndex (X := E₁)) (fixedPointIndex (X := E₂))
      (fixedPointIndex (X := E₁ × E₂)))
    {f : E₁ → E₂} {g : E₂ → E₁} {W₁ : Set E₁} {W₂ : Set E₂}
    (hgf : IsIterateAdmissiblePair 1 (g ∘ f) W₁) (hfg : IsIterateAdmissiblePair 1 (f ∘ g) W₂)
    (hf : ContinuousOn f (closure W₁)) (hg : ContinuousOn g (closure W₂))
    (hmaps₁ : MapsTo f (iterateFixedLocus 1 (g ∘ f) W₁) W₂)
    (hmaps₂ : MapsTo g (iterateFixedLocus 1 (f ∘ g) W₂) W₁) :
    fixedPointIndex (g ∘ f) W₁ = fixedPointIndex (f ∘ g) W₂ :=
  hcompat.apply_comp_eq hgf hfg hf hg hmaps₁ hmaps₂
end DoldCommutativity
end CommutativityHomotopies
section NeighborhoodRetractionTransfer
private lemma exists_isOpen_closure_subset_of_isCompact {E : Type*} [TopologicalSpace E]
    [RegularSpace E] {K U : Set E} (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U) :
    ∃ W : Set E, IsOpen W ∧ K ⊆ W ∧ closure W ⊆ U := by
  have hpoint : ∀ x : K, ∃ W : Set E, IsOpen W ∧ x.1 ∈ W ∧ closure W ⊆ U := fun x ↦ by
    obtain ⟨C, ⟨hC_nhds, hC_closed⟩, hCU⟩ :=
      (closed_nhds_basis x.1).mem_iff.mp (hU.mem_nhds (hKU x.2))
    exact ⟨interior C, isOpen_interior, mem_interior_iff_mem_nhds.mpr hC_nhds,
      (closure_mono interior_subset).trans (hC_closed.closure_eq.symm ▸ hCU)⟩
  choose W hWo hxW hWcl using hpoint
  obtain ⟨s, hsK⟩ := hK.elim_finite_subcover W (fun x ↦ hWo x)
    fun y hy ↦ mem_iUnion.mpr ⟨⟨y, hy⟩, hxW ⟨y, hy⟩⟩
  have hcl : closure (⋃ x ∈ s, W x) ⊆ ⋃ x ∈ s, closure (W x) :=
    closure_minimal (iUnion₂_mono fun _ _ ↦ subset_closure)
      (isClosed_biUnion_finset fun _ _ ↦ isClosed_closure)
  exact ⟨⋃ x ∈ s, W x, isOpen_biUnion fun x _ ↦ hWo x, hsK,
    hcl.trans (iUnion₂_subset fun x _ ↦ hWcl x)⟩
/-- Bundled neighborhood retraction presentation of $X$ in an ambient space $E$, consisting of
`toFun : X → E`, `retract : E → X`, and an open neighborhood `openSet ⊆ E` with
`retract (toFun x) = x`. -/
@[ext] structure NeighborhoodRetraction (X : Type*) [TopologicalSpace X]
    (E : Type*) [TopologicalSpace E] where
  /-- Inclusion map $\iota : X \to E$, ambient retraction $r : E \to X$, and open set $U_0$. -/
  toFun : X → E
  /-- Ambient retraction map $r : E \to X$. -/
  retract : E → X
  /-- Open neighborhood $U_0 \subseteq E$. -/
  openSet : Set E
  /-- Openness of `openSet` in $E$. -/
  isOpen_openSet : IsOpen openSet
  /-- Continuity of `toFun : X → E`. -/
  continuous_toFun : Continuous toFun
  /-- Continuity of `retract` on `openSet`. -/
  continuousOn_retract : ContinuousOn retract openSet
  /-- Every embedded point `toFun x` belongs to `openSet`. -/
  mem_openSet : ∀ x : X, toFun x ∈ openSet
  /-- Left-inverse retraction identity `retract (toFun x) = x`. -/
  retract_toFun : ∀ x : X, retract (toFun x) = x
attribute [simp, grind =] NeighborhoodRetraction.retract_toFun
/-- Euclidean neighborhood retraction presentation of $X$ in $\mathbb{R}^d$ (`Fin d → ℝ`). -/
abbrev EuclideanNeighborhoodRetraction (X : Type*) [TopologicalSpace X] (d : ℕ) :=
  NeighborhoodRetraction X (Fin d → ℝ)
namespace NeighborhoodRetraction
section BasicTransfer
variable {X : Type*} [TopologicalSpace X] {E : Type*} [TopologicalSpace E]
  (R : NeighborhoodRetraction X E)
/-- `toFun` is injective because `retract` is a left inverse. -/
theorem injective_toFun : Injective R.toFun := LeftInverse.injective R.retract_toFun
/-- Transferred self-map $\tilde{f} = \iota \circ f \circ r : E \to E$. -/
def transferMap (f : X → X) (e : E) : E := R.toFun (f (R.retract e))
/-- Definitional equality for `NeighborhoodRetraction.transferMap`. -/
theorem transferMap_def (f : X → X) : R.transferMap f = fun e ↦ R.toFun (f (R.retract e)) := rfl
/-- Pointwise evaluation formula for `NeighborhoodRetraction.transferMap`. -/
@[simp, grind =] theorem transferMap_apply (f : X → X) (e : E) :
    R.transferMap f e = R.toFun (f (R.retract e)) := rfl
/-- Transferring a constant self-map yields the constant map at `R.toFun c`. -/
@[simp] theorem transferMap_const (c : X) : R.transferMap (fun _ ↦ c) = fun _ ↦ R.toFun c := rfl
/-- Unshrunk transferred open domain $\tilde{V} = U_0 \cap r^{-1}(V) \subseteq E$. -/
def transferDomain (V : Set X) : Set E := R.openSet ∩ R.retract ⁻¹' V
/-- Definitional equality for `NeighborhoodRetraction.transferDomain`. -/
theorem transferDomain_def (V : Set X) : R.transferDomain V = R.openSet ∩ R.retract ⁻¹' V := rfl
/-- Membership characterization for `NeighborhoodRetraction.transferDomain`. -/
@[simp, grind =] theorem mem_transferDomain (V : Set X) (e : E) :
    e ∈ R.transferDomain V ↔ e ∈ R.openSet ∧ R.retract e ∈ V := Iff.rfl
/-- The transferred domain of the empty set is empty. -/
@[simp] theorem transferDomain_empty : R.transferDomain ∅ = ∅ := inter_empty _
/-- An embedded point `R.toFun x` lies in `R.transferDomain V` if and only if $x \in V$. -/
theorem toFun_mem_transferDomain_iff {V : Set X} {x : X} :
    R.toFun x ∈ R.transferDomain V ↔ x ∈ V := by simp [R.mem_openSet x]
/-- Openness of `R.transferDomain V` when $V \subseteq X$ is open. -/
theorem isOpen_transferDomain {V : Set X} (hV : IsOpen V) : IsOpen (R.transferDomain V) :=
  R.continuousOn_retract.isOpen_inter_preimage R.isOpen_openSet hV
/-- Fixed points of `R.transferMap f` equal `R.toFun '' fixedPoints f`. -/
theorem fixedPoints_transferMap (f : X → X) :
    fixedPoints (R.transferMap f) = R.toFun '' fixedPoints f := by
  ext e; simp only [mem_fixedPoints, IsFixedPt, transferMap_apply, mem_image]
  refine ⟨fun he ↦ ⟨R.retract e, ?_, ?_⟩, fun ⟨x, hx, hxe⟩ ↦ hxe ▸ by rw [R.retract_toFun, hx]⟩
  · have h := congrArg R.retract he; rwa [R.retract_toFun] at h
  · have h := congrArg R.retract he; rw [R.retract_toFun] at h; rwa [h] at he
/-- Fixed-point locus of `R.transferMap f` on $W$ when `closure W ⊆ R.transferDomain V`. -/
theorem iterateFixedLocus_one_transferMap_of_closure_subset {f : X → X} {V : Set X} {W : Set E}
    (hsub : R.toFun '' iterateFixedLocus 1 f V ⊆ W) (hcl : closure W ⊆ R.transferDomain V) :
    iterateFixedLocus 1 (R.transferMap f) W = R.toFun '' iterateFixedLocus 1 f V := by
  ext e; simp only [mem_iterateFixedLocus, iterate_one, mem_image]
  refine ⟨fun ⟨he_fix, he_cl⟩ ↦ ?_, fun ⟨x, hx, hxe⟩ ↦ hxe ▸
    ⟨by simp [show f x = x from hx.1], subset_closure (hsub ⟨x, hx, rfl⟩)⟩⟩
  obtain ⟨x, hx_fix, hxe⟩ :=
    (R.fixedPoints_transferMap f ▸ he_fix : e ∈ R.toFun '' fixedPoints f); subst hxe
  exact ⟨x, ⟨hx_fix, subset_closure (R.toFun_mem_transferDomain_iff.mp (hcl he_cl))⟩, rfl⟩
/-- Shrunk open domain predicate in $E$ isolating `R.toFun '' iterateFixedLocus 1 f V`. -/
def IsShrunkDomain (f : X → X) (V : Set X) (W : Set E) : Prop :=
  IsOpen W ∧ R.toFun '' iterateFixedLocus 1 f V ⊆ W ∧
    closure W ⊆ R.transferDomain V ∧ IsCompact (R.toFun '' iterateFixedLocus 1 f V)
/-- Definitional equality for `NeighborhoodRetraction.IsShrunkDomain`. -/
theorem isShrunkDomain_def (f : X → X) (V : Set X) (W : Set E) :
    R.IsShrunkDomain f V W = (IsOpen W ∧ R.toFun '' iterateFixedLocus 1 f V ⊆ W ∧
      closure W ⊆ R.transferDomain V ∧ IsCompact (R.toFun '' iterateFixedLocus 1 f V)) := rfl
/-- Unfolded characterization of `NeighborhoodRetraction.IsShrunkDomain`. -/
@[simp, grind =] theorem isShrunkDomain_iff (f : X → X) (V : Set X) (W : Set E) :
    R.IsShrunkDomain f V W ↔ IsOpen W ∧ R.toFun '' iterateFixedLocus 1 f V ⊆ W ∧
      closure W ⊆ R.transferDomain V ∧ IsCompact (R.toFun '' iterateFixedLocus 1 f V) := Iff.rfl
/-- Any shrunk domain $W$ with `ContinuousOn f (closure V)` makes `(R.transferMap f, W)`
$1$-admissible. -/
theorem IsShrunkDomain.isIterateAdmissiblePair {R : NeighborhoodRetraction X E} {f : X → X}
    {V : Set X} {W : Set E} (hW : R.IsShrunkDomain f V W) (hf : ContinuousOn f (closure V)) :
    IsIterateAdmissiblePair 1 (R.transferMap f) W := by
  have hloc := R.iterateFixedLocus_one_transferMap_of_closure_subset hW.2.1 hW.2.2.1
  refine ⟨hW.1, ?_, hloc ▸ hW.2.1, hloc ▸ hW.2.2.2⟩
  rw [iterate_one, transferMap_def]
  exact R.continuous_toFun.comp_continuousOn
    (hf.comp (R.continuousOn_retract.mono fun _ hx ↦ (hW.2.2.1 hx).1)
      fun _ hx ↦ subset_closure (hW.2.2.1 hx).2)
/-- In a regular space $E$, every $1$-admissible pair $(f, V)$ admits a shrunk domain $W$. -/
theorem exists_isShrunkDomain [RegularSpace E] {f : X → X} {V : Set X}
    (hf : IsIterateAdmissiblePair 1 f V) : ∃ W : Set E, R.IsShrunkDomain f V W := by
  have hK : IsCompact (R.toFun '' iterateFixedLocus 1 f V) :=
    hf.isCompact.image R.continuous_toFun
  have hsub : R.toFun '' iterateFixedLocus 1 f V ⊆ R.transferDomain V := by
    rintro _ ⟨x, hx, rfl⟩; exact R.toFun_mem_transferDomain_iff.mpr (hf.subset hx)
  obtain ⟨W, hWo, hKW, hWcl⟩ := exists_isOpen_closure_subset_of_isCompact hK
    (R.isOpen_transferDomain hf.isOpen) hsub
  exact ⟨W, hWo, hKW, hWcl, hK⟩
/-- Unshrunk fixed-point index on $X$ induced on `R.transferDomain V`. -/
def unshrunkFixedPointIndex (idx : (E → E) → Set E → ℤ) (f : X → X) (V : Set X) : ℤ :=
  idx (R.transferMap f) (R.transferDomain V)
/-- Definitional equality for `NeighborhoodRetraction.unshrunkFixedPointIndex`. -/
theorem unshrunkFixedPointIndex_def (idx : (E → E) → Set E → ℤ) :
    R.unshrunkFixedPointIndex idx = fun f V ↦ idx (R.transferMap f) (R.transferDomain V) := rfl
/-- Pointwise evaluation formula for `NeighborhoodRetraction.unshrunkFixedPointIndex`. -/
@[simp, grind =] theorem unshrunkFixedPointIndex_apply (idx : (E → E) → Set E → ℤ) (f : X → X)
    (V : Set X) : R.unshrunkFixedPointIndex idx f V = idx (R.transferMap f) (R.transferDomain V) :=
  rfl
/-- When `R.openSet = univ`, $1$-admissible pairs transfer directly to `R.transferDomain V`. -/
theorem isIterateAdmissiblePair_transfer_of_openSet_eq_univ (huniv : R.openSet = univ)
    {f : X → X} {V : Set X} (hf : IsIterateAdmissiblePair 1 f V) :
    IsIterateAdmissiblePair 1 (R.transferMap f) (R.transferDomain V) := by
  have hr : Continuous R.retract := continuousOn_univ.mp (huniv ▸ R.continuousOn_retract)
  have hcl : closure (R.transferDomain V) ⊆ R.retract ⁻¹' closure V := by
    rw [transferDomain_def, huniv, univ_inter]; exact hr.closure_preimage_subset V
  have hloc : iterateFixedLocus 1 (R.transferMap f) (R.transferDomain V) =
      R.toFun '' iterateFixedLocus 1 f V := by
    ext e; simp only [mem_iterateFixedLocus, iterate_one, mem_image]
    refine ⟨fun ⟨he_fix, he_cl⟩ ↦ ?_, fun ⟨x, hx, hxe⟩ ↦ hxe ▸ ⟨by simp [show f x = x from hx.1],
      subset_closure (R.toFun_mem_transferDomain_iff.mpr (hf.subset hx))⟩⟩
    obtain ⟨x, hx_fix, hxe⟩ :=
      (R.fixedPoints_transferMap f ▸ he_fix : e ∈ R.toFun '' fixedPoints f); subst hxe
    exact ⟨x, ⟨hx_fix, by simpa using hcl he_cl⟩, rfl⟩
  refine ⟨R.isOpen_transferDomain hf.isOpen, ?_, ?_, hloc ▸ hf.isCompact.image R.continuous_toFun⟩
  · rw [iterate_one, transferMap_def]
    exact R.continuous_toFun.comp_continuousOn (hf.continuousOn.comp hr.continuousOn hcl)
  · rw [hloc]; rintro _ ⟨x, hx, rfl⟩; exact R.toFun_mem_transferDomain_iff.mpr (hf.subset hx)
/-- When `R.openSet = univ`, $1$-admissible homotopies transfer directly to `R.transferDomain V`. -/
theorem isIterateAdmissibleHomotopy_transfer_of_openSet_eq_univ (huniv : R.openSet = univ)
    {H : ℝ → X → X} {V : Set X} (hH : IsIterateAdmissibleHomotopy 1 H V) :
    IsIterateAdmissibleHomotopy 1 (fun t ↦ R.transferMap (H t)) (R.transferDomain V) := by
  have hr : Continuous R.retract := continuousOn_univ.mp (huniv ▸ R.continuousOn_retract)
  have hcl : closure (R.transferDomain V) ⊆ R.retract ⁻¹' closure V := by
    rw [transferDomain_def, huniv, univ_inter]; exact hr.closure_preimage_subset V
  have hloc : homotopyIterateFixedLocus 1 (fun t ↦ R.transferMap (H t)) (R.transferDomain V) =
      (Prod.map id R.toFun) '' homotopyIterateFixedLocus 1 H V := by
    ext ⟨t, e⟩; simp only [mem_homotopyIterateFixedLocus, iterate_one, mem_image, Prod.exists,
      Prod.map_apply, id_eq, Prod.mk.injEq]
    refine ⟨fun ⟨ht, he_cl, he_fix⟩ ↦ ?_, fun ⟨s, x, ⟨hs, hx_cl, hx_fix⟩, hst, hxe⟩ ↦
      hst ▸ hxe ▸ ⟨hs, subset_closure (R.toFun_mem_transferDomain_iff.mpr
        (hH.subset (show (s, x) ∈ homotopyIterateFixedLocus 1 H V from ⟨hs, hx_cl, hx_fix⟩)).2),
        by simp [hx_fix]⟩⟩
    obtain ⟨x, hx_fix, hxe⟩ :=
      (R.fixedPoints_transferMap (H t) ▸ he_fix : e ∈ R.toFun '' fixedPoints (H t)); subst hxe
    exact ⟨t, x, ⟨ht, by simpa using hcl he_cl, hx_fix⟩, rfl, rfl⟩
  refine ⟨R.isOpen_transferDomain hH.isOpen, ?_, ?_,
    hloc ▸ hH.isCompact.image (continuous_id.prodMap R.continuous_toFun)⟩
  · exact R.continuous_toFun.comp_continuousOn
      (hH.continuousOn.comp (continuous_fst.prodMk (hr.comp continuous_snd)).continuousOn
        fun ⟨_, _⟩ ⟨ht, he⟩ ↦ ⟨ht, hcl he⟩)
  · rw [hloc]; rintro _ ⟨⟨t, x⟩, hp, rfl⟩
    exact ⟨(hH.subset hp).1, R.toFun_mem_transferDomain_iff.mpr (hH.subset hp).2⟩
/-- When `R.openSet = univ`, `R.unshrunkFixedPointIndex idx` satisfies `IsFixedPointIndex`. -/
theorem isFixedPointIndex_unshrunkFixedPointIndex (huniv : R.openSet = univ)
    {idx : (E → E) → Set E → ℤ} (hidx : IsFixedPointIndex idx) :
    IsFixedPointIndex (R.unshrunkFixedPointIndex idx) where
  norm_in hU hc := by
    rw [unshrunkFixedPointIndex_apply, transferMap_const]
    exact hidx.norm_in (R.isOpen_transferDomain hU) (R.toFun_mem_transferDomain_iff.mpr hc)
  norm_out {U c} hU hc := by
    have hr : Continuous R.retract := continuousOn_univ.mp (huniv ▸ R.continuousOn_retract)
    rw [unshrunkFixedPointIndex_apply, transferMap_const]
    refine hidx.norm_out (R.isOpen_transferDomain hU) fun hcl ↦ hc ?_
    simpa using hr.closure_preimage_subset U (closure_mono inter_subset_right hcl)
  add_disjoint {f U U₁ U₂} hf hU₁ hU₂ hsub₁ hsub₂ hdisj hcov := by
    refine hidx.additivity (R.isIterateAdmissiblePair_transfer_of_openSet_eq_univ huniv hf)
      (R.isOpen_transferDomain hU₁) (R.isOpen_transferDomain hU₂)
      (inter_subset_inter_right _ (preimage_mono hsub₁))
      (inter_subset_inter_right _ (preimage_mono hsub₂))
      ((hdisj.preimage R.retract).mono inter_subset_right inter_subset_right) ?_
    rintro e ⟨he_fix, he_dom⟩
    obtain ⟨x, hx_fix, hxe⟩ :=
      (R.fixedPoints_transferMap f ▸ he_fix : e ∈ R.toFun '' fixedPoints f); subst hxe
    rcases hcov ⟨hx_fix, subset_closure (R.toFun_mem_transferDomain_iff.mp he_dom)⟩ with hx₁ | hx₂
    · exact Or.inl (R.toFun_mem_transferDomain_iff.mpr hx₁)
    · exact Or.inr (R.toFun_mem_transferDomain_iff.mpr hx₂)
  homotopy_invariant hH :=
    hidx.homotopy (R.isIterateAdmissibleHomotopy_transfer_of_openSet_eq_univ huniv hH)
/-- Shrunk fixed-point index on $X$ induced on shrunk open neighborhoods `R.IsShrunkDomain f V W`.
-/
noncomputable def shrunkFixedPointIndex (idx : (E → E) → Set E → ℤ) (f : X → X) (V : Set X) : ℤ :=
  @dite ℤ (ContinuousOn f (closure V) ∧ ∃ W, R.IsShrunkDomain f V W) (Classical.propDecidable _)
    (fun h ↦ idx (R.transferMap f) h.2.choose) (fun _ ↦ 0)
/-- Definitional equality for `NeighborhoodRetraction.shrunkFixedPointIndex`. -/
theorem shrunkFixedPointIndex_def (idx : (E → E) → Set E → ℤ) (f : X → X) (V : Set X) :
    R.shrunkFixedPointIndex idx f V =
      @dite ℤ (ContinuousOn f (closure V) ∧ ∃ W, R.IsShrunkDomain f V W)
        (Classical.propDecidable _) (fun h ↦ idx (R.transferMap f) h.2.choose) (fun _ ↦ 0) := rfl
/-- Independence of `shrunkFixedPointIndex` from the choice of shrunk domain $W$. -/
theorem shrunkFixedPointIndex_eq_of_isShrunkDomain {idx : (E → E) → Set E → ℤ}
    (hidx : IsFixedPointIndex idx) {f : X → X} {V : Set X} {W : Set E}
    (hcont : ContinuousOn f (closure V)) (hW : R.IsShrunkDomain f V W) :
    R.shrunkFixedPointIndex idx f V = idx (R.transferMap f) W := by
  classical
  have hex : ContinuousOn f (closure V) ∧ ∃ W', R.IsShrunkDomain f V W' := ⟨hcont, ⟨W, hW⟩⟩
  simp only [shrunkFixedPointIndex_def, hex]
  have hW' : R.IsShrunkDomain f V hex.2.choose := hex.2.choose_spec
  have hsub_inter : R.toFun '' iterateFixedLocus 1 f V ⊆ hex.2.choose ∩ W :=
    subset_inter hW'.2.1 hW.2.1
  have hexc₁ := hidx.excision (hW'.isIterateAdmissiblePair hcont) (hW'.1.inter hW.1)
    inter_subset_left ((R.iterateFixedLocus_one_transferMap_of_closure_subset hW'.2.1
      hW'.2.2.1).trans_subset hsub_inter)
  have hexc₂ := hidx.excision (hW.isIterateAdmissiblePair hcont) (hW'.1.inter hW.1)
    inter_subset_right ((R.iterateFixedLocus_one_transferMap_of_closure_subset hW.2.1
      hW.2.2.1).trans_subset hsub_inter)
  exact hexc₁.trans hexc₂.symm
/-- In a regular space $E$, `R.shrunkFixedPointIndex idx` satisfies `IsFixedPointIndex`. -/
theorem isFixedPointIndex_shrunkFixedPointIndex [RegularSpace E] {idx : (E → E) → Set E → ℤ}
    (hidx : IsFixedPointIndex idx) : IsFixedPointIndex (R.shrunkFixedPointIndex idx) where
  norm_in {U c} hU hc := by
    have hloc : iterateFixedLocus 1 (fun _ : X ↦ c) U = {c} := by
      ext x; simp only [mem_iterateFixedLocus, iterate_one, mem_singleton_iff]
      exact ⟨fun h ↦ h.1.symm, fun h ↦ ⟨h.symm, h ▸ subset_closure hc⟩⟩
    obtain ⟨W, hW⟩ := R.exists_isShrunkDomain
      ⟨hU, continuousOn_const, hloc ▸ singleton_subset_iff.mpr hc, hloc ▸ isCompact_singleton⟩
    rw [R.shrunkFixedPointIndex_eq_of_isShrunkDomain hidx continuousOn_const hW, transferMap_const]
    exact hidx.norm_in hW.1 (hW.2.1 ⟨c, ⟨rfl, subset_closure hc⟩, rfl⟩)
  norm_out {U c} _ hc := by
    have hloc : iterateFixedLocus 1 (fun _ : X ↦ c) U = ∅ :=
      eq_empty_iff_forall_notMem.mpr fun _ ⟨(h1 : c = _), hx⟩ ↦ hc (h1 ▸ hx)
    have hW : R.IsShrunkDomain (fun _ : X ↦ c) U ∅ :=
      ⟨isOpen_empty, by simp [hloc], by simp, by simp [hloc]⟩
    rw [R.shrunkFixedPointIndex_eq_of_isShrunkDomain hidx continuousOn_const hW, transferMap_const]
    exact hidx.norm_out isOpen_empty (by simp)
  add_disjoint {f U U₁ U₂} hf hU₁ hU₂ hsub₁ hsub₂ hdisj hcov := by
    have hf₁ := hf.of_subset_union_disjoint_left hU₁ hU₂ hsub₁ hdisj
      (hf.iterateFixedLocus_one_eq_fixedPoints_inter ▸ hcov)
    have hf₂ := hf.of_subset_union_disjoint_right hU₁ hU₂ hsub₂ hdisj
      (hf.iterateFixedLocus_one_eq_fixedPoints_inter ▸ hcov)
    obtain ⟨W₁, hW₁⟩ := R.exists_isShrunkDomain hf₁
    obtain ⟨W₂, hW₂⟩ := R.exists_isShrunkDomain hf₂
    have hW_disj : Disjoint W₁ W₂ := (hdisj.preimage R.retract).mono
      (subset_closure.trans (hW₁.2.2.1.trans inter_subset_right))
      (subset_closure.trans (hW₂.2.2.1.trans inter_subset_right))
    have hW : R.IsShrunkDomain f U (W₁ ∪ W₂) := by
      refine ⟨hW₁.1.union hW₂.1, ?_, ?_, hf.isCompact.image R.continuous_toFun⟩
      · rintro _ ⟨x, hx, rfl⟩; rcases hcov hx with hx₁ | hx₂
        · exact Or.inl (hW₁.2.1 ⟨x, ⟨hx.1, subset_closure hx₁⟩, rfl⟩)
        · exact Or.inr (hW₂.2.1 ⟨x, ⟨hx.1, subset_closure hx₂⟩, rfl⟩)
      · rw [closure_union]; exact union_subset
          (hW₁.2.2.1.trans (inter_subset_inter_right _ (preimage_mono hsub₁)))
          (hW₂.2.2.1.trans (inter_subset_inter_right _ (preimage_mono hsub₂)))
    have hcf : ContinuousOn f (closure U) := hf.continuousOn
    rw [R.shrunkFixedPointIndex_eq_of_isShrunkDomain hidx hcf hW,
      R.shrunkFixedPointIndex_eq_of_isShrunkDomain hidx (hcf.mono (closure_mono hsub₁)) hW₁,
      R.shrunkFixedPointIndex_eq_of_isShrunkDomain hidx (hcf.mono (closure_mono hsub₂)) hW₂]
    refine hidx.add_disjoint (hW.isIterateAdmissiblePair hcf) hW₁.1 hW₂.1
      subset_union_left subset_union_right hW_disj ?_
    rw [R.iterateFixedLocus_one_transferMap_of_closure_subset hW.2.1 hW.2.2.1]; exact hW.2.1
  homotopy_invariant {H U} hH := by
    let KX : Set X := Prod.snd '' homotopyIterateFixedLocus 1 H U
    have hKE_sub : R.toFun '' KX ⊆ R.transferDomain U := by
      rintro _ ⟨x, ⟨⟨t, _⟩, hp, rfl⟩, rfl⟩
      exact R.toFun_mem_transferDomain_iff.mpr (hH.subset hp).2
    obtain ⟨W, hWo, hKW, hWcl⟩ := exists_isOpen_closure_subset_of_isCompact
      ((hH.isCompact.image continuous_snd).image R.continuous_toFun)
      (R.isOpen_transferDomain hH.isOpen) hKE_sub
    have hslice : ∀ t ∈ Icc (0 : ℝ) 1, R.IsShrunkDomain (H t) U W := fun t ht ↦
      ⟨hWo, fun _ ⟨x, ⟨hx_fix, hx_cl⟩, he⟩ ↦
        he ▸ hKW ⟨x, ⟨(t, x), ⟨ht, hx_cl, hx_fix⟩, rfl⟩, rfl⟩,
        hWcl, (hH.at_mem ht).isCompact.image R.continuous_toFun⟩
    have hH_adm : IsIterateAdmissibleHomotopy 1 (fun t ↦ R.transferMap (H t)) W := by
      have hloc : homotopyIterateFixedLocus 1 (fun t ↦ R.transferMap (H t)) W =
          (Prod.map id R.toFun) '' homotopyIterateFixedLocus 1 H U := by
        ext ⟨t, e⟩; simp only [mem_homotopyIterateFixedLocus, iterate_one, mem_image, Prod.exists,
          Prod.map_apply, id_eq, Prod.mk.injEq]
        refine ⟨fun ⟨ht, he_cl, he_fix⟩ ↦ ?_, fun ⟨s, x, hp, hst, hxe⟩ ↦ hst ▸ hxe ▸
          ⟨hp.1, subset_closure (hKW ⟨x, ⟨(s, x), hp, rfl⟩, rfl⟩), by simp [hp.2.2]⟩⟩
        obtain ⟨x, hx_fix, hxe⟩ :=
          (R.fixedPoints_transferMap (H t) ▸ he_fix : e ∈ R.toFun '' fixedPoints (H t)); subst hxe
        exact ⟨t, x, ⟨ht, subset_closure (R.toFun_mem_transferDomain_iff.mp (hWcl he_cl)),
          hx_fix⟩, rfl, rfl⟩
      refine ⟨hWo, R.continuous_toFun.comp_continuousOn (hH.continuousOn.comp
          (continuous_fst.continuousOn.prodMk
            ((R.continuousOn_retract.mono fun _ he ↦ (hWcl he).1).comp
              continuous_snd.continuousOn fun _ (hq : _ ∈ Icc 0 1 ×ˢ closure W) ↦ hq.2))
          fun ⟨_, _⟩ ⟨ht, he⟩ ↦ ⟨ht, subset_closure (hWcl he).2⟩), ?_,
        hloc ▸ hH.isCompact.image (continuous_id.prodMap R.continuous_toFun)⟩
      rw [hloc]; rintro _ ⟨⟨t, x⟩, hp, rfl⟩; exact ⟨hp.1, hKW ⟨x, ⟨(t, x), hp, rfl⟩, rfl⟩⟩
    have hc0 : ContinuousOn (H 0) (closure U) := hH.at_zero.continuousOn
    have hc1 : ContinuousOn (H 1) (closure U) := hH.at_one.continuousOn
    rw [R.shrunkFixedPointIndex_eq_of_isShrunkDomain hidx hc0 (hslice 0 ⟨le_rfl, zero_le_one⟩),
      R.shrunkFixedPointIndex_eq_of_isShrunkDomain hidx hc1 (hslice 1 ⟨zero_le_one, le_rfl⟩)]
    exact hidx.homotopy hH_adm
/-- Construct a `FixedPointIndexTheory X` via `R.shrunkFixedPointIndex`. -/
@[instance_reducible] noncomputable def shrunkFixedPointIndexTheory [RegularSpace E]
    (I : FixedPointIndexTheory E) : FixedPointIndexTheory X :=
  FixedPointIndexTheory.ofIsFixedPointIndex (R.shrunkFixedPointIndex I.index)
    (R.isFixedPointIndex_shrunkFixedPointIndex
      ⟨I.norm_in, I.norm_out, I.add_disjoint, I.homotopy_invariant⟩)
/-- Construct a `FixedPointIndexTheory X` via `R.unshrunkFixedPointIndex` when `R.openSet = univ`.
-/
@[instance_reducible] def unshrunkFixedPointIndexTheory (huniv : R.openSet = univ)
    (I : FixedPointIndexTheory E) : FixedPointIndexTheory X :=
  FixedPointIndexTheory.ofIsFixedPointIndex (R.unshrunkFixedPointIndex I.index)
    (R.isFixedPointIndex_unshrunkFixedPointIndex huniv
      ⟨I.norm_in, I.norm_out, I.add_disjoint, I.homotopy_invariant⟩)
/-- Whenever `(R.transferMap f, R.transferDomain V)` is $1$-admissible, `shrunkFixedPointIndex`
coincides with `unshrunkFixedPointIndex`. -/
theorem shrunkFixedPointIndex_eq_unshrunkFixedPointIndex [RegularSpace E]
    {idx : (E → E) → Set E → ℤ} (hidx : IsFixedPointIndex idx)
    {f : X → X} {V : Set X} (hf : IsIterateAdmissiblePair 1 f V)
    (hadm : IsIterateAdmissiblePair 1 (R.transferMap f) (R.transferDomain V)) :
    R.shrunkFixedPointIndex idx f V = R.unshrunkFixedPointIndex idx f V := by
  obtain ⟨W, hW⟩ := R.exists_isShrunkDomain hf
  have hcf : ContinuousOn f (closure V) := hf.continuousOn
  rw [R.shrunkFixedPointIndex_eq_of_isShrunkDomain hidx hcf hW, unshrunkFixedPointIndex_apply]
  refine (hidx.excision hadm hW.1 (subset_closure.trans hW.2.2.1) fun e he ↦ ?_).symm
  have he_dom : e ∈ R.transferDomain V := hadm.subset he
  obtain ⟨x, hx_fix, hxe⟩ :=
    (R.fixedPoints_transferMap f ▸ he.1 : e ∈ R.toFun '' fixedPoints f); subst hxe
  exact hW.2.1 ⟨x, ⟨hx_fix, subset_closure (R.toFun_mem_transferDomain_iff.mp he_dom)⟩, rfl⟩
end BasicTransfer
section PresentationIndependence
variable {Y E₁ E₂ : Type*} [TopologicalSpace Y]
  [TopologicalSpace E₁] [AddCommGroup E₁] [Module ℝ E₁] [IsTopologicalAddGroup E₁]
  [ContinuousSMul ℝ E₁] [TopologicalSpace E₂] [AddCommGroup E₂] [Module ℝ E₂]
  [IsTopologicalAddGroup E₂] [ContinuousSMul ℝ E₂]
/-- Shrunk presentation independence across two retractions `R₁` and `R₂`. -/
theorem shrunkFixedPointIndex_eq_of_isExtraDimCompatible
    (R₁ : NeighborhoodRetraction Y E₁) (R₂ : NeighborhoodRetraction Y E₂)
    {idx₁ : (E₁ → E₁) → Set E₁ → ℤ} {idx₂ : (E₂ → E₂) → Set E₂ → ℤ}
    {idx₁₂ : (E₁ × E₂ → E₁ × E₂) → Set (E₁ × E₂) → ℤ}
    (hcompat : IsExtraDimCompatible idx₁ idx₂ idx₁₂)
    {f : Y → Y} {V : Set Y} (hf : IsIterateAdmissiblePair 1 f V) :
    R₁.shrunkFixedPointIndex idx₁ f V = R₂.shrunkFixedPointIndex idx₂ f V := by
  obtain ⟨W₁, hW₁⟩ := R₁.exists_isShrunkDomain hf
  obtain ⟨W₂, hW₂⟩ := R₂.exists_isShrunkDomain hf
  have hcomp_eq₁ : (R₁.toFun ∘ R₂.retract) ∘ (R₂.toFun ∘ f ∘ R₁.retract) = R₁.transferMap f := by
    ext x; simp
  have hcomp_eq₂ : (R₂.toFun ∘ f ∘ R₁.retract) ∘ (R₁.toFun ∘ R₂.retract) = R₂.transferMap f := by
    ext y; simp
  have hcont₁ : ContinuousOn (R₂.toFun ∘ f ∘ R₁.retract) (closure W₁) :=
    R₂.continuous_toFun.comp_continuousOn
      (hf.continuousOn.comp (R₁.continuousOn_retract.mono fun _ hx ↦ (hW₁.2.2.1 hx).1)
        fun _ hx ↦ subset_closure (hW₁.2.2.1 hx).2)
  have hcont₂ : ContinuousOn (R₁.toFun ∘ R₂.retract) (closure W₂) :=
    R₁.continuous_toFun.comp_continuousOn
      (R₂.continuousOn_retract.mono fun _ hy ↦ (hW₂.2.2.1 hy).1)
  have hmaps₁ : MapsTo (R₂.toFun ∘ f ∘ R₁.retract)
      (iterateFixedLocus 1 ((R₁.toFun ∘ R₂.retract) ∘ (R₂.toFun ∘ f ∘ R₁.retract)) W₁) W₂ := by
    rw [hcomp_eq₁, R₁.iterateFixedLocus_one_transferMap_of_closure_subset hW₁.2.1 hW₁.2.2.1]
    rintro _ ⟨y, hy, rfl⟩
    have hfy : f (R₁.retract (R₁.toFun y)) = y := by rw [R₁.retract_toFun]; exact hy.1
    exact hW₂.2.1 ⟨y, hy, congrArg R₂.toFun hfy.symm⟩
  have hmaps₂ : MapsTo (R₁.toFun ∘ R₂.retract)
      (iterateFixedLocus 1 ((R₂.toFun ∘ f ∘ R₁.retract) ∘ (R₁.toFun ∘ R₂.retract)) W₂) W₁ := by
    rw [hcomp_eq₂, R₂.iterateFixedLocus_one_transferMap_of_closure_subset hW₂.2.1 hW₂.2.2.1]
    rintro _ ⟨y, hy, rfl⟩
    exact hW₁.2.1 ⟨y, hy, congrArg R₁.toFun (R₂.retract_toFun y).symm⟩
  have hcf : ContinuousOn f (closure V) := hf.continuousOn
  rw [R₁.shrunkFixedPointIndex_eq_of_isShrunkDomain hcompat.isFixedPointIndex_left hcf hW₁,
    R₂.shrunkFixedPointIndex_eq_of_isShrunkDomain hcompat.isFixedPointIndex_right hcf hW₂,
    ← hcomp_eq₁, ← hcomp_eq₂]
  exact hcompat.apply_comp_eq (hcomp_eq₁.symm ▸ hW₁.isIterateAdmissiblePair hcf)
    (hcomp_eq₂.symm ▸ hW₂.isIterateAdmissiblePair hcf) hcont₁ hcont₂ hmaps₁ hmaps₂
/-- Unshrunk presentation independence when both unshrunk transferred pairs are $1$-admissible. -/
theorem unshrunkFixedPointIndex_eq_of_isExtraDimCompatible
    (R₁ : NeighborhoodRetraction Y E₁) (R₂ : NeighborhoodRetraction Y E₂)
    {idx₁ : (E₁ → E₁) → Set E₁ → ℤ} {idx₂ : (E₂ → E₂) → Set E₂ → ℤ}
    {idx₁₂ : (E₁ × E₂ → E₁ × E₂) → Set (E₁ × E₂) → ℤ}
    (hcompat : IsExtraDimCompatible idx₁ idx₂ idx₁₂)
    {f : Y → Y} {V : Set Y} (hf : IsIterateAdmissiblePair 1 f V)
    (hadm₁ : IsIterateAdmissiblePair 1 (R₁.transferMap f) (R₁.transferDomain V))
    (hadm₂ : IsIterateAdmissiblePair 1 (R₂.transferMap f) (R₂.transferDomain V)) :
    R₁.unshrunkFixedPointIndex idx₁ f V = R₂.unshrunkFixedPointIndex idx₂ f V := by
  rw [← R₁.shrunkFixedPointIndex_eq_unshrunkFixedPointIndex hcompat.isFixedPointIndex_left hf hadm₁,
    ← R₂.shrunkFixedPointIndex_eq_unshrunkFixedPointIndex hcompat.isFixedPointIndex_right hf hadm₂]
  exact shrunkFixedPointIndex_eq_of_isExtraDimCompatible R₁ R₂ hcompat hf
end PresentationIndependence
end NeighborhoodRetraction
end NeighborhoodRetractionTransfer
section CompactSpaceNormalizationAndWitnesses
/-- On a compact Hausdorff space $X$, any jointly continuous homotopy $H : \mathbb{R} \to X \to X$
is $n$-admissible on `univ`. -/
theorem isIterateAdmissibleHomotopy_univ_of_compactSpace {X : Type*} [TopologicalSpace X]
    [CompactSpace X] [T2Space X] {n : ℕ} {H : ℝ → X → X}
    (hcont : Continuous (fun q : ℝ × X ↦ H q.1 q.2)) : IsIterateAdmissibleHomotopy n H univ := by
  have hcont_n : Continuous (fun q : ℝ × X ↦ (H q.1)^[n] q.2) := by
    induction n with
    | zero => exact continuous_snd
    | succ k ih =>
      have hfn : (fun q : ℝ × X ↦ (H q.1)^[k + 1] q.2) =
          ((fun q : ℝ × X ↦ H q.1 q.2) ∘ fun q : ℝ × X ↦ (q.1, (H q.1)^[k] q.2)) :=
        funext fun q ↦ Function.iterate_succ_apply' (H q.1) k q.2
      rw [hfn]; exact hcont.comp (continuous_fst.prodMk ih)
  have heq : homotopyIterateFixedLocus n H univ =
      (Icc (0 : ℝ) 1 ×ˢ (univ : Set X)) ∩ {q : ℝ × X | (H q.1)^[n] q.2 = q.2} := by
    ext ⟨t, x⟩; simp [mem_homotopyIterateFixedLocus]
  exact ⟨isOpen_univ, hcont_n.continuousOn, fun q hq ↦ ⟨hq.1, mem_univ _⟩,
    heq ▸ (isCompact_Icc.prod isCompact_univ).inter_right (isClosed_eq hcont_n continuous_snd)⟩
/-- On a compact Hausdorff space $X$, every continuous self-map is $n$-admissible on `univ`. -/
theorem isIterateAdmissiblePair_univ_of_compactSpace {X : Type*} [TopologicalSpace X]
    [CompactSpace X] [T2Space X] {n : ℕ} {f : X → X} (hf : Continuous f) :
    IsIterateAdmissiblePair n f univ :=
  (isIterateAdmissibleHomotopy_univ_of_compactSpace (H := fun _ ↦ f)
    (hf.comp continuous_snd)).at_zero
/-- Global index-$1$ normalization for nullhomotopic self-maps on compact Hausdorff spaces. -/
theorem IsFixedPointIndex.apply_univ_eq_one_of_nullhomotopic {X : Type*} [TopologicalSpace X]
    [CompactSpace X] [T2Space X] {idx : (X → X) → Set X → ℤ} (hidx : IsFixedPointIndex idx)
    {f : X → X} {c : X} {H : ℝ → X → X} (hcont : Continuous (fun q : ℝ × X ↦ H q.1 q.2))
    (h0 : H 0 = f) (h1 : H 1 = fun _ ↦ c) : idx f univ = 1 := by
  rw [← h0, hidx.homotopy (isIterateAdmissibleHomotopy_univ_of_compactSpace hcont), h1]
  exact hidx.norm isOpen_univ (mem_univ c)
/-- Typeclass form of global nullhomotopy normalization for `fixedPointIndex`. -/
theorem fixedPointIndex_univ_eq_one_of_nullhomotopic {X : Type*} [TopologicalSpace X]
    [CompactSpace X] [T2Space X] [FixedPointIndexTheory X]
    {f : X → X} {c : X} {H : ℝ → X → X} (hcont : Continuous (fun q : ℝ × X ↦ H q.1 q.2))
    (h0 : H 0 = f) (h1 : H 1 = fun _ ↦ c) : fixedPointIndex f univ = 1 :=
  (instIsFixedPointIndex (X := X)).apply_univ_eq_one_of_nullhomotopic hcont h0 h1
/-- `Set.Icc (-1 : ℝ) 1` is nontrivial. -/
scoped instance instNontrivialIccNegOneOne : Nontrivial (Icc (-1 : ℝ) 1) :=
  ⟨⟨-1, by norm_num⟩, ⟨1, by norm_num⟩, fun h ↦ by
    have hv := congrArg Subtype.val h; norm_num at hv⟩
/-- Canonical global `NeighborhoodRetraction` of `[-1, 1]` in `ℝ` via `Set.projIcc`. -/
noncomputable def unitIntervalRetraction : NeighborhoodRetraction (Icc (-1 : ℝ) 1) ℝ where
  toFun := Subtype.val
  retract := projIcc (-1) 1 (by norm_num)
  openSet := univ
  isOpen_openSet := isOpen_univ
  continuous_toFun := continuous_subtype_val
  continuousOn_retract := continuous_projIcc.continuousOn
  mem_openSet _ := mem_univ _
  retract_toFun x := projIcc_of_mem _ x.2
/-- The ambient open neighborhood of `unitIntervalRetraction` is `univ`. -/
@[simp] theorem unitIntervalRetraction_openSet : unitIntervalRetraction.openSet = univ := rfl
/-- The embedding `unitIntervalRetraction.toFun` is subtype coercion into `ℝ`. -/
@[simp, grind =] theorem unitIntervalRetraction_toFun (x : Icc (-1 : ℝ) 1) :
    unitIntervalRetraction.toFun x = x.1 := rfl
/-- The retraction `unitIntervalRetraction.retract` is `Set.projIcc (-1) 1`. -/
@[simp, grind =] theorem unitIntervalRetraction_retract (r : ℝ) :
    unitIntervalRetraction.retract r = projIcc (-1) 1 (by norm_num) r := rfl
/-- Both shrunk and unshrunk transfers of `realFixedPointIndex` along `unitIntervalRetraction`
satisfy `IsFixedPointIndex` on `Set.Icc (-1 : ℝ) 1`. -/
theorem isFixedPointIndex_unitIntervalRetraction :
    IsFixedPointIndex (unitIntervalRetraction.shrunkFixedPointIndex realFixedPointIndex) ∧
      IsFixedPointIndex (unitIntervalRetraction.unshrunkFixedPointIndex realFixedPointIndex) :=
  ⟨unitIntervalRetraction.isFixedPointIndex_shrunkFixedPointIndex isFixedPointIndex_real,
    unitIntervalRetraction.isFixedPointIndex_unshrunkFixedPointIndex rfl isFixedPointIndex_real⟩
/-- Every continuous self-map of `Set.Icc (-1 : ℝ) 1` has global shrunk fixed-point index $1$. -/
theorem unitIntervalRetraction_shrunkFixedPointIndex_univ_eq_one
    {f : Icc (-1 : ℝ) 1 → Icc (-1 : ℝ) 1} (hf : Continuous f) :
    unitIntervalRetraction.shrunkFixedPointIndex realFixedPointIndex f univ = 1 := by
  let H : ℝ → Icc (-1 : ℝ) 1 → Icc (-1 : ℝ) 1 :=
    fun t x ↦ projIcc (-1) 1 (by norm_num) ((1 - (projIcc 0 1 zero_le_one t : ℝ)) * (f x).1)
  have hcont : Continuous (fun q : ℝ × Icc (-1 : ℝ) 1 ↦ H q.1 q.2) :=
    continuous_projIcc.comp ((continuous_const.sub (continuous_subtype_val.comp
      (continuous_projIcc.comp continuous_fst))).mul
      (continuous_subtype_val.comp (hf.comp continuous_snd)))
  refine isFixedPointIndex_unitIntervalRetraction.1.apply_univ_eq_one_of_nullhomotopic
    (c := ⟨0, by norm_num⟩) hcont (funext fun x ↦ ?_) (funext fun x ↦ ?_)
  · dsimp only [H]; rw [projIcc_of_mem _ (by norm_num : (0 : ℝ) ∈ Icc 0 1)]; simp
  · ext; simp [H, coe_projIcc]
/-- Reflection $x \mapsto -x$ on `Set.Icc (-1 : ℝ) 1`. -/
def unitIntervalNeg (x : Icc (-1 : ℝ) 1) : Icc (-1 : ℝ) 1 :=
  ⟨-x.1, ⟨by linarith [x.2.2], by linarith [x.2.1]⟩⟩
/-- Coercion of `Dynamics.unitIntervalNeg x` to `ℝ` equals `-x.1`. -/
@[simp, grind =] theorem coe_unitIntervalNeg (x : Icc (-1 : ℝ) 1) :
    (unitIntervalNeg x : ℝ) = -x.1 := rfl
/-- Positive non-vacuity witness for `NeighborhoodRetraction.IsShrunkDomain` on the nontrivial
carrier `Set.Icc (-1 : ℝ) 1`: `(-1/2, 1/2)` isolates the fixed point `0` of `unitIntervalNeg`. -/
theorem isShrunkDomain_unitIntervalRetraction_neg :
    unitIntervalRetraction.IsShrunkDomain unitIntervalNeg univ (Ioo (-1 / 2 : ℝ) (1 / 2)) := by
  have hloc : unitIntervalRetraction.toFun '' iterateFixedLocus 1 unitIntervalNeg univ = {0} := by
    ext r
    simp only [mem_image, mem_iterateFixedLocus, iterate_one, closure_univ, mem_univ, and_true,
      Subtype.ext_iff, coe_unitIntervalNeg, unitIntervalRetraction_toFun, mem_singleton_iff]
    exact ⟨fun ⟨x, hx, hxr⟩ ↦ by linarith, fun hr ↦ ⟨⟨0, by norm_num⟩, by norm_num, hr.symm⟩⟩
  refine ⟨isOpen_Ioo, hloc ▸ singleton_subset_iff.mpr (by norm_num), ?_, hloc ▸ isCompact_singleton⟩
  intro _ _; simp
/-- Negative non-tautology witness for `NeighborhoodRetraction.IsShrunkDomain` on the nontrivial
carrier `Set.Icc (-1 : ℝ) 1`: the nonempty open set `(1/4, 1/2)` misses the fixed point `0` of
`unitIntervalNeg`. -/
theorem not_isShrunkDomain_unitIntervalRetraction_neg :
    ¬ unitIntervalRetraction.IsShrunkDomain unitIntervalNeg univ (Ioo (1 / 4 : ℝ) (1 / 2)) := by
  intro h
  have h0 : (0 : ℝ) ∈ unitIntervalRetraction.toFun '' iterateFixedLocus 1 unitIntervalNeg univ :=
    ⟨⟨0, by norm_num⟩, ⟨by ext; simp, subset_closure (mem_univ _)⟩, rfl⟩
  have hmem : (0 : ℝ) ∈ Ioo (1 / 4 : ℝ) (1 / 2) := h.2.1 h0
  linarith [hmem.1]
/-- Local evaluation of `unitIntervalNeg` on `(-1/2, 1/2)` inside `Set.Icc (-1 : ℝ) 1` via
`realFixedPointIndex_Ioo_eq_intervalStepDiff`. -/
theorem unitIntervalRetraction_index_neg_Ioo :
    unitIntervalRetraction.shrunkFixedPointIndex realFixedPointIndex unitIntervalNeg
        ((Subtype.val : Icc (-1 : ℝ) 1 → ℝ) ⁻¹' Ioo (-1 / 2 : ℝ) (1 / 2)) = 1 ∧
      unitIntervalRetraction.unshrunkFixedPointIndex realFixedPointIndex unitIntervalNeg
        ((Subtype.val : Icc (-1 : ℝ) 1 → ℝ) ⁻¹' Ioo (-1 / 2 : ℝ) (1 / 2)) = 1 := by
  let V : Set (Icc (-1 : ℝ) 1) := Subtype.val ⁻¹' Ioo (-1 / 2 : ℝ) (1 / 2)
  have hdom : unitIntervalRetraction.transferDomain V = Ioo (-1 / 2 : ℝ) (1 / 2) := by
    ext r; simp only [NeighborhoodRetraction.mem_transferDomain, unitIntervalRetraction_openSet,
      mem_univ, true_and, unitIntervalRetraction_retract, V, mem_preimage, coe_projIcc, mem_Ioo,
      lt_max_iff, max_lt_iff, lt_min_iff, min_lt_iff]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨(h1.resolve_left (by norm_num)).2, (h2.2.resolve_left (by norm_num))⟩,
      fun ⟨h1, h2⟩ ↦ ⟨Or.inr ⟨by norm_num, h1⟩, by norm_num, Or.inr h2⟩⟩
  have hfV : IsIterateAdmissiblePair 1 unitIntervalNeg V := by
    have hloc : iterateFixedLocus 1 unitIntervalNeg V = {⟨0, by norm_num⟩} := by
      ext x; simp only [mem_iterateFixedLocus, iterate_one, mem_singleton_iff, Subtype.ext_iff,
        coe_unitIntervalNeg]
      exact ⟨fun ⟨hx, _⟩ ↦ by linarith, fun hx ↦ ⟨by linarith,
        subset_closure (by change x.1 ∈ Ioo (-1 / 2 : ℝ) (1 / 2); rw [hx]; norm_num)⟩⟩
    exact ⟨isOpen_Ioo.preimage continuous_subtype_val,
      ((continuous_subtype_val.neg).subtype_mk _).continuousOn,
      hloc ▸ singleton_subset_iff.mpr (by change (0 : ℝ) ∈ Ioo (-1 / 2) (1 / 2); norm_num),
      hloc ▸ isCompact_singleton⟩
  have hadm := unitIntervalRetraction.isIterateAdmissiblePair_transfer_of_openSet_eq_univ rfl hfV
  have hunsh : unitIntervalRetraction.unshrunkFixedPointIndex realFixedPointIndex
      unitIntervalNeg V = 1 := by
    rw [NeighborhoodRetraction.unshrunkFixedPointIndex_apply, hdom,
      realFixedPointIndex_Ioo_eq_intervalStepDiff (by norm_num) (hdom ▸ hadm),
      intervalStepDiff_def, posStepSign_of_pos (by simp [coe_projIcc]; norm_num),
      posStepSign_of_nonpos (by simp [coe_projIcc]; norm_num)]; rfl
  exact ⟨(unitIntervalRetraction.shrunkFixedPointIndex_eq_unshrunkFixedPointIndex
    isFixedPointIndex_real hfV hadm).trans hunsh, hunsh⟩
/-- Positive non-vacuity witness for `IsExtraDimCompatible` on `(PUnit, ℝ, PUnit × ℝ)`. -/
theorem isExtraDimCompatible_punit_real :
    IsExtraDimCompatible (subsingletonFixedPointIndex PUnit) realFixedPointIndex
      (indexComapHomeomorph (Homeomorph.punitProd ℝ) realFixedPointIndex) := by
  refine ⟨isFixedPointIndex_subsingleton, isFixedPointIndex_real,
    isFixedPointIndex_real.comapHomeomorph (Homeomorph.punitProd ℝ), fun h₁ W₁ _ ↦ ?_,
    fun h₂ W₂ _ ↦ ?_⟩
  · by_cases hW₁ : W₁.Nonempty
    · have hW₁_univ : W₁ = univ := eq_univ_of_forall fun u ↦
        let ⟨v, hv⟩ := hW₁; Subsingleton.elim v u ▸ hv
      rw [subsingletonFixedPointIndex_of_nonempty hW₁, indexComapHomeomorph_apply, hW₁_univ,
        show ⇑(Homeomorph.punitProd ℝ).symm ⁻¹' ((univ : Set PUnit) ×ˢ (univ : Set ℝ)) = univ
          by ext; simp,
        show ⇑(Homeomorph.punitProd ℝ) ∘ extraDimMap h₁ (0 : ℝ) ∘ ⇑(Homeomorph.punitProd ℝ).symm =
          fun _ : ℝ ↦ 0 from rfl]
      exact (isFixedPointIndex_real.norm isOpen_univ (mem_univ (0 : ℝ))).symm
    · rw [subsingletonFixedPointIndex_of_not_nonempty hW₁, indexComapHomeomorph_apply,
        not_nonempty_iff_eq_empty.mp hW₁,
        show ⇑(Homeomorph.punitProd ℝ).symm ⁻¹' ((∅ : Set PUnit) ×ˢ (univ : Set ℝ)) = ∅
          by ext; simp, isFixedPointIndex_real.apply_empty]
  · rw [indexComapHomeomorph_apply,
      show ⇑(Homeomorph.punitProd ℝ).symm ⁻¹' ((univ : Set PUnit) ×ˢ W₂) = W₂ from
        Set.ext fun _ ↦ ⟨fun h ↦ h.2, fun h ↦ ⟨trivial, h⟩⟩]
    rfl
/-- Non-tautology witness for `IsExtraDimCompatible` on `(ℝ, ℝ, ℝ × ℝ)`. -/
theorem not_isExtraDimCompatible_zero :
    ¬ IsExtraDimCompatible (fun (_ : ℝ → ℝ) (_ : Set ℝ) ↦ 0) (fun (_ : ℝ → ℝ) (_ : Set ℝ) ↦ 0)
      (fun (_ : ℝ × ℝ → ℝ × ℝ) (_ : Set (ℝ × ℝ)) ↦ 0) := fun h ↦
  not_isFixedPointIndex_zero h.1
end CompactSpaceNormalizationAndWitnesses
end Dynamics
