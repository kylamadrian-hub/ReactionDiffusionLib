module

public import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Brouwer Topological Degree and Fixed-Point Index

Axiomatic foundations of the Brouwer topological degree on topological additive groups and the
fixed-point index on topological spaces: displacement maps and homotopies, zero and $n$-iterate
fixed-point loci, admissibility predicates, `Dynamics.IsTopologicalDegree`,
`Dynamics.TopologicalDegreeTheory`, `Dynamics.IsFixedPointIndex`, `Dynamics.FixedPointIndexTheory`,
conjugate iteration, compact fixed-point sets, the involutive `Dynamics.displacementTransfer` /
`Dynamics.displacementEquiv` bridge, excision, vanishing, finite `Finset` additivity, and concrete
admissibility and non-tautology witnesses on $\mathbb{R}$.

## Main declarations

- `Dynamics.displacementMap`, `Dynamics.displacementHomotopy`, `Dynamics.degreeZeroLocus`,
  `Dynamics.homotopyZeroLocus`, `Dynamics.iterateFixedLocus`, `Dynamics.homotopyIterateFixedLocus`.
- `Dynamics.IsDegreeAdmissiblePair`, `Dynamics.IsDegreeAdmissibleHomotopy`,
  `Dynamics.IsIterateAdmissiblePair`, `Dynamics.IsIterateAdmissibleHomotopy`,
  `Dynamics.IsIterateAdmissibleHomotopy.at_mem`, `at_zero`, `at_one`.
- `Dynamics.IsTopologicalDegree`, `Dynamics.TopologicalDegreeTheory`,
  `Dynamics.brouwerTopologicalDegree`, `Dynamics.instIsTopologicalDegreeBrouwer`,
  `Dynamics.IsFixedPointIndex`, `Dynamics.FixedPointIndexTheory`, `Dynamics.fixedPointIndex`,
  `Dynamics.instIsFixedPointIndex`, `Dynamics.displacementTransfer`, `Dynamics.displacementEquiv`.
- `Dynamics.IsFixedPointIndex.excision`, `Dynamics.IsFixedPointIndex.apply_eq_sum`,
  `Dynamics.IsTopologicalDegree.excision`, `Dynamics.IsTopologicalDegree.apply_eq_sum`.
-/

@[expose] public section

namespace Dynamics

open Function Set Filter Topology

section DisplacementMaps

variable {E : Type*}

/-- The displacement map $(\mathrm{id} - f)(x) = x - f(x)$ on a type $E$ with subtraction. -/
def displacementMap [Sub E] (f : E → E) (x : E) : E := x - f x
/-- Definitional equality for `Dynamics.displacementMap`. -/
theorem displacementMap_def [Sub E] (f : E → E) : displacementMap f = fun x ↦ x - f x := rfl
/-- Pointwise evaluation of `Dynamics.displacementMap`. -/
@[simp, grind =] theorem displacementMap_apply [Sub E] (f : E → E) (x : E) :
    displacementMap f x = x - f x := rfl

/-- Applying `displacementMap` twice on a commutative additive group $E$ recovers $f$. -/
@[simp, grind =] theorem displacementMap_involutive [AddCommGroup E] (f : E → E) :
    displacementMap (displacementMap f) = f := by ext x; simp

/-- The displacement of a constant map $x \mapsto c$ is $x \mapsto x - c$. -/
theorem displacementMap_const [Sub E] (c : E) :
    displacementMap (fun _ : E ↦ c) = fun x ↦ x - c := rfl

/-- On a commutative additive group $E$, the displacement of $x \mapsto x - c$ is $x \mapsto c$. -/
theorem displacementMap_sub_const [AddCommGroup E] (c : E) :
    displacementMap (fun x : E ↦ x - c) = fun _ ↦ c := by ext x; simp

/-- The displacement homotopy $(\mathrm{id} - H)_t(x) = x - H_t(x)$. -/
def displacementHomotopy [Sub E] (H : ℝ → E → E) (t : ℝ) (x : E) : E := x - H t x
/-- Definitional equality for `Dynamics.displacementHomotopy`. -/
theorem displacementHomotopy_def [Sub E] (H : ℝ → E → E) :
    displacementHomotopy H = fun t x ↦ x - H t x := rfl
/-- Pointwise evaluation of `Dynamics.displacementHomotopy`. -/
@[simp, grind =] theorem displacementHomotopy_apply [Sub E] (H : ℝ → E → E) (t : ℝ) (x : E) :
    displacementHomotopy H t x = x - H t x := rfl

/-- Each time slice of `displacementHomotopy H` equals `displacementMap (H t)`. -/
theorem displacementHomotopy_slice [Sub E] (H : ℝ → E → E) (t : ℝ) :
    displacementHomotopy H t = displacementMap (H t) := rfl

/-- Applying `displacementHomotopy` twice on a commutative additive group $E$ recovers $H$. -/
@[simp, grind =] theorem displacementHomotopy_involutive [AddCommGroup E] (H : ℝ → E → E) :
    displacementHomotopy (displacementHomotopy H) = H := by ext t x; simp

end DisplacementMaps

section DegreeAdmissibility

variable {E : Type*} [Zero E] [TopologicalSpace E]

/-- Closed-domain zero locus $f^{-1}(\{0\}) \cap \overline{U}$ of $f : E \to E$ on $U$. -/
def degreeZeroLocus (f : E → E) (U : Set E) : Set E := f ⁻¹' {0} ∩ closure U
/-- Definitional equality for `Dynamics.degreeZeroLocus`. -/
theorem degreeZeroLocus_def (f : E → E) (U : Set E) :
    degreeZeroLocus f U = f ⁻¹' {0} ∩ closure U := rfl
/-- Membership characterization for `Dynamics.degreeZeroLocus`. -/
@[simp, grind =] theorem mem_degreeZeroLocus (f : E → E) (U : Set E) (x : E) :
    x ∈ degreeZeroLocus f U ↔ f x = 0 ∧ x ∈ closure U := by simp [degreeZeroLocus]
/-- The degree zero locus on the empty set is empty. -/
@[simp, grind =] theorem degreeZeroLocus_empty (f : E → E) :
    degreeZeroLocus f ∅ = ∅ := by simp [degreeZeroLocus]

/-- A pair $(f, U)$ is degree-admissible if $U$ is open, $f$ is continuous on $\overline{U}$, and
`degreeZeroLocus f U` is a compact subset of $U$. -/
def IsDegreeAdmissiblePair (f : E → E) (U : Set E) : Prop :=
  IsOpen U ∧ ContinuousOn f (closure U) ∧ degreeZeroLocus f U ⊆ U ∧ IsCompact (degreeZeroLocus f U)
/-- Characterization of `Dynamics.IsDegreeAdmissiblePair`. -/
@[simp, grind =] theorem isDegreeAdmissiblePair_iff (f : E → E) (U : Set E) :
    IsDegreeAdmissiblePair f U ↔ IsOpen U ∧ ContinuousOn f (closure U) ∧
      degreeZeroLocus f U ⊆ U ∧ IsCompact (degreeZeroLocus f U) := Iff.rfl
/-- The domain $U$ of a degree-admissible pair is open. -/
theorem IsDegreeAdmissiblePair.isOpen {f : E → E} {U : Set E} (hf : IsDegreeAdmissiblePair f U) :
    IsOpen U := hf.1
/-- The map $f$ of a degree-admissible pair is continuous on $\overline{U}$. -/
theorem IsDegreeAdmissiblePair.continuousOn {f : E → E} {U : Set E}
    (hf : IsDegreeAdmissiblePair f U) : ContinuousOn f (closure U) := hf.2.1
/-- The zero locus `degreeZeroLocus f U` of a degree-admissible pair lies inside $U$. -/
theorem IsDegreeAdmissiblePair.subset {f : E → E} {U : Set E} (hf : IsDegreeAdmissiblePair f U) :
    degreeZeroLocus f U ⊆ U := hf.2.2.1
/-- The zero locus `degreeZeroLocus f U` of a degree-admissible pair is compact. -/
theorem IsDegreeAdmissiblePair.isCompact {f : E → E} {U : Set E}
    (hf : IsDegreeAdmissiblePair f U) : IsCompact (degreeZeroLocus f U) := hf.2.2.2

/-- Spacetime zero locus $\{(t, x) \in [0, 1] \times \overline{U} \mid h_t(x) = 0\}$ of $h$. -/
def homotopyZeroLocus (h : ℝ → E → E) (U : Set E) : Set (ℝ × E) :=
  {p : ℝ × E | p.1 ∈ Icc 0 1 ∧ p.2 ∈ closure U ∧ h p.1 p.2 = 0}
/-- Definitional equality for `Dynamics.homotopyZeroLocus`. -/
theorem homotopyZeroLocus_def (h : ℝ → E → E) (U : Set E) :
    homotopyZeroLocus h U = {p : ℝ × E | p.1 ∈ Icc 0 1 ∧ p.2 ∈ closure U ∧ h p.1 p.2 = 0} := rfl
/-- Membership characterization for `Dynamics.homotopyZeroLocus`. -/
@[simp, grind =] theorem mem_homotopyZeroLocus (h : ℝ → E → E) (U : Set E) (p : ℝ × E) :
    p ∈ homotopyZeroLocus h U ↔ p.1 ∈ Icc 0 1 ∧ p.2 ∈ closure U ∧ h p.1 p.2 = 0 := Iff.rfl
/-- The homotopy zero locus on the empty set is empty. -/
@[simp, grind =] theorem homotopyZeroLocus_empty (h : ℝ → E → E) :
    homotopyZeroLocus h ∅ = ∅ := by ext p; simp

/-- A homotopy $h : \mathbb{R} \to E \to E$ on $U$ is degree-admissible if $U$ is open,
$(t, x) \mapsto h_t(x)$ is continuous on $[0, 1] \times \overline{U}$, and `homotopyZeroLocus h U`
is a compact subset of $[0, 1] \times U$. -/
def IsDegreeAdmissibleHomotopy (h : ℝ → E → E) (U : Set E) : Prop :=
  IsOpen U ∧ ContinuousOn (fun p : ℝ × E ↦ h p.1 p.2) (Icc 0 1 ×ˢ closure U) ∧
    homotopyZeroLocus h U ⊆ Icc 0 1 ×ˢ U ∧ IsCompact (homotopyZeroLocus h U)
/-- Characterization of `Dynamics.IsDegreeAdmissibleHomotopy`. -/
@[simp, grind =] theorem isDegreeAdmissibleHomotopy_iff (h : ℝ → E → E) (U : Set E) :
    IsDegreeAdmissibleHomotopy h U ↔
      IsOpen U ∧ ContinuousOn (fun p : ℝ × E ↦ h p.1 p.2) (Icc 0 1 ×ˢ closure U) ∧
        homotopyZeroLocus h U ⊆ Icc 0 1 ×ˢ U ∧ IsCompact (homotopyZeroLocus h U) := Iff.rfl
/-- The domain $U$ of a degree-admissible homotopy is open. -/
theorem IsDegreeAdmissibleHomotopy.isOpen {h : ℝ → E → E} {U : Set E}
    (hh : IsDegreeAdmissibleHomotopy h U) : IsOpen U := hh.1
/-- A degree-admissible homotopy is jointly continuous on $[0, 1] \times \overline{U}$. -/
theorem IsDegreeAdmissibleHomotopy.continuousOn {h : ℝ → E → E} {U : Set E}
    (hh : IsDegreeAdmissibleHomotopy h U) :
    ContinuousOn (fun p : ℝ × E ↦ h p.1 p.2) (Icc 0 1 ×ˢ closure U) := hh.2.1
/-- The spacetime zero locus of a degree-admissible homotopy lies in $[0, 1] \times U$. -/
theorem IsDegreeAdmissibleHomotopy.subset {h : ℝ → E → E} {U : Set E}
    (hh : IsDegreeAdmissibleHomotopy h U) : homotopyZeroLocus h U ⊆ Icc 0 1 ×ˢ U := hh.2.2.1
/-- The spacetime zero locus of a degree-admissible homotopy is compact. -/
theorem IsDegreeAdmissibleHomotopy.isCompact {h : ℝ → E → E} {U : Set E}
    (hh : IsDegreeAdmissibleHomotopy h U) : IsCompact (homotopyZeroLocus h U) := hh.2.2.2

end DegreeAdmissibility

section IterateAdmissibility

variable {X : Type*} [TopologicalSpace X]

/-- Closed-domain $n$-th iterate fixed-point locus $\mathrm{Fix}(f^{[n]}) \cap \overline{U}$. -/
def iterateFixedLocus (n : ℕ) (f : X → X) (U : Set X) : Set X := fixedPoints (f^[n]) ∩ closure U
/-- Definitional equality for `Dynamics.iterateFixedLocus`. -/
theorem iterateFixedLocus_def (n : ℕ) (f : X → X) (U : Set X) :
    iterateFixedLocus n f U = fixedPoints (f^[n]) ∩ closure U := rfl
/-- Membership characterization for `Dynamics.iterateFixedLocus`. -/
@[simp, grind =] theorem mem_iterateFixedLocus (n : ℕ) (f : X → X) (U : Set X) (x : X) :
    x ∈ iterateFixedLocus n f U ↔ f^[n] x = x ∧ x ∈ closure U := Iff.rfl
/-- The iterate fixed-point locus on the empty set is empty. -/
@[simp, grind =] theorem iterateFixedLocus_empty (n : ℕ) (f : X → X) :
    iterateFixedLocus n f ∅ = ∅ := by simp [iterateFixedLocus]
/-- The $0$-th iterate fixed-point locus on $U$ is $\overline{U}$. -/
@[simp, grind =] theorem iterateFixedLocus_zero (f : X → X) (U : Set X) :
    iterateFixedLocus 0 f U = closure U := by ext x; simp

/-- A pair $(f, U)$ is $n$-admissible if $U$ is open, $f^{[n]}$ is continuous on $\overline{U}$,
and `iterateFixedLocus n f U` is a compact subset of $U$. -/
def IsIterateAdmissiblePair (n : ℕ) (f : X → X) (U : Set X) : Prop :=
  IsOpen U ∧ ContinuousOn (f^[n]) (closure U) ∧
    iterateFixedLocus n f U ⊆ U ∧ IsCompact (iterateFixedLocus n f U)
/-- Characterization of `Dynamics.IsIterateAdmissiblePair`. -/
@[simp, grind =] theorem isIterateAdmissiblePair_iff (n : ℕ) (f : X → X) (U : Set X) :
    IsIterateAdmissiblePair n f U ↔ IsOpen U ∧ ContinuousOn (f^[n]) (closure U) ∧
      iterateFixedLocus n f U ⊆ U ∧ IsCompact (iterateFixedLocus n f U) := Iff.rfl
/-- The domain $U$ of an $n$-admissible pair is open. -/
theorem IsIterateAdmissiblePair.isOpen {n : ℕ} {f : X → X} {U : Set X}
    (hf : IsIterateAdmissiblePair n f U) : IsOpen U := hf.1
/-- The $n$-th iterate of an $n$-admissible pair is continuous on $\overline{U}$. -/
theorem IsIterateAdmissiblePair.continuousOn {n : ℕ} {f : X → X} {U : Set X}
    (hf : IsIterateAdmissiblePair n f U) : ContinuousOn (f^[n]) (closure U) := hf.2.1
/-- The iterate fixed-point locus of an $n$-admissible pair lies inside $U$. -/
theorem IsIterateAdmissiblePair.subset {n : ℕ} {f : X → X} {U : Set X}
    (hf : IsIterateAdmissiblePair n f U) : iterateFixedLocus n f U ⊆ U := hf.2.2.1
/-- The iterate fixed-point locus of an $n$-admissible pair is compact. -/
theorem IsIterateAdmissiblePair.isCompact {n : ℕ} {f : X → X} {U : Set X}
    (hf : IsIterateAdmissiblePair n f U) : IsCompact (iterateFixedLocus n f U) := hf.2.2.2

/-- Spacetime $n$-th iterate fixed-point locus
$\{(t, x) \in [0, 1] \times \overline{U} \mid H_t^{[n]}(x) = x\}$ of $H$. -/
def homotopyIterateFixedLocus (n : ℕ) (H : ℝ → X → X) (U : Set X) : Set (ℝ × X) :=
  {p : ℝ × X | p.1 ∈ Icc 0 1 ∧ p.2 ∈ closure U ∧ (H p.1)^[n] p.2 = p.2}
/-- Definitional equality for `Dynamics.homotopyIterateFixedLocus`. -/
theorem homotopyIterateFixedLocus_def (n : ℕ) (H : ℝ → X → X) (U : Set X) :
    homotopyIterateFixedLocus n H U =
      {p : ℝ × X | p.1 ∈ Icc 0 1 ∧ p.2 ∈ closure U ∧ (H p.1)^[n] p.2 = p.2} := rfl
/-- Membership characterization for `Dynamics.homotopyIterateFixedLocus`. -/
@[simp, grind =] theorem mem_homotopyIterateFixedLocus (n : ℕ) (H : ℝ → X → X) (U : Set X)
    (p : ℝ × X) : p ∈ homotopyIterateFixedLocus n H U ↔
      p.1 ∈ Icc 0 1 ∧ p.2 ∈ closure U ∧ (H p.1)^[n] p.2 = p.2 := Iff.rfl
/-- The homotopy iterate fixed-point locus on the empty set is empty. -/
@[simp, grind =] theorem homotopyIterateFixedLocus_empty (n : ℕ) (H : ℝ → X → X) :
    homotopyIterateFixedLocus n H ∅ = ∅ := by ext p; simp
/-- The $0$-th homotopy iterate fixed-point locus on $U$ is $[0, 1] \times \overline{U}$. -/
@[simp, grind =] theorem homotopyIterateFixedLocus_zero (H : ℝ → X → X) (U : Set X) :
    homotopyIterateFixedLocus 0 H U = Icc 0 1 ×ˢ closure U := by ext ⟨t, x⟩; simp

/-- A homotopy $H : \mathbb{R} \to X \to X$ on $U$ is $n$-admissible if $U$ is open,
$(t, x) \mapsto H_t^{[n]}(x)$ is continuous on $[0, 1] \times \overline{U}$, and
`homotopyIterateFixedLocus n H U` is a compact subset of $[0, 1] \times U$. -/
def IsIterateAdmissibleHomotopy (n : ℕ) (H : ℝ → X → X) (U : Set X) : Prop :=
  IsOpen U ∧ ContinuousOn (fun p : ℝ × X ↦ (H p.1)^[n] p.2) (Icc 0 1 ×ˢ closure U) ∧
    homotopyIterateFixedLocus n H U ⊆ Icc 0 1 ×ˢ U ∧ IsCompact (homotopyIterateFixedLocus n H U)
/-- Characterization of `Dynamics.IsIterateAdmissibleHomotopy`. -/
@[simp, grind =] theorem isIterateAdmissibleHomotopy_iff (n : ℕ) (H : ℝ → X → X) (U : Set X) :
    IsIterateAdmissibleHomotopy n H U ↔
      IsOpen U ∧ ContinuousOn (fun p : ℝ × X ↦ (H p.1)^[n] p.2) (Icc 0 1 ×ˢ closure U) ∧
        homotopyIterateFixedLocus n H U ⊆ Icc 0 1 ×ˢ U ∧
        IsCompact (homotopyIterateFixedLocus n H U) := Iff.rfl
/-- The domain $U$ of an $n$-admissible homotopy is open. -/
theorem IsIterateAdmissibleHomotopy.isOpen {n : ℕ} {H : ℝ → X → X} {U : Set X}
    (hH : IsIterateAdmissibleHomotopy n H U) : IsOpen U := hH.1
/-- The $n$-th iterate of an $n$-admissible homotopy is jointly continuous on
$[0, 1] \times \overline{U}$. -/
theorem IsIterateAdmissibleHomotopy.continuousOn {n : ℕ} {H : ℝ → X → X} {U : Set X}
    (hH : IsIterateAdmissibleHomotopy n H U) :
    ContinuousOn (fun p : ℝ × X ↦ (H p.1)^[n] p.2) (Icc 0 1 ×ˢ closure U) := hH.2.1
/-- The spacetime iterate fixed-point locus of an $n$-admissible homotopy lies in
$[0, 1] \times U$. -/
theorem IsIterateAdmissibleHomotopy.subset {n : ℕ} {H : ℝ → X → X} {U : Set X}
    (hH : IsIterateAdmissibleHomotopy n H U) :
    homotopyIterateFixedLocus n H U ⊆ Icc 0 1 ×ˢ U := hH.2.2.1
/-- The spacetime iterate fixed-point locus of an $n$-admissible homotopy is compact. -/
theorem IsIterateAdmissibleHomotopy.isCompact {n : ℕ} {H : ℝ → X → X} {U : Set X}
    (hH : IsIterateAdmissibleHomotopy n H U) :
    IsCompact (homotopyIterateFixedLocus n H U) := hH.2.2.2
/-- Every slice $(H_t, W)$ ($t \in [0, 1]$) of an $n$-admissible homotopy is $n$-admissible. -/
theorem IsIterateAdmissibleHomotopy.at_mem {n : ℕ} {H : ℝ → X → X} {W : Set X}
    (hH : IsIterateAdmissibleHomotopy n H W) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    IsIterateAdmissiblePair n (H t) W := by
  have himg : iterateFixedLocus n (H t) W =
      Prod.snd '' (homotopyIterateFixedLocus n H W ∩ ({t} ×ˢ univ)) := by
    ext x
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨(t, x), ⟨⟨ht, h2, h1⟩, rfl, trivial⟩, rfl⟩,
      fun ⟨⟨_, _⟩, ⟨⟨_, h2, h1⟩, rfl, _⟩, rfl⟩ ↦ ⟨h1, h2⟩⟩
  refine ⟨hH.isOpen, hH.continuousOn.comp (Continuous.prodMk_right t).continuousOn
      fun _ hx ↦ ⟨ht, hx⟩, fun x hx ↦ (hH.subset (a := (t, x)) ⟨ht, hx.2, hx.1⟩).2,
    himg ▸ (hH.isCompact.inter_right (isClosed_singleton.prod isClosed_univ)).image continuous_snd⟩
/-- Initial slice admissibility at $t = 0$ for an $n$-admissible homotopy on $W$. -/
theorem IsIterateAdmissibleHomotopy.at_zero {n : ℕ} {H : ℝ → X → X} {W : Set X}
    (hH : IsIterateAdmissibleHomotopy n H W) : IsIterateAdmissiblePair n (H 0) W :=
  hH.at_mem ⟨le_rfl, zero_le_one⟩
/-- Terminal slice admissibility at $t = 1$ for an $n$-admissible homotopy on $W$. -/
theorem IsIterateAdmissibleHomotopy.at_one {n : ℕ} {H : ℝ → X → X} {W : Set X}
    (hH : IsIterateAdmissibleHomotopy n H W) : IsIterateAdmissiblePair n (H 1) W :=
  hH.at_mem ⟨zero_le_one, le_rfl⟩

end IterateAdmissibility

section TopologicalDegreeClass

/-- Typeclass equipping $E$ with a canonical Brouwer topological degree `deg`. -/
@[ext]
class TopologicalDegreeTheory (E : Type*) [AddGroup E] [TopologicalSpace E] where
  /-- The integer-valued Brouwer topological degree $\deg(f, U) \in \mathbb{Z}$. -/
  deg : (E → E) → Set E → ℤ
  /-- Shifted-identity normalization inside $U$. -/
  norm_in : ∀ {U : Set E} {c : E}, IsOpen U → c ∈ U → deg (fun x ↦ x - c) U = 1
  /-- Shifted-identity normalization outside $\overline{U}$. -/
  norm_out : ∀ {U : Set E} {c : E}, IsOpen U → c ∉ closure U → deg (fun x ↦ x - c) U = 0
  /-- Binary domain additivity on disjoint open subsets covering `degreeZeroLocus f U`. -/
  add_disjoint : ∀ {f : E → E} {U U₁ U₂ : Set E}, IsDegreeAdmissiblePair f U → IsOpen U₁ →
    IsOpen U₂ → U₁ ⊆ U → U₂ ⊆ U → Disjoint U₁ U₂ → degreeZeroLocus f U ⊆ U₁ ∪ U₂ →
    deg f U = deg f U₁ + deg f U₂
  /-- Homotopy invariance along degree-admissible homotopies on $U$. -/
  homotopy_invariant : ∀ {h : ℝ → E → E} {U : Set E},
    IsDegreeAdmissibleHomotopy h U → deg (h 0) U = deg (h 1) U

variable {E : Type*} [AddGroup E] [TopologicalSpace E]

/-- `Prop`-valued mixin class asserting that `deg : (E → E) → Set E → ℤ` is a Brouwer topological
degree: shifted-identity normalization, disjoint domain additivity, and homotopy invariance. -/
class IsTopologicalDegree (deg : (E → E) → Set E → ℤ) : Prop where
  /-- Shifted-identity normalization inside $U$: $\deg(x \mapsto x - c, U) = 1$ for $c \in U$. -/
  norm_in : ∀ {U : Set E} {c : E}, IsOpen U → c ∈ U → deg (fun x ↦ x - c) U = 1
  /-- Shifted-identity normalization outside $\overline{U}$: $\deg(x \mapsto x - c, U) = 0$. -/
  norm_out : ∀ {U : Set E} {c : E}, IsOpen U → c ∉ closure U → deg (fun x ↦ x - c) U = 0
  /-- Binary domain additivity on disjoint open subsets covering `degreeZeroLocus f U`. -/
  add_disjoint : ∀ {f : E → E} {U U₁ U₂ : Set E}, IsDegreeAdmissiblePair f U → IsOpen U₁ →
    IsOpen U₂ → U₁ ⊆ U → U₂ ⊆ U → Disjoint U₁ U₂ → degreeZeroLocus f U ⊆ U₁ ∪ U₂ →
    deg f U = deg f U₁ + deg f U₂
  /-- Homotopy invariance along degree-admissible homotopies $h$ on $U$. -/
  homotopy_invariant : ∀ {h : ℝ → E → E} {U : Set E},
    IsDegreeAdmissibleHomotopy h U → deg (h 0) U = deg (h 1) U

/-- Characterization of `Dynamics.IsTopologicalDegree`. -/
@[simp, grind =] theorem isTopologicalDegree_iff (deg : (E → E) → Set E → ℤ) :
    IsTopologicalDegree deg ↔
      (∀ {U : Set E} {c : E}, IsOpen U → c ∈ U → deg (fun x ↦ x - c) U = 1) ∧
      (∀ {U : Set E} {c : E}, IsOpen U → c ∉ closure U → deg (fun x ↦ x - c) U = 0) ∧
      (∀ {f : E → E} {U U₁ U₂ : Set E}, IsDegreeAdmissiblePair f U → IsOpen U₁ → IsOpen U₂ →
        U₁ ⊆ U → U₂ ⊆ U → Disjoint U₁ U₂ → degreeZeroLocus f U ⊆ U₁ ∪ U₂ →
        deg f U = deg f U₁ + deg f U₂) ∧
      (∀ {h : ℝ → E → E} {U : Set E}, IsDegreeAdmissibleHomotopy h U → deg (h 0) U = deg (h 1) U) :=
  ⟨fun h ↦ ⟨h.norm_in, h.norm_out, h.add_disjoint, h.homotopy_invariant⟩,
    fun ⟨h₁, h₂, h₃, h₄⟩ ↦ ⟨h₁, h₂, h₃, h₄⟩⟩

/-- Construct a `TopologicalDegreeTheory E` from a functional satisfying `IsTopologicalDegree`. -/
@[instance_reducible]
def TopologicalDegreeTheory.ofIsTopologicalDegree (d : (E → E) → Set E → ℤ)
    (hd : IsTopologicalDegree d) : TopologicalDegreeTheory E :=
  ⟨d, hd.norm_in, hd.norm_out, hd.add_disjoint, hd.homotopy_invariant⟩
/-- The underlying degree functional of `TopologicalDegreeTheory.ofIsTopologicalDegree` is `d`. -/
@[simp] theorem TopologicalDegreeTheory.ofIsTopologicalDegree_deg (d : (E → E) → Set E → ℤ)
    (h : IsTopologicalDegree d) : (TopologicalDegreeTheory.ofIsTopologicalDegree d h).deg = d := rfl

/-- Canonical Brouwer topological degree $\deg(f, U) \in \mathbb{Z}$ on $E$. -/
def brouwerTopologicalDegree [TopologicalDegreeTheory E] (f : E → E) (U : Set E) : ℤ :=
  TopologicalDegreeTheory.deg f U
/-- Definitional equality for `Dynamics.brouwerTopologicalDegree`. -/
theorem brouwerTopologicalDegree_def [TopologicalDegreeTheory E] (f : E → E) (U : Set E) :
    brouwerTopologicalDegree f U = TopologicalDegreeTheory.deg f U := rfl

/-- The canonical degree `brouwerTopologicalDegree` satisfies `IsTopologicalDegree`. -/
instance instIsTopologicalDegreeBrouwer [TopologicalDegreeTheory E] :
    IsTopologicalDegree (brouwerTopologicalDegree (E := E)) :=
  ⟨TopologicalDegreeTheory.norm_in, TopologicalDegreeTheory.norm_out,
    TopologicalDegreeTheory.add_disjoint, TopologicalDegreeTheory.homotopy_invariant⟩

end TopologicalDegreeClass

section FixedPointIndexClass

/-- Typeclass equipping $X$ with a canonical fixed-point index `index`. -/
@[ext]
class FixedPointIndexTheory (X : Type*) [TopologicalSpace X] where
  /-- The integer-valued fixed-point index $i(f, U) \in \mathbb{Z}$. -/
  index : (X → X) → Set X → ℤ
  /-- Constant-map normalization inside $U$. -/
  norm_in : ∀ {U : Set X} {c : X}, IsOpen U → c ∈ U → index (fun _ ↦ c) U = 1
  /-- Constant-map normalization outside $\overline{U}$. -/
  norm_out : ∀ {U : Set X} {c : X}, IsOpen U → c ∉ closure U → index (fun _ ↦ c) U = 0
  /-- Binary domain additivity on disjoint open subsets covering `iterateFixedLocus 1 f U`. -/
  add_disjoint : ∀ {f : X → X} {U U₁ U₂ : Set X}, IsIterateAdmissiblePair 1 f U → IsOpen U₁ →
    IsOpen U₂ → U₁ ⊆ U → U₂ ⊆ U → Disjoint U₁ U₂ → iterateFixedLocus 1 f U ⊆ U₁ ∪ U₂ →
    index f U = index f U₁ + index f U₂
  /-- Homotopy invariance along $1$-admissible homotopies on $U$. -/
  homotopy_invariant : ∀ {H : ℝ → X → X} {U : Set X},
    IsIterateAdmissibleHomotopy 1 H U → index (H 0) U = index (H 1) U

variable {X : Type*} [TopologicalSpace X]

/-- `Prop`-valued mixin class asserting that `idx : (X → X) → Set X → ℤ` is a fixed-point index:
constant-map normalization, disjoint domain additivity, and $1$-admissible homotopy invariance. -/
class IsFixedPointIndex (idx : (X → X) → Set X → ℤ) : Prop where
  /-- Constant-map normalization inside $U$: $i(x \mapsto c, U) = 1$ for $c \in U$. -/
  norm_in : ∀ {U : Set X} {c : X}, IsOpen U → c ∈ U → idx (fun _ ↦ c) U = 1
  /-- Constant-map normalization outside $\overline{U}$: $i(x \mapsto c, U) = 0$. -/
  norm_out : ∀ {U : Set X} {c : X}, IsOpen U → c ∉ closure U → idx (fun _ ↦ c) U = 0
  /-- Binary domain additivity on disjoint open subsets covering `iterateFixedLocus 1 f U`. -/
  add_disjoint : ∀ {f : X → X} {U U₁ U₂ : Set X}, IsIterateAdmissiblePair 1 f U → IsOpen U₁ →
    IsOpen U₂ → U₁ ⊆ U → U₂ ⊆ U → Disjoint U₁ U₂ → iterateFixedLocus 1 f U ⊆ U₁ ∪ U₂ →
    idx f U = idx f U₁ + idx f U₂
  /-- Homotopy invariance along $1$-admissible homotopies $H$ on $U$. -/
  homotopy_invariant : ∀ {H : ℝ → X → X} {U : Set X},
    IsIterateAdmissibleHomotopy 1 H U → idx (H 0) U = idx (H 1) U

/-- Characterization of `Dynamics.IsFixedPointIndex`. -/
@[simp, grind =] theorem isFixedPointIndex_iff (idx : (X → X) → Set X → ℤ) :
    IsFixedPointIndex idx ↔
      (∀ {U : Set X} {c : X}, IsOpen U → c ∈ U → idx (fun _ ↦ c) U = 1) ∧
      (∀ {U : Set X} {c : X}, IsOpen U → c ∉ closure U → idx (fun _ ↦ c) U = 0) ∧
      (∀ {f : X → X} {U U₁ U₂ : Set X}, IsIterateAdmissiblePair 1 f U → IsOpen U₁ → IsOpen U₂ →
        U₁ ⊆ U → U₂ ⊆ U → Disjoint U₁ U₂ → iterateFixedLocus 1 f U ⊆ U₁ ∪ U₂ →
        idx f U = idx f U₁ + idx f U₂) ∧
      (∀ {H : ℝ → X → X} {U : Set X},
        IsIterateAdmissibleHomotopy 1 H U → idx (H 0) U = idx (H 1) U) :=
  ⟨fun h ↦ ⟨h.norm_in, h.norm_out, h.add_disjoint, h.homotopy_invariant⟩,
    fun ⟨h₁, h₂, h₃, h₄⟩ ↦ ⟨h₁, h₂, h₃, h₄⟩⟩

/-- Construct a `FixedPointIndexTheory X` from a functional satisfying `IsFixedPointIndex`. -/
@[instance_reducible]
def FixedPointIndexTheory.ofIsFixedPointIndex (idx : (X → X) → Set X → ℤ)
    (hidx : IsFixedPointIndex idx) : FixedPointIndexTheory X :=
  ⟨idx, hidx.norm_in, hidx.norm_out, hidx.add_disjoint, hidx.homotopy_invariant⟩
/-- The underlying index functional of `FixedPointIndexTheory.ofIsFixedPointIndex` is `i`. -/
@[simp] theorem FixedPointIndexTheory.ofIsFixedPointIndex_index (i : (X → X) → Set X → ℤ)
    (hi : IsFixedPointIndex i) : (FixedPointIndexTheory.ofIsFixedPointIndex i hi).index = i := rfl

/-- Canonical fixed-point index $i(f, U) \in \mathbb{Z}$ on $X$. -/
def fixedPointIndex [FixedPointIndexTheory X] (f : X → X) (U : Set X) : ℤ :=
  FixedPointIndexTheory.index f U
/-- Definitional equality for `Dynamics.fixedPointIndex`. -/
theorem fixedPointIndex_def [FixedPointIndexTheory X] (f : X → X) (U : Set X) :
    fixedPointIndex f U = FixedPointIndexTheory.index f U := rfl

/-- The canonical fixed-point index `fixedPointIndex` satisfies `IsFixedPointIndex`. -/
instance instIsFixedPointIndex [FixedPointIndexTheory X] :
    IsFixedPointIndex (fixedPointIndex (X := X)) :=
  ⟨FixedPointIndexTheory.norm_in, FixedPointIndexTheory.norm_out,
    FixedPointIndexTheory.add_disjoint, FixedPointIndexTheory.homotopy_invariant⟩

end FixedPointIndexClass

section ConjugateIterationAndLoci

variable {E X Y : Type*}

/-- Iterating `P ∘ f ∘ P.symm` by an equivalence $P : X \simeq Y$ conjugates $f^{[k]}$. -/
theorem iterate_conj_equiv (P : X ≃ Y) (f : X → X) (k : ℕ) (y : Y) :
    (fun z ↦ P (f (P.symm z)))^[k] y = P (f^[k] (P.symm y)) := by
  simpa using (Semiconj.iterate_right (f := P) (ga := f)
    (gb := fun z ↦ P (f (P.symm z))) (fun _ ↦ by simp) k (P.symm y)).symm

/-- Fixed points of `(P ∘ f ∘ P.symm)^[k]` are the image under $P$ of `fixedPoints (f^[k])`. -/
theorem fixedPoints_iterate_conj_equiv (P : X ≃ Y) (f : X → X) (k : ℕ) :
    fixedPoints ((fun z ↦ P (f (P.symm z)))^[k]) = P '' fixedPoints (f^[k]) := by
  ext y; simp only [mem_fixedPoints, IsFixedPt, iterate_conj_equiv, mem_image]
  exact ⟨fun hy ↦ ⟨P.symm y, P.injective (by rw [hy, P.apply_symm_apply]), P.apply_symm_apply y⟩,
    fun ⟨x, hx, hxy⟩ ↦ hxy ▸ by rw [P.symm_apply_apply, show f^[k] x = x from hx]⟩

/-- If $K$ is a compact subset of a $T_2$ space $X$ and $h$ is continuous on $K$, then
$\mathrm{Fix}(h) \cap K$ is compact. -/
theorem _root_.IsCompact.inter_fixedPoints_of_continuousOn [TopologicalSpace X] [T2Space X]
    {h : X → X} {K : Set X} (hK : IsCompact K) (hcont : ContinuousOn h K) :
    IsCompact (fixedPoints h ∩ K) := by
  refine hK.of_isClosed_subset ?_ inter_subset_right
  convert (hcont.prodMk continuousOn_id).preimage_isClosed_of_isClosed
    hK.isClosed isClosed_diagonal using 1
  ext x; simp [IsFixedPt, and_comm]

/-- On an additive group $E$, $\mathrm{Fix}(f)$ equals $(\mathrm{id} - f)^{-1}(\{0\})$. -/
theorem fixedPoints_eq_preimage_displacementMap [AddGroup E] (f : E → E) :
    fixedPoints f = displacementMap f ⁻¹' {0} := by ext x; simp [IsFixedPt, sub_eq_zero, eq_comm]

/-- On an additive group $E$ with a topology, `iterateFixedLocus 1 f U` equals
`degreeZeroLocus (displacementMap f) U`. -/
@[simp, grind =] theorem iterateFixedLocus_one_eq_degreeZeroLocus_displacementMap
    [AddGroup E] [TopologicalSpace E] (f : E → E) (U : Set E) :
    iterateFixedLocus 1 f U = degreeZeroLocus (displacementMap f) U := by
  ext x; simp [sub_eq_zero, eq_comm]

/-- On a commutative additive group $E$, `degreeZeroLocus f U` equals
`iterateFixedLocus 1 (displacementMap f) U`. -/
theorem degreeZeroLocus_eq_iterateFixedLocus_one_displacementMap
    [AddCommGroup E] [TopologicalSpace E] (f : E → E) (U : Set E) :
    degreeZeroLocus f U = iterateFixedLocus 1 (displacementMap f) U := by
  rw [iterateFixedLocus_one_eq_degreeZeroLocus_displacementMap, displacementMap_involutive]

/-- On an additive group $E$, `homotopyIterateFixedLocus 1 H U` equals
`homotopyZeroLocus (displacementHomotopy H) U`. -/
@[simp, grind =] theorem homotopyIterateFixedLocus_one_eq_homotopyZeroLocus_displacementHomotopy
    [AddGroup E] [TopologicalSpace E] (H : ℝ → E → E) (U : Set E) :
    homotopyIterateFixedLocus 1 H U = homotopyZeroLocus (displacementHomotopy H) U := by
  ext ⟨t, x⟩; simp [sub_eq_zero, eq_comm]

/-- Precomposition of $\Phi : (E \to E) \to \mathrm{Set}\,E \to \mathbb{Z}$ with
$f \mapsto \mathrm{id} - f$: $(\Phi^\flat)(f, U) = \Phi(\mathrm{id} - f, U)$. -/
def displacementTransfer [Sub E] (Φ : (E → E) → Set E → ℤ) (f : E → E) (U : Set E) : ℤ :=
  Φ (displacementMap f) U
/-- Definitional equality for `Dynamics.displacementTransfer`. -/
theorem displacementTransfer_def [Sub E] (Φ : (E → E) → Set E → ℤ) :
    displacementTransfer Φ = fun f U ↦ Φ (displacementMap f) U := rfl
/-- Pointwise evaluation of `Dynamics.displacementTransfer`. -/
@[simp, grind =] theorem displacementTransfer_apply [Sub E] (Φ : (E → E) → Set E → ℤ) (f : E → E)
    (U : Set E) : displacementTransfer Φ f U = Φ (displacementMap f) U := rfl

/-- On a commutative additive group $E$, `displacementTransfer` is an involution. -/
@[simp, grind =] theorem displacementTransfer_involutive [AddCommGroup E]
    (Φ : (E → E) → Set E → ℤ) : displacementTransfer (displacementTransfer Φ) = Φ := by
  ext f U; simp

variable (E) in
/-- Canonical involutive equivalence on `(E → E) → Set E → ℤ` induced by `displacementTransfer`. -/
def displacementEquiv [AddCommGroup E] : ((E → E) → Set E → ℤ) ≃ ((E → E) → Set E → ℤ) where
  toFun := displacementTransfer
  invFun := displacementTransfer
  left_inv := displacementTransfer_involutive
  right_inv := displacementTransfer_involutive
/-- Definitional equality for the underlying function of `Dynamics.displacementEquiv`. -/
theorem displacementEquiv_def [AddCommGroup E] :
    ⇑(displacementEquiv E) = displacementTransfer := rfl
/-- Forward evaluation of `Dynamics.displacementEquiv`. -/
@[simp, grind =] theorem displacementEquiv_apply [AddCommGroup E] (Φ : (E → E) → Set E → ℤ) :
    displacementEquiv E Φ = displacementTransfer Φ := rfl
/-- Inverse evaluation of `Dynamics.displacementEquiv`. -/
@[simp, grind =] theorem displacementEquiv_symm_apply [AddCommGroup E] (Φ : (E → E) → Set E → ℤ) :
    (displacementEquiv E).symm Φ = displacementTransfer Φ := rfl

end ConjugateIterationAndLoci

section DisplacementBridge

variable {E : Type*} [AddCommGroup E] [TopologicalSpace E] [IsTopologicalAddGroup E]

/-- On a topological commutative additive group $E$, $(f, U)$ is $1$-admissible iff
$(\mathrm{id} - f, U)$ is degree-admissible. -/
theorem isIterateAdmissiblePair_one_iff_isDegreeAdmissiblePair (f : E → E) (U : Set E) :
    IsIterateAdmissiblePair 1 f U ↔ IsDegreeAdmissiblePair (displacementMap f) U := by
  refine ⟨fun h ↦ ⟨h.isOpen, continuousOn_id.sub (by simpa using h.continuousOn),
    by simpa using h.subset, by simpa using h.isCompact⟩, fun h ↦ ⟨h.isOpen, ?_,
    by simpa using h.subset, by simpa using h.isCompact⟩⟩
  exact (continuousOn_id.sub h.continuousOn).congr fun x _ ↦ by simp

/-- On a topological commutative additive group $E$, $H$ is $1$-admissible on $U$ iff
$\mathrm{id} - H$ is degree-admissible on $U$. -/
theorem isIterateAdmissibleHomotopy_one_iff_isDegreeAdmissibleHomotopy (H : ℝ → E → E)
    (U : Set E) :
    IsIterateAdmissibleHomotopy 1 H U ↔ IsDegreeAdmissibleHomotopy (displacementHomotopy H) U := by
  refine ⟨fun h ↦ ⟨h.isOpen, continuous_snd.continuousOn.sub (by simpa using h.continuousOn),
    by simpa using h.subset, by simpa using h.isCompact⟩, fun h ↦ ⟨h.isOpen, ?_,
    by simpa using h.subset, by simpa using h.isCompact⟩⟩
  exact (continuous_snd.continuousOn.sub h.continuousOn).congr fun p _ ↦ by simp

/-- If `deg` satisfies `IsTopologicalDegree`, `displacementTransfer deg` satisfies
`IsFixedPointIndex`. -/
theorem IsTopologicalDegree.displacementTransfer {deg : (E → E) → Set E → ℤ}
    (hdeg : IsTopologicalDegree deg) : IsFixedPointIndex (Dynamics.displacementTransfer deg) where
  norm_in hU hc := hdeg.norm_in hU hc
  norm_out hU hc := hdeg.norm_out hU hc
  add_disjoint hf hU₁ hU₂ hsub₁ hsub₂ hdisj hcov := by
    rw [isIterateAdmissiblePair_one_iff_isDegreeAdmissiblePair] at hf
    rw [iterateFixedLocus_one_eq_degreeZeroLocus_displacementMap] at hcov
    exact hdeg.add_disjoint hf hU₁ hU₂ hsub₁ hsub₂ hdisj hcov
  homotopy_invariant hH := by
    rw [isIterateAdmissibleHomotopy_one_iff_isDegreeAdmissibleHomotopy] at hH
    exact hdeg.homotopy_invariant hH

/-- If `idx` satisfies `IsFixedPointIndex`, `displacementTransfer idx` satisfies
`IsTopologicalDegree`. -/
theorem IsFixedPointIndex.displacementTransfer {idx : (E → E) → Set E → ℤ}
    (hidx : IsFixedPointIndex idx) : IsTopologicalDegree (Dynamics.displacementTransfer idx) where
  norm_in hU hc := by
    rw [displacementTransfer_apply, displacementMap_sub_const]; exact hidx.norm_in hU hc
  norm_out hU hc := by
    rw [displacementTransfer_apply, displacementMap_sub_const]; exact hidx.norm_out hU hc
  add_disjoint {f U U₁ U₂} hf hU₁ hU₂ hsub₁ hsub₂ hdisj hcov := by
    have hf' : IsIterateAdmissiblePair 1 (displacementMap f) U := by
      rwa [isIterateAdmissiblePair_one_iff_isDegreeAdmissiblePair, displacementMap_involutive]
    rw [degreeZeroLocus_eq_iterateFixedLocus_one_displacementMap] at hcov
    exact hidx.add_disjoint hf' hU₁ hU₂ hsub₁ hsub₂ hdisj hcov
  homotopy_invariant {h U} hh := by
    have hh' : IsIterateAdmissibleHomotopy 1 (displacementHomotopy h) U := by
      rwa [isIterateAdmissibleHomotopy_one_iff_isDegreeAdmissibleHomotopy,
        displacementHomotopy_involutive]
    exact hidx.homotopy_invariant hh'

/-- `displacementTransfer deg` satisfies `IsFixedPointIndex` iff `IsTopologicalDegree deg`. -/
@[grind =] theorem isFixedPointIndex_displacementTransfer_iff (deg : (E → E) → Set E → ℤ) :
    IsFixedPointIndex (displacementTransfer deg) ↔ IsTopologicalDegree deg :=
  ⟨fun h ↦ by simpa using h.displacementTransfer, fun h ↦ h.displacementTransfer⟩

/-- `displacementTransfer idx` satisfies `IsTopologicalDegree` iff `IsFixedPointIndex idx`. -/
@[grind =] theorem isTopologicalDegree_displacementTransfer_iff (idx : (E → E) → Set E → ℤ) :
    IsTopologicalDegree (displacementTransfer idx) ↔ IsFixedPointIndex idx :=
  ⟨fun h ↦ by simpa using h.displacementTransfer, fun h ↦ h.displacementTransfer⟩

/-- Induced `FixedPointIndexTheory` from `TopologicalDegreeTheory` via `displacementTransfer`. -/
@[instance_reducible]
def TopologicalDegreeTheory.toFixedPointIndexTheory (D : TopologicalDegreeTheory E) :
    FixedPointIndexTheory E :=
  FixedPointIndexTheory.ofIsFixedPointIndex (displacementTransfer D.deg)
    (IsTopologicalDegree.displacementTransfer ⟨D.norm_in, D.norm_out,
      D.add_disjoint, D.homotopy_invariant⟩)
/-- Evaluation of `TopologicalDegreeTheory.toFixedPointIndexTheory` via `displacementMap`. -/
@[simp, grind =] theorem TopologicalDegreeTheory.toFixedPointIndexTheory_index
    (D : TopologicalDegreeTheory E) (f : E → E) (U : Set E) :
    D.toFixedPointIndexTheory.index f U = D.deg (displacementMap f) U := rfl

/-- Induced `TopologicalDegreeTheory` from `FixedPointIndexTheory` via `displacementTransfer`. -/
@[instance_reducible]
def FixedPointIndexTheory.toTopologicalDegreeTheory (I : FixedPointIndexTheory E) :
    TopologicalDegreeTheory E :=
  TopologicalDegreeTheory.ofIsTopologicalDegree (displacementTransfer I.index)
    (IsFixedPointIndex.displacementTransfer ⟨I.norm_in, I.norm_out,
      I.add_disjoint, I.homotopy_invariant⟩)
/-- Evaluation of `FixedPointIndexTheory.toTopologicalDegreeTheory` via `displacementMap`. -/
@[simp, grind =] theorem FixedPointIndexTheory.toTopologicalDegreeTheory_deg
    (I : FixedPointIndexTheory E) (f : E → E) (U : Set E) :
    I.toTopologicalDegreeTheory.deg f U = I.index (displacementMap f) U := rfl

end DisplacementBridge

section FiniteAdditivityHelpers

private theorem biUnion_erase_disjoint_cover {α ι : Type*} [DecidableEq ι] {s : Finset ι}
    {S : Set α} {U_fam : ι → Set α} (hdisj : (s : Set ι).Pairwise (Disjoint on U_fam))
    (hcov : S ⊆ ⋃ j ∈ s, U_fam j) {i : ι} (hi : i ∈ s) :
    Disjoint (U_fam i) (⋃ j ∈ s.erase i, U_fam j) ∧ S ⊆ U_fam i ∪ ⋃ j ∈ s.erase i, U_fam j := by
  refine ⟨disjoint_iUnion₂_right.mpr fun j hj ↦
    hdisj hi (Finset.mem_of_mem_erase hj) (Finset.ne_of_mem_erase hj).symm,
    hcov.trans fun x hx ↦ ?_⟩
  rcases mem_iUnion₂.mp hx with ⟨j, hj, hxj⟩
  by_cases hji : j = i
  · subst hji; exact Or.inl hxj
  · exact Or.inr (mem_iUnion₂.mpr ⟨j, Finset.mem_erase.mpr ⟨hji, hj⟩, hxj⟩)

private theorem eq_sum_of_binary_additivity {α ι : Type*} [TopologicalSpace α]
    {Adm : Set α → Prop} {S : Set α} {val : Set α → ℤ}
    (hzero : ∀ {U}, Adm U → S ∩ U = ∅ → val U = 0)
    (hadd : ∀ {U U₁ U₂}, Adm U → IsOpen U₁ → IsOpen U₂ → U₁ ⊆ U → U₂ ⊆ U →
      Disjoint U₁ U₂ → S ∩ U ⊆ U₁ ∪ U₂ → val U = val U₁ + val U₂)
    (hres : ∀ {U U₁ U₂}, Adm U → IsOpen U₁ → IsOpen U₂ → U₂ ⊆ U →
      Disjoint U₁ U₂ → S ∩ U ⊆ U₁ ∪ U₂ → Adm U₂)
    (s : Finset ι) {U : Set α} {U_fam : ι → Set α}
    (hf : Adm U) (hopen : ∀ i ∈ s, IsOpen (U_fam i)) (hsub : ∀ i ∈ s, U_fam i ⊆ U)
    (hdisj : (s : Set ι).Pairwise (Disjoint on U_fam)) (hcov : S ∩ U ⊆ ⋃ i ∈ s, U_fam i) :
    val U = ∑ i ∈ s, val (U_fam i) := by
  induction s using Finset.cons_induction generalizing U with
  | empty => rw [Finset.sum_empty]; exact hzero hf (subset_empty_iff.mp (by simpa using hcov))
  | cons a s has ih =>
    let W := ⋃ i ∈ s, U_fam i
    have ha : a ∈ Finset.cons a s has := Finset.mem_cons_self a s
    have hs : ∀ i ∈ s, i ∈ Finset.cons a s has := fun _ hi ↦ Finset.mem_cons_of_mem hi
    have hVo : IsOpen (U_fam a) := hopen a ha
    have hWo : IsOpen W := isOpen_biUnion fun i hi ↦ hopen i (hs i hi)
    have hWs : W ⊆ U := iUnion₂_subset fun i hi ↦ hsub i (hs i hi)
    have hVWd : Disjoint (U_fam a) W := disjoint_iUnion₂_right.mpr fun i hi ↦
      hdisj ha (hs i hi) (ne_of_mem_of_not_mem hi has).symm
    have hcov_VW : S ∩ U ⊆ U_fam a ∪ W := hcov.trans fun x hx ↦ by
      rcases mem_iUnion₂.mp hx with ⟨i, hi, hxi⟩
      exact (Finset.mem_cons.mp hi).elim (fun h ↦ Or.inl (h ▸ hxi))
        (fun his ↦ Or.inr (mem_iUnion₂.mpr ⟨i, his, hxi⟩))
    rw [Finset.sum_cons, hadd hf hVo hWo (hsub a ha) hWs hVWd hcov_VW,
      ih (hres hf hVo hWo hWs hVWd hcov_VW) (fun i hi ↦ hopen i (hs i hi))
        (fun _ hi ↦ subset_biUnion_of_mem hi)
        (hdisj.mono (Finset.coe_subset.mpr (Finset.subset_cons has))) inter_subset_right]

end FiniteAdditivityHelpers

section FixedPointIndexExcision

variable {X : Type*} [TopologicalSpace X] {idx : (X → X) → Set X → ℤ}

/-- Every pair $(f, \emptyset)$ is $n$-admissible for every $n \in \mathbb{N}$. -/
theorem isIterateAdmissiblePair_empty (n : ℕ) (f : X → X) : IsIterateAdmissiblePair n f ∅ := by simp

/-- For an $n$-admissible pair $(f, U)$, `iterateFixedLocus n f U = fixedPoints (f^[n]) ∩ U`. -/
theorem IsIterateAdmissiblePair.iterateFixedLocus_eq_fixedPoints_iterate_inter
    {n : ℕ} {f : X → X} {U : Set X} (hf : IsIterateAdmissiblePair n f U) :
    iterateFixedLocus n f U = fixedPoints (f^[n]) ∩ U :=
  Subset.antisymm (fun _ hx ↦ ⟨hx.1, hf.subset hx⟩) (inter_subset_inter_right _ subset_closure)

/-- For a $1$-admissible pair $(f, U)$, `iterateFixedLocus 1 f U = fixedPoints f ∩ U`. -/
theorem IsIterateAdmissiblePair.iterateFixedLocus_one_eq_fixedPoints_inter
    {f : X → X} {U : Set X} (hf : IsIterateAdmissiblePair 1 f U) :
    iterateFixedLocus 1 f U = fixedPoints f ∩ U := by
  simpa using hf.iterateFixedLocus_eq_fixedPoints_iterate_inter

/-- If $(f, U)$ is $n$-admissible and $U_1, U_2 \subseteq U$ are disjoint open subsets covering
$\mathrm{Fix}(f^{[n]}) \cap U$, then $(f, U_1)$ is $n$-admissible. -/
theorem IsIterateAdmissiblePair.of_subset_union_disjoint_left
    {n : ℕ} {f : X → X} {U U₁ U₂ : Set X} (hf : IsIterateAdmissiblePair n f U)
    (hU₁ : IsOpen U₁) (hU₂ : IsOpen U₂) (hsub₁ : U₁ ⊆ U) (hdisj : Disjoint U₁ U₂)
    (hcov : fixedPoints (f^[n]) ∩ U ⊆ U₁ ∪ U₂) : IsIterateAdmissiblePair n f U₁ := by
  have hcl : closure U₁ ⊆ closure U := closure_mono hsub₁
  refine ⟨hU₁, hf.continuousOn.mono hcl, fun x hx ↦
    (hcov ⟨hx.1, hf.subset ⟨hx.1, hcl hx.2⟩⟩).resolve_right
      fun hx₂ ↦ (hdisj.closure_left hU₂).le_bot ⟨hx.2, hx₂⟩, ?_⟩
  have heq : iterateFixedLocus n f U₁ = iterateFixedLocus n f U ∩ closure U₁ := by
    simp [iterateFixedLocus_def, inter_assoc, inter_eq_self_of_subset_right hcl]
  exact heq ▸ hf.isCompact.inter_right isClosed_closure

/-- If $(f, U)$ is $n$-admissible and $U_1, U_2 \subseteq U$ are disjoint open subsets covering
$\mathrm{Fix}(f^{[n]}) \cap U$, then $(f, U_2)$ is $n$-admissible. -/
theorem IsIterateAdmissiblePair.of_subset_union_disjoint_right
    {n : ℕ} {f : X → X} {U U₁ U₂ : Set X} (hf : IsIterateAdmissiblePair n f U)
    (hU₁ : IsOpen U₁) (hU₂ : IsOpen U₂) (hsub₂ : U₂ ⊆ U) (hdisj : Disjoint U₁ U₂)
    (hcov : fixedPoints (f^[n]) ∩ U ⊆ U₁ ∪ U₂) : IsIterateAdmissiblePair n f U₂ :=
  hf.of_subset_union_disjoint_left hU₂ hU₁ hsub₂ hdisj.symm (by rwa [union_comm])

/-- Restricting an $n$-admissible pair $(f, U)$ to any member of a finite pairwise disjoint open
cover of $\mathrm{Fix}(f^{[n]}) \cap U$ inside $U$ yields an $n$-admissible pair. -/
theorem IsIterateAdmissiblePair.of_biUnion_disjoint {ι : Type*} {s : Finset ι}
    {n : ℕ} {f : X → X} {U : Set X} {U_fam : ι → Set X} (hf : IsIterateAdmissiblePair n f U)
    (hopen : ∀ i ∈ s, IsOpen (U_fam i)) (hsub : ∀ i ∈ s, U_fam i ⊆ U)
    (hdisj : (s : Set ι).Pairwise (Disjoint on U_fam))
    (hcov : fixedPoints (f^[n]) ∩ U ⊆ ⋃ i ∈ s, U_fam i) {i : ι} (hi : i ∈ s) :
    IsIterateAdmissiblePair n f (U_fam i) := by
  classical
  obtain ⟨hVW_disj, hcov'⟩ := biUnion_erase_disjoint_cover hdisj hcov hi
  exact hf.of_subset_union_disjoint_left (hopen i hi)
    (isOpen_biUnion fun j hj ↦ hopen j (Finset.mem_of_mem_erase hj)) (hsub i hi) hVW_disj hcov'

/-- Constant-map normalization ($c \in U$): $i(x \mapsto c, U) = 1$. -/
theorem IsFixedPointIndex.norm (hidx : IsFixedPointIndex idx) {U : Set X} {c : X}
    (hU : IsOpen U) (hc : c ∈ U) : idx (fun _ ↦ c) U = 1 := hidx.norm_in hU hc

/-- Constant-map normalization ($c \notin \overline{U}$): $i(x \mapsto c, U) = 0$. -/
theorem IsFixedPointIndex.norm_of_notMem_closure (hidx : IsFixedPointIndex idx) {U : Set X}
    {c : X} (hU : IsOpen U) (hc : c ∉ closure U) : idx (fun _ ↦ c) U = 0 := hidx.norm_out hU hc

/-- Binary additivity on `iterateFixedLocus 1 f U` for a fixed-point index `idx`. -/
theorem IsFixedPointIndex.additivity_of_iterateFixedLocus_subset (hidx : IsFixedPointIndex idx)
    {f : X → X} {U U₁ U₂ : Set X} (hf : IsIterateAdmissiblePair 1 f U)
    (hU₁ : IsOpen U₁) (hU₂ : IsOpen U₂) (hsub₁ : U₁ ⊆ U) (hsub₂ : U₂ ⊆ U)
    (hdisj : Disjoint U₁ U₂) (hcov : iterateFixedLocus 1 f U ⊆ U₁ ∪ U₂) :
    idx f U = idx f U₁ + idx f U₂ := hidx.add_disjoint hf hU₁ hU₂ hsub₁ hsub₂ hdisj hcov

/-- Binary additivity on $\mathrm{Fix}(f) \cap U$ for a fixed-point index `idx`. -/
theorem IsFixedPointIndex.additivity (hidx : IsFixedPointIndex idx) {f : X → X} {U U₁ U₂ : Set X}
    (hf : IsIterateAdmissiblePair 1 f U) (hU₁ : IsOpen U₁) (hU₂ : IsOpen U₂)
    (hsub₁ : U₁ ⊆ U) (hsub₂ : U₂ ⊆ U) (hdisj : Disjoint U₁ U₂)
    (hcov : fixedPoints f ∩ U ⊆ U₁ ∪ U₂) : idx f U = idx f U₁ + idx f U₂ := by
  rw [← hf.iterateFixedLocus_one_eq_fixedPoints_inter] at hcov
  exact hidx.additivity_of_iterateFixedLocus_subset hf hU₁ hU₂ hsub₁ hsub₂ hdisj hcov

/-- Homotopy invariance along $1$-admissible homotopies $H$ on $U$. -/
theorem IsFixedPointIndex.homotopy (hidx : IsFixedPointIndex idx) {H : ℝ → X → X} {U : Set X}
    (hH : IsIterateAdmissibleHomotopy 1 H U) : idx (H 0) U = idx (H 1) U :=
  hidx.homotopy_invariant hH

/-- Empty-set vanishing: for any fixed-point index `idx`, $i(f, \emptyset) = 0$. -/
theorem IsFixedPointIndex.apply_empty (hidx : IsFixedPointIndex idx) (f : X → X) : idx f ∅ = 0 := by
  have hadd := hidx.additivity_of_iterateFixedLocus_subset (isIterateAdmissiblePair_empty 1 f)
    isOpen_empty isOpen_empty (Subset.refl ∅) (Subset.refl ∅) (Set.disjoint_empty ∅) (by simp)
  omega

/-- Localization / excision: if $(f, U)$ is $1$-admissible, $V \subseteq U$ is open, and
`iterateFixedLocus 1 f U ⊆ V`, then $i(f, U) = i(f, V)$. -/
theorem IsFixedPointIndex.excision (hidx : IsFixedPointIndex idx) {f : X → X} {U V : Set X}
    (hf : IsIterateAdmissiblePair 1 f U) (hV : IsOpen V) (hVU : V ⊆ U)
    (hfix : iterateFixedLocus 1 f U ⊆ V) : idx f U = idx f V := by
  have hadd := hidx.additivity_of_iterateFixedLocus_subset hf hV isOpen_empty hVU
    (empty_subset U) (Set.disjoint_empty V) (by simpa using hfix)
  rwa [hidx.apply_empty f, add_zero] at hadd

/-- Localization / excision from $\mathrm{Fix}(f) \cap U \subseteq V$. -/
theorem IsFixedPointIndex.excision_of_fixedPoints_subset (hidx : IsFixedPointIndex idx)
    {f : X → X} {U V : Set X} (hf : IsIterateAdmissiblePair 1 f U) (hV : IsOpen V)
    (hVU : V ⊆ U) (hfix : fixedPoints f ∩ U ⊆ V) : idx f U = idx f V := by
  rw [← hf.iterateFixedLocus_one_eq_fixedPoints_inter] at hfix; exact hidx.excision hf hV hVU hfix

/-- Fixed-point-free vanishing when $\mathrm{Fix}(f) \cap U = \emptyset$. -/
theorem IsFixedPointIndex.apply_eq_zero_of_disjoint (hidx : IsFixedPointIndex idx) {f : X → X}
    {U : Set X} (hf : IsIterateAdmissiblePair 1 f U) (h : fixedPoints f ∩ U = ∅) : idx f U = 0 := by
  rw [hidx.excision hf isOpen_empty (empty_subset U)
    (by rw [hf.iterateFixedLocus_one_eq_fixedPoints_inter, h]), hidx.apply_empty]

/-- Fixed-point-free vanishing under `Disjoint (fixedPoints f) U`. -/
theorem IsFixedPointIndex.apply_eq_zero_of_fixedPoints_disjoint (hidx : IsFixedPointIndex idx)
    {f : X → X} {U : Set X} (hf : IsIterateAdmissiblePair 1 f U)
    (hdisj : Disjoint (fixedPoints f) U) : idx f U = 0 :=
  hidx.apply_eq_zero_of_disjoint hf (disjoint_iff_inter_eq_empty.mp hdisj)

/-- Finite `Finset` additivity of a fixed-point index across pairwise disjoint open subsets. -/
theorem IsFixedPointIndex.apply_eq_sum {ι : Type*} (hidx : IsFixedPointIndex idx) (s : Finset ι)
    {f : X → X} {U : Set X} {U_fam : ι → Set X} (hf : IsIterateAdmissiblePair 1 f U)
    (hopen : ∀ i ∈ s, IsOpen (U_fam i)) (hsub : ∀ i ∈ s, U_fam i ⊆ U)
    (hdisj : (s : Set ι).Pairwise (Disjoint on U_fam))
    (hcov : fixedPoints f ∩ U ⊆ ⋃ i ∈ s, U_fam i) : idx f U = ∑ i ∈ s, idx f (U_fam i) :=
  eq_sum_of_binary_additivity hidx.apply_eq_zero_of_disjoint hidx.additivity
    (fun h h1 h2 hs hd hc ↦ h.of_subset_union_disjoint_right h1 h2 hs hd (by simpa using hc))
    s hf hopen hsub hdisj hcov

/-- Empty-set vanishing for the canonical fixed-point index: $i(f, \emptyset) = 0$. -/
@[simp] theorem fixedPointIndex_empty [FixedPointIndexTheory X] (f : X → X) :
    fixedPointIndex f (∅ : Set X) = 0 := (instIsFixedPointIndex (X := X)).apply_empty f

/-- Excision for the canonical fixed-point index `fixedPointIndex`. -/
theorem fixedPointIndex_excision [FixedPointIndexTheory X] {f : X → X} {U V : Set X}
    (hf : IsIterateAdmissiblePair 1 f U) (hV : IsOpen V) (hVU : V ⊆ U)
    (hfix : iterateFixedLocus 1 f U ⊆ V) : fixedPointIndex f U = fixedPointIndex f V :=
  (instIsFixedPointIndex (X := X)).excision hf hV hVU hfix

/-- Finite `Finset` additivity for the canonical fixed-point index `fixedPointIndex`. -/
theorem fixedPointIndex_eq_sum {ι : Type*} [FixedPointIndexTheory X] (s : Finset ι)
    {f : X → X} {U : Set X} {U_fam : ι → Set X} (hf : IsIterateAdmissiblePair 1 f U)
    (hopen : ∀ i ∈ s, IsOpen (U_fam i)) (hsub : ∀ i ∈ s, U_fam i ⊆ U)
    (hdisj : (s : Set ι).Pairwise (Disjoint on U_fam))
    (hcov : fixedPoints f ∩ U ⊆ ⋃ i ∈ s, U_fam i) :
    fixedPointIndex f U = ∑ i ∈ s, fixedPointIndex f (U_fam i) :=
  (instIsFixedPointIndex (X := X)).apply_eq_sum s hf hopen hsub hdisj hcov

end FixedPointIndexExcision

section DegreeAdmissibleRestrictions

variable {E : Type*} [Zero E] [TopologicalSpace E]

/-- Every pair $(f, \emptyset)$ is degree-admissible. -/
theorem isDegreeAdmissiblePair_empty (f : E → E) : IsDegreeAdmissiblePair f ∅ := by simp

/-- For a degree-admissible pair $(f, U)$, `degreeZeroLocus f U = f ⁻¹' {0} ∩ U`. -/
theorem IsDegreeAdmissiblePair.degreeZeroLocus_eq_preimage_inter {f : E → E} {U : Set E}
    (hf : IsDegreeAdmissiblePair f U) : degreeZeroLocus f U = f ⁻¹' {0} ∩ U :=
  Subset.antisymm (fun _ hx ↦ ⟨hx.1, hf.subset hx⟩) (inter_subset_inter_right _ subset_closure)

/-- If $(f, U)$ is degree-admissible and $U_1, U_2 \subseteq U$ are disjoint open subsets covering
$f^{-1}(\{0\}) \cap U$, then $(f, U_1)$ is degree-admissible. -/
theorem IsDegreeAdmissiblePair.of_subset_union_disjoint_left {f : E → E} {U U₁ U₂ : Set E}
    (hf : IsDegreeAdmissiblePair f U) (hU₁ : IsOpen U₁) (hU₂ : IsOpen U₂) (hsub₁ : U₁ ⊆ U)
    (hdisj : Disjoint U₁ U₂) (hcov : f ⁻¹' {0} ∩ U ⊆ U₁ ∪ U₂) : IsDegreeAdmissiblePair f U₁ := by
  have hcl : closure U₁ ⊆ closure U := closure_mono hsub₁
  refine ⟨hU₁, hf.continuousOn.mono hcl, fun x hx ↦
    (hcov ⟨hx.1, hf.subset ⟨hx.1, hcl hx.2⟩⟩).resolve_right
      fun hx₂ ↦ (hdisj.closure_left hU₂).le_bot ⟨hx.2, hx₂⟩, ?_⟩
  have heq : degreeZeroLocus f U₁ = degreeZeroLocus f U ∩ closure U₁ := by
    simp [degreeZeroLocus_def, inter_assoc, inter_eq_self_of_subset_right hcl]
  exact heq ▸ hf.isCompact.inter_right isClosed_closure

/-- If $(f, U)$ is degree-admissible and $U_1, U_2 \subseteq U$ are disjoint open subsets covering
$f^{-1}(\{0\}) \cap U$, then $(f, U_2)$ is degree-admissible. -/
theorem IsDegreeAdmissiblePair.of_subset_union_disjoint_right {f : E → E} {U U₁ U₂ : Set E}
    (hf : IsDegreeAdmissiblePair f U) (hU₁ : IsOpen U₁) (hU₂ : IsOpen U₂) (hsub₂ : U₂ ⊆ U)
    (hdisj : Disjoint U₁ U₂) (hcov : f ⁻¹' {0} ∩ U ⊆ U₁ ∪ U₂) : IsDegreeAdmissiblePair f U₂ :=
  hf.of_subset_union_disjoint_left hU₂ hU₁ hsub₂ hdisj.symm (by rwa [union_comm])

/-- Restricting a degree-admissible pair $(f, U)$ to any member of a finite pairwise disjoint open
cover of $f^{-1}(\{0\}) \cap U$ inside $U$ yields a degree-admissible pair. -/
theorem IsDegreeAdmissiblePair.of_biUnion_disjoint {ι : Type*} {s : Finset ι} {f : E → E}
    {U : Set E} {U_fam : ι → Set E} (hf : IsDegreeAdmissiblePair f U)
    (hopen : ∀ i ∈ s, IsOpen (U_fam i)) (hsub : ∀ i ∈ s, U_fam i ⊆ U)
    (hdisj : (s : Set ι).Pairwise (Disjoint on U_fam))
    (hcov : f ⁻¹' {0} ∩ U ⊆ ⋃ i ∈ s, U_fam i) {i : ι} (hi : i ∈ s) :
    IsDegreeAdmissiblePair f (U_fam i) := by
  classical
  obtain ⟨hVW_disj, hcov'⟩ := biUnion_erase_disjoint_cover hdisj hcov hi
  exact hf.of_subset_union_disjoint_left (hopen i hi)
    (isOpen_biUnion fun j hj ↦ hopen j (Finset.mem_of_mem_erase hj)) (hsub i hi) hVW_disj hcov'

end DegreeAdmissibleRestrictions

section TopologicalDegreeExcision

variable {E : Type*} [AddGroup E] [TopologicalSpace E] {deg : (E → E) → Set E → ℤ}

/-- Shifted-identity normalization ($c \in U$): $\deg(x \mapsto x - c, U) = 1$. -/
theorem IsTopologicalDegree.norm (hdeg : IsTopologicalDegree deg) {U : Set E} {c : E}
    (hU : IsOpen U) (hc : c ∈ U) : deg (fun x ↦ x - c) U = 1 := hdeg.norm_in hU hc

/-- Shifted-identity normalization ($c \notin \overline{U}$): $\deg(x \mapsto x - c, U) = 0$. -/
theorem IsTopologicalDegree.norm_of_notMem_closure (hdeg : IsTopologicalDegree deg) {U : Set E}
    {c : E} (hU : IsOpen U) (hc : c ∉ closure U) : deg (fun x ↦ x - c) U = 0 := hdeg.norm_out hU hc

/-- Binary additivity on `degreeZeroLocus f U` for a Brouwer topological degree `deg`. -/
theorem IsTopologicalDegree.additivity_of_degreeZeroLocus_subset (hdeg : IsTopologicalDegree deg)
    {f : E → E} {U U₁ U₂ : Set E} (hf : IsDegreeAdmissiblePair f U)
    (hU₁ : IsOpen U₁) (hU₂ : IsOpen U₂) (hsub₁ : U₁ ⊆ U) (hsub₂ : U₂ ⊆ U)
    (hdisj : Disjoint U₁ U₂) (hcov : degreeZeroLocus f U ⊆ U₁ ∪ U₂) :
    deg f U = deg f U₁ + deg f U₂ := hdeg.add_disjoint hf hU₁ hU₂ hsub₁ hsub₂ hdisj hcov

/-- Binary additivity on $f^{-1}(\{0\}) \cap U$ for a Brouwer topological degree `deg`. -/
theorem IsTopologicalDegree.additivity (hdeg : IsTopologicalDegree deg)
    {f : E → E} {U U₁ U₂ : Set E} (hf : IsDegreeAdmissiblePair f U)
    (hU₁ : IsOpen U₁) (hU₂ : IsOpen U₂) (hsub₁ : U₁ ⊆ U) (hsub₂ : U₂ ⊆ U)
    (hdisj : Disjoint U₁ U₂) (hcov : f ⁻¹' {0} ∩ U ⊆ U₁ ∪ U₂) : deg f U = deg f U₁ + deg f U₂ := by
  rw [← hf.degreeZeroLocus_eq_preimage_inter] at hcov
  exact hdeg.additivity_of_degreeZeroLocus_subset hf hU₁ hU₂ hsub₁ hsub₂ hdisj hcov

/-- Homotopy invariance along degree-admissible homotopies $h$ on $U$. -/
theorem IsTopologicalDegree.homotopy (hdeg : IsTopologicalDegree deg) {h : ℝ → E → E} {U : Set E}
    (hh : IsDegreeAdmissibleHomotopy h U) : deg (h 0) U = deg (h 1) U := hdeg.homotopy_invariant hh

/-- Empty-set vanishing for topological degree: $\deg(f, \emptyset) = 0$. -/
theorem IsTopologicalDegree.apply_empty (hdeg : IsTopologicalDegree deg) (f : E → E) :
    deg f ∅ = 0 := by
  have hadd := hdeg.additivity_of_degreeZeroLocus_subset (isDegreeAdmissiblePair_empty f)
    isOpen_empty isOpen_empty (Subset.refl ∅) (Subset.refl ∅) (Set.disjoint_empty ∅) (by simp)
  omega

/-- Localization / excision for topological degree: if $(f, U)$ is degree-admissible,
$V \subseteq U$ is open, and `degreeZeroLocus f U ⊆ V`, then $\deg(f, U) = \deg(f, V)$. -/
theorem IsTopologicalDegree.excision (hdeg : IsTopologicalDegree deg) {f : E → E} {U V : Set E}
    (hf : IsDegreeAdmissiblePair f U) (hV : IsOpen V) (hVU : V ⊆ U)
    (hzero : degreeZeroLocus f U ⊆ V) : deg f U = deg f V := by
  have hadd := hdeg.additivity_of_degreeZeroLocus_subset hf hV isOpen_empty hVU
    (empty_subset U) (Set.disjoint_empty V) (by simpa using hzero)
  rwa [hdeg.apply_empty f, add_zero] at hadd

/-- Zero-free vanishing for topological degree when $f^{-1}(\{0\}) \cap U = \emptyset$. -/
theorem IsTopologicalDegree.apply_eq_zero_of_disjoint (hdeg : IsTopologicalDegree deg)
    {f : E → E} {U : Set E} (hf : IsDegreeAdmissiblePair f U)
    (hdisj : f ⁻¹' {0} ∩ U = ∅) : deg f U = 0 := by
  have hzero : degreeZeroLocus f U ⊆ ∅ := by rw [hf.degreeZeroLocus_eq_preimage_inter, hdisj]
  rw [hdeg.excision hf isOpen_empty (empty_subset U) hzero, hdeg.apply_empty]

/-- Zero-free vanishing under `Disjoint (f ⁻¹' {0}) U`. -/
theorem IsTopologicalDegree.apply_eq_zero_of_preimage_disjoint (hdeg : IsTopologicalDegree deg)
    {f : E → E} {U : Set E} (hf : IsDegreeAdmissiblePair f U)
    (hdisj : Disjoint (f ⁻¹' {0}) U) : deg f U = 0 :=
  hdeg.apply_eq_zero_of_disjoint hf (disjoint_iff_inter_eq_empty.mp hdisj)

/-- Finite `Finset` additivity for topological degree across pairwise disjoint open subsets. -/
theorem IsTopologicalDegree.apply_eq_sum {ι : Type*} (hdeg : IsTopologicalDegree deg)
    (s : Finset ι) {f : E → E} {U : Set E} {U_fam : ι → Set E} (hf : IsDegreeAdmissiblePair f U)
    (hopen : ∀ i ∈ s, IsOpen (U_fam i)) (hsub : ∀ i ∈ s, U_fam i ⊆ U)
    (hdisj : (s : Set ι).Pairwise (Disjoint on U_fam))
    (hcov : f ⁻¹' {0} ∩ U ⊆ ⋃ i ∈ s, U_fam i) : deg f U = ∑ i ∈ s, deg f (U_fam i) :=
  eq_sum_of_binary_additivity hdeg.apply_eq_zero_of_disjoint hdeg.additivity
    (fun h h1 h2 hs hd hc ↦ h.of_subset_union_disjoint_right h1 h2 hs hd hc)
    s hf hopen hsub hdisj hcov

/-- Empty-set vanishing for the canonical Brouwer degree: $\deg(f, \emptyset) = 0$. -/
@[simp] theorem brouwerTopologicalDegree_empty [TopologicalDegreeTheory E] (f : E → E) :
    brouwerTopologicalDegree f ∅ = 0 := (instIsTopologicalDegreeBrouwer (E := E)).apply_empty f

/-- Excision for the canonical Brouwer topological degree `brouwerTopologicalDegree`. -/
theorem brouwerTopologicalDegree_excision [TopologicalDegreeTheory E] {f : E → E} {U V : Set E}
    (hf : IsDegreeAdmissiblePair f U) (hV : IsOpen V) (hVU : V ⊆ U)
    (hz : degreeZeroLocus f U ⊆ V) : brouwerTopologicalDegree f U = brouwerTopologicalDegree f V :=
  (instIsTopologicalDegreeBrouwer (E := E)).excision hf hV hVU hz

/-- Finite `Finset` additivity for the canonical Brouwer degree `brouwerTopologicalDegree`. -/
theorem brouwerTopologicalDegree_eq_sum {ι : Type*} [TopologicalDegreeTheory E] (s : Finset ι)
    {f : E → E} {U : Set E} {U_fam : ι → Set E} (hf : IsDegreeAdmissiblePair f U)
    (hopen : ∀ i ∈ s, IsOpen (U_fam i)) (hsub : ∀ i ∈ s, U_fam i ⊆ U)
    (hdisj : (s : Set ι).Pairwise (Disjoint on U_fam))
    (hcov : f ⁻¹' {0} ∩ U ⊆ ⋃ i ∈ s, U_fam i) :
    brouwerTopologicalDegree f U = ∑ i ∈ s, brouwerTopologicalDegree f (U_fam i) :=
  (instIsTopologicalDegreeBrouwer (E := E)).apply_eq_sum s hf hopen hsub hdisj hcov

end TopologicalDegreeExcision

section RealAdmissibilityWitnesses

/-- Satisfiability witness: $\mathrm{id}$ on $(-1, 1) \subseteq \mathbb{R}$ is degree-admissible. -/
theorem isDegreeAdmissiblePair_id_Ioo : IsDegreeAdmissiblePair (id : ℝ → ℝ) (Ioo (-1 : ℝ) 1) := by
  have hzero : degreeZeroLocus (id : ℝ → ℝ) (Ioo (-1 : ℝ) 1) = {0} := by
    ext x; simp only [mem_degreeZeroLocus, id_eq, mem_singleton_iff,
      closure_Ioo (by norm_num : (-1 : ℝ) ≠ 1), mem_Icc]
    exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, by subst h; constructor <;> norm_num⟩⟩
  exact ⟨isOpen_Ioo, continuousOn_id,
    hzero ▸ singleton_subset_iff.mpr ⟨by norm_num, by norm_num⟩, hzero ▸ isCompact_singleton⟩

/-- Non-tautology witness: $x \mapsto x - 1$ is not degree-admissible on $(-1, 1)$. -/
theorem not_isDegreeAdmissiblePair_sub_one_Ioo :
    ¬ IsDegreeAdmissiblePair (fun x : ℝ ↦ x - 1) (Ioo (-1 : ℝ) 1) := fun hf ↦ by
  have h1 : (1 : ℝ) ∈ degreeZeroLocus (fun x : ℝ ↦ x - 1) (Ioo (-1 : ℝ) 1) := by
    simp [closure_Ioo (by norm_num : (-1 : ℝ) ≠ 1)]
  have h1_in := hf.subset h1; norm_num at h1_in

/-- Satisfiability witness: $x \mapsto 0$ on $(-1, 1) \subseteq \mathbb{R}$ is $1$-admissible. -/
theorem isIterateAdmissiblePair_one_zero_Ioo :
    IsIterateAdmissiblePair 1 (fun _ : ℝ ↦ (0 : ℝ)) (Ioo (-1 : ℝ) 1) := by
  rw [isIterateAdmissiblePair_one_iff_isDegreeAdmissiblePair]
  have hdisp : displacementMap (fun _ : ℝ ↦ (0 : ℝ)) = id := by ext x; simp
  exact hdisp ▸ isDegreeAdmissiblePair_id_Ioo

/-- Non-tautology witness: $x \mapsto 1$ is not $1$-admissible on $(-1, 1) \subseteq \mathbb{R}$. -/
theorem not_isIterateAdmissiblePair_one_const_one_Ioo :
    ¬ IsIterateAdmissiblePair 1 (fun _ : ℝ ↦ (1 : ℝ)) (Ioo (-1 : ℝ) 1) := by
  rw [isIterateAdmissiblePair_one_iff_isDegreeAdmissiblePair]
  exact not_isDegreeAdmissiblePair_sub_one_Ioo

/-- Satisfiability witness: stationary $h_t(x) = x$ on $(-1, 1)$ is degree-admissible. -/
theorem isDegreeAdmissibleHomotopy_const_id_Ioo :
    IsDegreeAdmissibleHomotopy (fun _ : ℝ ↦ (id : ℝ → ℝ)) (Ioo (-1 : ℝ) 1) := by
  have hzero : homotopyZeroLocus (fun _ : ℝ ↦ (id : ℝ → ℝ)) (Ioo (-1 : ℝ) 1) =
      Icc (0 : ℝ) 1 ×ˢ ({0} : Set ℝ) := by
    ext ⟨t, x⟩; refine ⟨fun ⟨ht, _, hx⟩ ↦ ⟨ht, hx⟩, fun ⟨ht, hx⟩ ↦ ?_⟩
    subst hx; rw [mem_homotopyZeroLocus, closure_Ioo (by norm_num : (-1 : ℝ) ≠ 1)]
    exact ⟨ht, ⟨by norm_num, by norm_num⟩, rfl⟩
  refine ⟨isOpen_Ioo, continuous_snd.continuousOn, ?_,
    hzero ▸ isCompact_Icc.prod isCompact_singleton⟩
  rw [hzero]; rintro ⟨t, x⟩ ⟨ht, rfl : x = 0⟩; exact ⟨ht, by norm_num, by norm_num⟩

/-- Non-tautology witness: $h_t(x) = 0$ is not degree-admissible on $(-1, 1)$. -/
theorem not_isDegreeAdmissibleHomotopy_const_zero_Ioo :
    ¬ IsDegreeAdmissibleHomotopy (fun _ _ : ℝ ↦ (0 : ℝ)) (Ioo (-1 : ℝ) 1) := fun hh ↦ by
  have hm : ((0 : ℝ), (1 : ℝ)) ∈ homotopyZeroLocus (fun _ _ : ℝ ↦ (0 : ℝ)) (Ioo (-1 : ℝ) 1) := by
    simp [closure_Ioo (by norm_num : (-1 : ℝ) ≠ 1)]
  have hin := hh.subset hm; norm_num at hin

/-- Satisfiability witness: $H_t(x) = 0$ on $(-1, 1)$ is a $1$-admissible homotopy. -/
theorem isIterateAdmissibleHomotopy_one_const_zero_Ioo :
    IsIterateAdmissibleHomotopy 1 (fun _ _ : ℝ ↦ (0 : ℝ)) (Ioo (-1 : ℝ) 1) := by
  rw [isIterateAdmissibleHomotopy_one_iff_isDegreeAdmissibleHomotopy]
  have hdisp : displacementHomotopy (fun _ _ : ℝ ↦ (0 : ℝ)) = fun _ ↦ id := by ext; simp
  exact hdisp ▸ isDegreeAdmissibleHomotopy_const_id_Ioo

/-- Non-tautology witness: $H_t(x) = x$ is not a $1$-admissible homotopy on $(-1, 1)$. -/
theorem not_isIterateAdmissibleHomotopy_one_const_id_Ioo :
    ¬ IsIterateAdmissibleHomotopy 1 (fun _ : ℝ ↦ (id : ℝ → ℝ)) (Ioo (-1 : ℝ) 1) := by
  rw [isIterateAdmissibleHomotopy_one_iff_isDegreeAdmissibleHomotopy]
  have hdisp : displacementHomotopy (fun _ : ℝ ↦ (id : ℝ → ℝ)) = fun _ _ ↦ 0 := by ext; simp
  exact hdisp ▸ not_isDegreeAdmissibleHomotopy_const_zero_Ioo

/-- Satisfiability witness: reflection $x \mapsto -x$ on $(-1, 1)$ is $1$-admissible. -/
theorem isIterateAdmissiblePair_one_neg_Ioo :
    IsIterateAdmissiblePair 1 (fun x : ℝ ↦ -x) (Ioo (-1 : ℝ) 1) := by
  have hloc : iterateFixedLocus 1 (fun x : ℝ ↦ -x) (Ioo (-1 : ℝ) 1) = {0} := by
    ext x; simp only [mem_iterateFixedLocus, iterate_one, closure_Ioo (by norm_num : (-1 : ℝ) ≠ 1),
      mem_Icc, mem_singleton_iff]
    exact ⟨fun h ↦ by linarith [h.1], fun h ↦ ⟨by linarith, by subst h; norm_num⟩⟩
  exact ⟨isOpen_Ioo, continuous_neg.continuousOn,
    hloc ▸ singleton_subset_iff.mpr (by norm_num), hloc ▸ isCompact_singleton⟩

/-- Non-tautology witness on $\mathbb{R}$: the zero functional fails `IsTopologicalDegree`. -/
theorem not_isTopologicalDegree_zero :
    ¬ IsTopologicalDegree (fun (_ : ℝ → ℝ) (_ : Set ℝ) ↦ (0 : ℤ)) := fun hdeg ↦ by
  simpa using hdeg.norm isOpen_univ (mem_univ (0 : ℝ))

/-- Non-tautology witness on $\mathbb{R}$: the zero functional fails `IsFixedPointIndex`. -/
theorem not_isFixedPointIndex_zero :
    ¬ IsFixedPointIndex (fun (_ : ℝ → ℝ) (_ : Set ℝ) ↦ (0 : ℤ)) := fun hidx ↦ by
  simpa using hidx.norm isOpen_univ (mem_univ (0 : ℝ))

end RealAdmissibilityWitnesses

end Dynamics
