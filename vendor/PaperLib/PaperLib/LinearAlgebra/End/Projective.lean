module

public import PaperLib.LinearAlgebra.End.RankOne
public import TauCeti.LinearAlgebra.Charpoly.Projective
public import TauCeti.LinearAlgebra.Trace.Projective
import PaperLib.LinearAlgebra.Projective.DualBasis
import TauCeti.LinearAlgebra.Charpoly.Comp
import TauCeti.LinearAlgebra.Determinant.Basic
import TauCeti.RingTheory.Idempotents.Projective

/-!
# Projective Determinant, Reversed Characteristic Polynomial, and Split Extensions

Over a commutative ring $R$, a finitely generated projective $R$-module $M$ need not admit a global
basis, yet carries three canonical splitting-independent endomorphism invariants from Layer 2:
`LinearMap.projectiveDet` ($\det^{\mathrm{proj}}$), `LinearMap.projectiveCharpolyRev`
($P_f(X) = \det^{\mathrm{proj}}(\mathrm{id} - X f)$), and `LinearMap.projectiveTrace`
($\mathrm{tr}^{\mathrm{proj}}_M$). Building on `TauCeti` and `RankOne`, this module establishes:

1. **Projective Weinstein–Aronszajn, rectangular cyclicity, direct sums, and degree-one trace**:
   `LinearMap.projectiveDet_one_add_comp_comm`, `LinearMap.projectiveDet_one_sub_comp_comm`,
   `LinearMap.projectiveCharpolyRev_comp_comm`, `LinearMap.projectiveDet_prodMap`, and
   `LinearMap.projectiveCharpolyRev_prodMap`.
2. **Idempotent biproduct splittings and split-extension invariants**:
   for any retraction $\pi : F \to M$ and section $\sigma : M \to F$ with
   $\pi \circ \sigma = \mathrm{id}_M$, the idempotent decomposition of $F$ via
   `LinearMap.splitProdKerEquiv : (M × LinearMap.ker π) ≃ₗ[R] F`, finiteness and projectivity
   inheritance on $\ker(\pi)$, projective trace/determinant/characteristic-polynomial formulas for
   `LinearMap.splitEnd` and $\sigma \circ f \circ \pi$, and free-module characteristic-polynomial
   factorizations.
3. **Rank-one determinants and characteristic polynomials**:
   exact formulas for $\det^{\mathrm{proj}}(1 \mp \varphi \otimes v)$,
   $P_{\varphi \otimes v}(X) = 1 - \varphi(v) X$, free-module $\det(1 \mp \varphi \otimes v)$,
   $\chi_{\varphi \otimes v}(X) = X^{\mathrm{rank}_R M - 1}(X - \varphi(v))$ ($\mathrm{rank}_R M \ge
   1$), and $\det(\varphi \otimes v) = 0$ ($\mathrm{rank}_R M \ge 2$).
4. **Non-free projective separation on $\mathbb{Q} \times \mathbb{Q}$**:
   on the non-free finite projective ideal $M = (\mathbb{Q} \times \mathbb{Q}) \cdot (1, 0)$, the
   identity endomorphism has projective trace $(1, 0)$, projective determinant $1$, and non-monic
   reversed characteristic polynomial $1 - (1, 0) X$.

## Main declarations

- `LinearMap.projectiveDet_one_add_comp_comm`, `LinearMap.projectiveDet_one_sub_comp_comm`,
  `LinearMap.projectiveCharpolyRev_comp_comm`, `LinearMap.projectiveDet_prodMap`,
  `LinearMap.projectiveCharpolyRev_prodMap`,
  `LinearMap.projectiveCharpolyRev_zero`.
- `LinearMap.isIdempotentElem_comp_of_comp_eq_id`, `LinearMap.range_comp_of_comp_eq_id`,
  `LinearMap.ker_comp_of_comp_eq_id`, `LinearMap.isCompl_range_ker_of_comp_eq_id`,
  `LinearMap.splitProdKerEquiv`, `LinearMap.finite_ker_of_comp_eq_id`,
  `LinearMap.projective_ker_of_comp_eq_id`, `LinearMap.projectiveTrace_comp_of_comp_eq_id`,
  `LinearMap.projectiveTrace_splitEnd`, `LinearMap.projectiveDet_splitEnd`,
  `LinearMap.projectiveCharpolyRev_comp_of_comp_eq_id`,
  `LinearMap.projectiveCharpolyRev_splitEnd`, `LinearMap.charpoly_splitEnd`,
  `LinearMap.charpoly_comp_of_comp_eq_id`.
- `LinearMap.projectiveDet_one_sub_smulRight`, `LinearMap.projectiveDet_one_add_smulRight`,
  `LinearMap.projectiveCharpolyRev_smulRight`, `LinearMap.det_one_sub_smulRight`,
  `LinearMap.det_one_add_smulRight`, `LinearMap.charpoly_smulRight`,
  `LinearMap.det_smulRight_eq_zero`.
- `LinearMap.not_free_span_one_zero_ratProd`,
  `LinearMap.projectiveTrace_id_span_one_zero_ratProd`,
  `LinearMap.projectiveDet_id_span_one_zero_ratProd`,
  `LinearMap.projectiveCharpolyRev_id_span_one_zero_ratProd`,
  `LinearMap.not_monic_projectiveCharpolyRev_id_span_one_zero_ratProd`.
-/

public section

open Polynomial Module

namespace LinearMap

/-! ### Projective Weinstein–Aronszajn identity, cyclicity, direct sums, and linear coefficient -/

section WeinsteinAronszajn

variable {R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M] [Module.Finite R M]
  [Module.Projective R M] [AddCommGroup N] [Module R N] [Module.Finite R N] [Module.Projective R N]

/-- **Projective Weinstein–Aronszajn Identity**: for $R$-linear maps $f : M \to N$ and
$g : N \to M$ between finitely generated projective modules over a commutative ring $R$,
$\det^{\mathrm{proj}}(\mathrm{id}_M + g \circ f) = \det^{\mathrm{proj}}(\mathrm{id}_N + f \circ
g)$. -/
theorem projectiveDet_one_add_comp_comm (f : M →ₗ[R] N) (g : N →ₗ[R] M) :
    projectiveDet (1 + g ∘ₗ f) = projectiveDet (1 + f ∘ₗ g) := by
  obtain ⟨m, πM, σM, -, -, hM⟩ := Module.Finite.exists_comp_eq_id_of_projective R M
  obtain ⟨n, πN, σN, -, -, hN⟩ := Module.Finite.exists_comp_eq_id_of_projective R N
  have hxM (x : M) : πM (σM x) = x := congr($hM x)
  have hxN (y : N) : πN (σN y) = y := congr($hN y)
  have hBA : σM ∘ₗ (1 + g ∘ₗ f) ∘ₗ πM + (1 - σM ∘ₗ πM) =
      1 + (σM ∘ₗ g ∘ₗ πN) ∘ₗ (σN ∘ₗ f ∘ₗ πM) := by
    refine LinearMap.ext fun v ↦ ?_
    simp only [LinearMap.add_apply, LinearMap.sub_apply, comp_apply, _root_.one_apply_eq_self,
      map_add, hxN]
    abel
  have hAB : σN ∘ₗ (1 + f ∘ₗ g) ∘ₗ πN + (1 - σN ∘ₗ πN) =
      1 + (σN ∘ₗ f ∘ₗ πM) ∘ₗ (σM ∘ₗ g ∘ₗ πN) := by
    refine LinearMap.ext fun w ↦ ?_
    simp only [LinearMap.add_apply, LinearMap.sub_apply, comp_apply, _root_.one_apply_eq_self,
      map_add, hxM]
    abel
  rw [projectiveDet_eq_det_of_comp_eq_id πM σM hM, projectiveDet_eq_det_of_comp_eq_id πN σN hN,
    hBA, hAB, det_one_add_comp_comm]

/-- Subtraction form of the projective Weinstein–Aronszajn identity:
$\det^{\mathrm{proj}}(\mathrm{id}_M - g \circ f) = \det^{\mathrm{proj}}(\mathrm{id}_N - f \circ
g)$. -/
theorem projectiveDet_one_sub_comp_comm (f : M →ₗ[R] N) (g : N →ₗ[R] M) :
    projectiveDet (1 - g ∘ₗ f) = projectiveDet (1 - f ∘ₗ g) := by
  have h₁ : (1 - g ∘ₗ f : Module.End R M) = 1 + (-g) ∘ₗ f := by
    refine LinearMap.ext fun x ↦ ?_
    simp [sub_eq_add_neg]
  have h₂ : (1 - f ∘ₗ g : Module.End R N) = 1 + f ∘ₗ (-g) := by
    refine LinearMap.ext fun y ↦ ?_
    simp [sub_eq_add_neg]
  rw [h₁, h₂, projectiveDet_one_add_comp_comm]

/-- **Rectangular Cyclicity of the Projective Reversed Characteristic Polynomial**: for
$f : M \to N$ and $g : N \to M$ between finitely generated projective $R$-modules,
$P_{g \circ f}(X) = P_{f \circ g}(X)$ in $R[X]$. -/
theorem projectiveCharpolyRev_comp_comm (f : M →ₗ[R] N) (g : N →ₗ[R] M) :
    projectiveCharpolyRev (g ∘ₗ f) = projectiveCharpolyRev (f ∘ₗ g) := by
  rw [projectiveCharpolyRev_def, projectiveCharpolyRev_def, baseChange_comp, baseChange_comp]
  have h₁ : (X : R[X]) • (g.baseChange R[X] ∘ₗ f.baseChange R[X]) =
      g.baseChange R[X] ∘ₗ ((X : R[X]) • f.baseChange R[X]) := by
    refine LinearMap.ext fun x ↦ ?_
    simp
  have h₂ : (X : R[X]) • (f.baseChange R[X] ∘ₗ g.baseChange R[X]) =
      ((X : R[X]) • f.baseChange R[X]) ∘ₗ g.baseChange R[X] := by
    refine LinearMap.ext fun y ↦ ?_
    simp
  rw [h₁, h₂, projectiveDet_one_sub_comp_comm]

/-- On the product of two finitely generated projective $R$-modules $M$ and $N$ (without assuming
freeness), $\det^{\mathrm{proj}}(f_M \times f_N) = \det^{\mathrm{proj}}(f_M) \cdot
\det^{\mathrm{proj}}(f_N)$. -/
@[simp]
theorem projectiveDet_prodMap (fM : Module.End R M) (fN : Module.End R N) :
    projectiveDet (fM.prodMap fN) = projectiveDet fM * projectiveDet fN := by
  have hsplit : fM.prodMap fN =
      (fM.prodMap (id : Module.End R N)) ∘ₗ ((id : Module.End R M).prodMap fN) := by
    refine LinearMap.ext fun ⟨x, y⟩ ↦ ?_
    simp
  have hleft : projectiveDet (fM.prodMap (id : Module.End R N)) = projectiveDet fM := by
    have h₁ : fM.prodMap (id : Module.End R N) = 1 + (inl R M N ∘ₗ (fM - 1)) ∘ₗ fst R M N := by
      refine LinearMap.ext fun ⟨x, y⟩ ↦ ?_
      simp
    have h₂ : (1 : Module.End R M) + fst R M N ∘ₗ (inl R M N ∘ₗ (fM - 1)) = fM := by
      refine LinearMap.ext fun x ↦ ?_
      simp
    rw [h₁, projectiveDet_one_add_comp_comm, h₂]
  have hright : projectiveDet ((id : Module.End R M).prodMap fN) = projectiveDet fN := by
    have h₁ : (id : Module.End R M).prodMap fN = 1 + (inr R M N ∘ₗ (fN - 1)) ∘ₗ snd R M N := by
      refine LinearMap.ext fun ⟨x, y⟩ ↦ ?_
      simp
    have h₂ : (1 : Module.End R N) + snd R M N ∘ₗ (inr R M N ∘ₗ (fN - 1)) = fN := by
      refine LinearMap.ext fun y ↦ ?_
      simp
    rw [h₁, projectiveDet_one_add_comp_comm, h₂]
  rw [hsplit, projectiveDet_comp, hleft, hright]

/-- On the product of two finitely generated projective $R$-modules $M$ and $N$ (without assuming
freeness), $P_{f_M \times f_N}(X) = P_{f_M}(X) \cdot P_{f_N}(X)$. -/
@[simp]
theorem projectiveCharpolyRev_prodMap (fM : Module.End R M) (fN : Module.End R N) :
    projectiveCharpolyRev (fM.prodMap fN) =
      projectiveCharpolyRev fM * projectiveCharpolyRev fN := by
  obtain ⟨m, πM, σM, -, -, hM⟩ := Module.Finite.exists_comp_eq_id_of_projective R M
  obtain ⟨n, πN, σN, -, -, hN⟩ := Module.Finite.exists_comp_eq_id_of_projective R N
  let bM := Pi.basisFun R (Fin m)
  let bN := Pi.basisFun R (Fin n)
  have hMN : (πM.prodMap πN) ∘ₗ (σM.prodMap σN) = id := by
    refine LinearMap.ext fun ⟨x, y⟩ ↦ ?_
    simp [← comp_apply πM σM, ← comp_apply πN σN, hM, hN]
  have hcomp : (σM.prodMap σN) ∘ₗ (fM.prodMap fN) ∘ₗ (πM.prodMap πN) =
      (σM ∘ₗ fM ∘ₗ πM).prodMap (σN ∘ₗ fN ∘ₗ πN) :=
    LinearMap.ext fun _ ↦ rfl
  rw [projectiveCharpolyRev_eq_charpolyRev_toMatrix (bM.prod bN) _ _ hMN,
    projectiveCharpolyRev_eq_charpolyRev_toMatrix bM πM σM hM,
    projectiveCharpolyRev_eq_charpolyRev_toMatrix bN πN σN hN, hcomp,
    toMatrix_prodMap, Matrix.charpolyRev_fromBlocks_zero₁₂]

/-- The reversed characteristic polynomial of the zero endomorphism on a finite projective module is
$1$. -/
@[simp]
theorem projectiveCharpolyRev_zero :
    projectiveCharpolyRev (0 : Module.End R M) = 1 := by
  have h1 : (1 - (X : R[X]) • (0 : Module.End R M).baseChange R[X]) = 1 := by
    refine LinearMap.ext fun x ↦ ?_
    simp
  rw [projectiveCharpolyRev_def, h1, map_one]

end WeinsteinAronszajn

/-! ### Split extensions: idempotent biproduct equivalence and projective/free invariants -/

section SplitAddCommMonoid

variable {R M F : Type*} [Semiring R] [AddCommMonoid M] [Module R M]
  [AddCommMonoid F] [Module R F]

/-- Given $R$-linear maps $\pi : F \to M$ and $\sigma : M \to F$ with $\pi \circ \sigma =
\mathrm{id}_M$, the composite $e = \sigma \circ \pi \in \mathrm{End}_R(F)$ is idempotent. -/
theorem isIdempotentElem_comp_of_comp_eq_id {π : F →ₗ[R] M} {σ : M →ₗ[R] F}
    (h : π ∘ₗ σ = id) :
    IsIdempotentElem (σ ∘ₗ π : Module.End R F) := by
  rw [IsIdempotentElem, Module.End.mul_eq_comp, comp_assoc, ← comp_assoc π σ π, h, id_comp]

/-- When $\pi \circ \sigma = \mathrm{id}_M$, the image of $\sigma \circ \pi$ equals the image of
$\sigma$. -/
theorem range_comp_of_comp_eq_id {π : F →ₗ[R] M} {σ : M →ₗ[R] F}
    (h : π ∘ₗ σ = id) :
    range (σ ∘ₗ π) = range σ := by
  refine le_antisymm (range_comp_le_range π σ) ?_
  rintro _ ⟨m, rfl⟩
  exact ⟨σ m, by simp [← comp_apply π σ, h]⟩

/-- When $\pi \circ \sigma = \mathrm{id}_M$, the kernel of $\sigma \circ \pi$ equals the kernel of
$\pi$. -/
theorem ker_comp_of_comp_eq_id {π : F →ₗ[R] M} {σ : M →ₗ[R] F}
    (h : π ∘ₗ σ = id) :
    ker (σ ∘ₗ π) = ker π := by
  refine le_antisymm (fun y hy ↦ ?_) (ker_le_ker_comp π σ)
  rw [mem_ker, comp_apply] at hy
  rw [mem_ker]
  have hπ := congrArg π hy
  simpa [← comp_apply π σ, h] using hπ

end SplitAddCommMonoid

section SplitAddCommGroup

variable {R M F : Type*} [Semiring R] [AddCommGroup M] [Module R M]
  [AddCommGroup F] [Module R F]

/-- When $\pi \circ \sigma = \mathrm{id}_M$, the submodules $\mathrm{im}(\sigma)$ and $\ker(\pi)$
are complementary in $F$. -/
theorem isCompl_range_ker_of_comp_eq_id {π : F →ₗ[R] M} {σ : M →ₗ[R] F}
    (h : π ∘ₗ σ = id) :
    IsCompl (range σ) (ker π) := by
  have hx (m : M) : π (σ m) = m := congr($h m)
  refine ⟨disjoint_iff.mpr ?_, codisjoint_iff.mpr ?_⟩
  · ext y
    simp only [Submodule.mem_inf, mem_range, mem_ker, Submodule.mem_bot]
    refine ⟨?_, fun hy ↦ ⟨⟨0, hy ▸ map_zero σ⟩, hy ▸ map_zero π⟩⟩
    rintro ⟨⟨m, rfl⟩, hπ⟩
    rw [hx] at hπ
    rw [hπ, map_zero]
  · rw [Submodule.eq_top_iff']
    intro y
    refine Submodule.mem_sup.mpr ⟨σ (π y), ⟨π y, rfl⟩, y - σ (π y), ?_, add_sub_cancel _ _⟩
    rw [mem_ker, map_sub, hx, sub_self]

/-- Explicit $R$-linear direct-sum isomorphism $(M \times \ker(\pi)) \xrightarrow{\sim} F$
associated to a retraction $\pi : F \to M$ and section $\sigma : M \to F$ satisfying
$\pi \circ \sigma = \mathrm{id}_M$, sending $(m, z)$ to $\sigma(m) + z$ with inverse
$y \mapsto (\pi(y), y - \sigma(\pi(y)))$. -/
def splitProdKerEquiv (π : F →ₗ[R] M) (σ : M →ₗ[R] F) (h : π ∘ₗ σ = id) :
    (M × ker π) ≃ₗ[R] F where
  toFun p := σ p.1 + (p.2 : F)
  map_add' p q := by
    simp only [Prod.fst_add, map_add, Prod.snd_add, Submodule.coe_add]
    abel
  map_smul' r p := by
    simp [smul_add]
  invFun y :=
    (π y, ⟨y - σ (π y), by rw [mem_ker, map_sub, ← comp_apply π σ, h, id_apply, sub_self]⟩)
  left_inv p := by
    have hx (m : M) : π (σ m) = m := congr($h m)
    ext
    · simp [hx, mem_ker.mp p.2.2]
    · simp only [map_add, hx, mem_ker.mp p.2.2, add_zero]
      abel
  right_inv y := by
    dsimp only
    abel

/-- Explicit forward evaluation formula for `LinearMap.splitProdKerEquiv`. -/
theorem splitProdKerEquiv_def (π : F →ₗ[R] M) (σ : M →ₗ[R] F) (h : π ∘ₗ σ = id) :
    (splitProdKerEquiv π σ h : M × ker π → F) = fun p ↦ σ p.1 + (p.2 : F) := by
  rfl

/-- Pointwise evaluation of `splitProdKerEquiv π σ h` on $(m, z) \in M \times \ker(\pi)$. -/
@[simp, grind =]
theorem splitProdKerEquiv_apply (π : F →ₗ[R] M) (σ : M →ₗ[R] F) (h : π ∘ₗ σ = id)
    (p : M × ker π) :
    splitProdKerEquiv π σ h p = σ p.1 + (p.2 : F) := by
  rfl

/-- The first coordinate of `(splitProdKerEquiv π σ h).symm y` is $\pi(y)$. -/
@[simp, grind =]
theorem fst_splitProdKerEquiv_symm_apply (π : F →ₗ[R] M) (σ : M →ₗ[R] F) (h : π ∘ₗ σ = id)
    (y : F) :
    ((splitProdKerEquiv π σ h).symm y).1 = π y := by
  rfl

/-- The second coordinate of `(splitProdKerEquiv π σ h).symm y` coerces to
$y - \sigma(\pi(y)) \in F$. -/
@[simp, grind =]
theorem coe_snd_splitProdKerEquiv_symm_apply (π : F →ₗ[R] M) (σ : M →ₗ[R] F) (h : π ∘ₗ σ = id)
    (y : F) :
    (((splitProdKerEquiv π σ h).symm y).2 : F) = y - σ (π y) := by
  rfl

/-- `splitProdKerEquiv` intertwines $f \times \mathrm{id}_{\ker(\pi)}$ with
`LinearMap.splitEnd π σ h f`. -/
theorem splitEnd_comp_splitProdKerEquiv (π : F →ₗ[R] M) (σ : M →ₗ[R] F) (h : π ∘ₗ σ = id)
    (f : Module.End R M) :
    splitEnd π σ h f ∘ₗ (splitProdKerEquiv π σ h : (M × ker π) →ₗ[R] F) =
      (splitProdKerEquiv π σ h : (M × ker π) →ₗ[R] F) ∘ₗ f.prodMap id := by
  have hx (m : M) : π (σ m) = m := congr($h m)
  refine LinearMap.ext fun ⟨m, z⟩ ↦ ?_
  simp only [comp_apply, LinearEquiv.coe_coe, splitProdKerEquiv_apply, splitEnd_apply,
    LinearMap.add_apply,
    LinearMap.sub_apply, _root_.one_apply_eq_self, map_add, hx, mem_ker.mp z.2, map_zero,
    prodMap_apply, id_apply]
  abel

/-- `splitProdKerEquiv` intertwines $f \times 0_{\ker(\pi)}$ with $\sigma \circ f \circ \pi$. -/
theorem comp_splitProdKerEquiv_eq_prodMap_zero (π : F →ₗ[R] M) (σ : M →ₗ[R] F)
    (h : π ∘ₗ σ = id) (f : Module.End R M) :
    (σ ∘ₗ f ∘ₗ π) ∘ₗ (splitProdKerEquiv π σ h : (M × ker π) →ₗ[R] F) =
      (splitProdKerEquiv π σ h : (M × ker π) →ₗ[R] F) ∘ₗ f.prodMap (0 : Module.End R (ker π)) := by
  have hx (m : M) : π (σ m) = m := congr($h m)
  refine LinearMap.ext fun ⟨m, z⟩ ↦ ?_
  simp [hx, mem_ker.mp z.2]

/-- Over any semiring $R$, conjugating $f \times \mathrm{id}_{\ker(\pi)}$ by `splitProdKerEquiv`
via composition yields `splitEnd π σ h f`. -/
theorem splitProdKerEquiv_comp_prodMap_id_comp_symm (π : F →ₗ[R] M) (σ : M →ₗ[R] F)
    (h : π ∘ₗ σ = id) (f : Module.End R M) :
    (splitProdKerEquiv π σ h : (M × ker π) →ₗ[R] F) ∘ₗ f.prodMap id ∘ₗ
        ((splitProdKerEquiv π σ h).symm : F →ₗ[R] M × ker π) =
      splitEnd π σ h f := by
  rw [← comp_assoc, ← splitEnd_comp_splitProdKerEquiv, comp_assoc, LinearEquiv.comp_symm, comp_id]

/-- Over any semiring $R$, conjugating $f \times 0_{\ker(\pi)}$ by `splitProdKerEquiv` via
composition yields $\sigma \circ f \circ \pi$. -/
theorem splitProdKerEquiv_comp_prodMap_zero_comp_symm (π : F →ₗ[R] M) (σ : M →ₗ[R] F)
    (h : π ∘ₗ σ = id) (f : Module.End R M) :
    (splitProdKerEquiv π σ h : (M × ker π) →ₗ[R] F) ∘ₗ
        f.prodMap (0 : Module.End R (ker π)) ∘ₗ
        ((splitProdKerEquiv π σ h).symm : F →ₗ[R] M × ker π) =
      σ ∘ₗ f ∘ₗ π := by
  rw [← comp_assoc, ← comp_splitProdKerEquiv_eq_prodMap_zero, comp_assoc, LinearEquiv.comp_symm,
    comp_id]

/-- If $\pi \circ \sigma = \mathrm{id}_M$ and $F$ is finitely generated over $R$, then $\ker(\pi)$
is finitely generated over $R$. -/
theorem finite_ker_of_comp_eq_id {π : F →ₗ[R] M} {σ : M →ₗ[R] F} (h : π ∘ₗ σ = id)
    [Module.Finite R F] :
    Module.Finite R (ker π) :=
  Module.Finite.of_surjective
    (snd R M (ker π) ∘ₗ (splitProdKerEquiv π σ h).symm.toLinearMap)
    ((Prod.snd_surjective (α := M)).comp (splitProdKerEquiv π σ h).symm.surjective)

/-- If $\pi \circ \sigma = \mathrm{id}_M$ and $F$ is projective over $R$, then $\ker(\pi)$ is
projective over $R$. -/
theorem projective_ker_of_comp_eq_id {π : F →ₗ[R] M} {σ : M →ₗ[R] F} (h : π ∘ₗ σ = id)
    [Module.Projective R F] :
    Module.Projective R (ker π) := by
  refine Module.Projective.of_split
    ((splitProdKerEquiv π σ h).toLinearMap ∘ₗ inr R M (ker π))
    (snd R M (ker π) ∘ₗ (splitProdKerEquiv π σ h).symm.toLinearMap) ?_
  refine LinearMap.ext fun z ↦ ?_
  apply Subtype.ext
  simp [mem_ker.mp z.2]

end SplitAddCommGroup

section SplitConjCommSemiring

variable {R M F : Type*} [CommSemiring R] [AddCommGroup M] [Module R M]
  [AddCommGroup F] [Module R F]

/-- Conjugating $f \times \mathrm{id}_{\ker(\pi)}$ along `splitProdKerEquiv` via `LinearEquiv.conj`
yields `splitEnd π σ h f`. -/
@[simp]
theorem splitProdKerEquiv_conj_prodMap_id (π : F →ₗ[R] M) (σ : M →ₗ[R] F) (h : π ∘ₗ σ = id)
    (f : Module.End R M) :
    (splitProdKerEquiv π σ h).conj (f.prodMap id) = splitEnd π σ h f := by
  rw [LinearEquiv.conj_apply, comp_assoc, splitProdKerEquiv_comp_prodMap_id_comp_symm]

/-- Conjugating $f \times 0_{\ker(\pi)}$ along `splitProdKerEquiv` via `LinearEquiv.conj` yields
$\sigma \circ f \circ \pi$. -/
@[simp]
theorem splitProdKerEquiv_conj_prodMap_zero (π : F →ₗ[R] M) (σ : M →ₗ[R] F) (h : π ∘ₗ σ = id)
    (f : Module.End R M) :
    (splitProdKerEquiv π σ h).conj (f.prodMap (0 : Module.End R (ker π))) = σ ∘ₗ f ∘ₗ π := by
  rw [LinearEquiv.conj_apply, comp_assoc, splitProdKerEquiv_comp_prodMap_zero_comp_symm]

end SplitConjCommSemiring

section SplitProjectiveTraceSemiring

variable {R M F : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M] [Module.Finite R M]
  [Module.Projective R M] [AddCommMonoid F] [Module R F] [Module.Finite R F]
  [Module.Projective R F]

/-- When $\pi \circ \sigma = \mathrm{id}_M$ between finite projective $R$-modules,
$\mathrm{tr}^{\mathrm{proj}}_F(\sigma \circ f \circ \pi) = \mathrm{tr}^{\mathrm{proj}}_M(f)$. -/
theorem projectiveTrace_comp_of_comp_eq_id {π : F →ₗ[R] M} {σ : M →ₗ[R] F}
    (h : π ∘ₗ σ = id) (f : Module.End R M) :
    projectiveTrace R F (σ ∘ₗ f ∘ₗ π) = projectiveTrace R M f := by
  rw [projectiveTrace_cyclic (f ∘ₗ π) σ, comp_assoc, h, comp_id]

end SplitProjectiveTraceSemiring

section SplitProjectiveCommRing

variable {R M F : Type*} [CommRing R] [AddCommGroup M] [Module R M] [Module.Finite R M]
  [Module.Projective R M] [AddCommGroup F] [Module R F] [Module.Finite R F]
  [Module.Projective R F]

/-- The projective trace of `splitEnd π σ h f` decomposes into $\mathrm{tr}^{\mathrm{proj}}_M(f)$
plus the trace of the complementary idempotent $\mathrm{id}_F - \sigma \circ \pi$. -/
theorem projectiveTrace_splitEnd {π : F →ₗ[R] M} {σ : M →ₗ[R] F}
    (h : π ∘ₗ σ = id) (f : Module.End R M) :
    projectiveTrace R F (splitEnd π σ h f) =
      projectiveTrace R M f + projectiveTrace R F (1 - σ ∘ₗ π) := by
  rw [splitEnd_apply, map_add, projectiveTrace_comp_of_comp_eq_id h]

/-- Extending an endomorphism by the identity along a retraction $\pi \circ \sigma = \mathrm{id}_M$
between finite projective modules preserves `projectiveDet`. -/
@[simp]
theorem projectiveDet_splitEnd {π : F →ₗ[R] M} {σ : M →ₗ[R] F}
    (h : π ∘ₗ σ = id) (f : Module.End R M) :
    projectiveDet (splitEnd π σ h f) = projectiveDet f := by
  rw [splitEnd_eq_one_add, projectiveDet_one_add_comp_comm ((f - 1) ∘ₗ π) σ,
    comp_assoc, h, comp_id, add_sub_cancel]

/-- Extending an endomorphism by $0$ on $\ker(\pi)$ along $\pi \circ \sigma = \mathrm{id}_M$
preserves `projectiveCharpolyRev`: $P_{\sigma \circ f \circ \pi}(X) = P_f(X)$. -/
@[simp]
theorem projectiveCharpolyRev_comp_of_comp_eq_id {π : F →ₗ[R] M} {σ : M →ₗ[R] F}
    (h : π ∘ₗ σ = id) (f : Module.End R M) :
    projectiveCharpolyRev (σ ∘ₗ f ∘ₗ π) = projectiveCharpolyRev f := by
  rw [projectiveCharpolyRev_comp_comm (f ∘ₗ π) σ, comp_assoc, h, comp_id]

/-- For a split extension `splitEnd π σ h f` between finite projective $R$-modules,
$P_{\mathrm{ext}_{\pi, \sigma}(f)}(X) = P_f(X) \cdot P_{\mathrm{id}_F - \sigma \circ \pi}(X)$. -/
theorem projectiveCharpolyRev_splitEnd {π : F →ₗ[R] M} {σ : M →ₗ[R] F}
    (h : π ∘ₗ σ = id) (f : Module.End R M) :
    projectiveCharpolyRev (splitEnd π σ h f) =
      projectiveCharpolyRev f * projectiveCharpolyRev (1 - σ ∘ₗ π) := by
  have : Module.Finite R (ker π) := finite_ker_of_comp_eq_id h
  have : Module.Projective R (ker π) := projective_ker_of_comp_eq_id h
  let e := splitProdKerEquiv π σ h
  have hconj (g : Module.End R M) :
      projectiveCharpolyRev (splitEnd π σ h g) =
        projectiveCharpolyRev (g.prodMap (id : Module.End R (ker π))) := by
    have hmap := projectiveCharpolyRev_eq_map_of_comp_eq (θ := RingHom.id R) (θ' := RingHom.id R) e
      (f := g.prodMap (id : Module.End R (ker π))) (g := splitEnd π σ h g)
      (fun p ↦ DFunLike.congr_fun (splitEnd_comp_splitProdKerEquiv π σ h g) p)
    simpa using hmap
  have hzero : splitEnd π σ h 0 = 1 - σ ∘ₗ π := by
    rw [splitEnd_apply, zero_comp, comp_zero, zero_add]
  rw [hconj f, ← hzero, hconj 0, projectiveCharpolyRev_prodMap, projectiveCharpolyRev_prodMap,
    projectiveCharpolyRev_zero, one_mul]

end SplitProjectiveCommRing

section SplitFreeCharpoly

variable {R M F : Type*} [CommRing R] [AddCommGroup M] [Module R M] [Module.Finite R M]
  [Module.Free R M] [AddCommGroup F] [Module R F] [Module.Finite R F] [Module.Free R F]

/-- When $M$, $F$, and $\ker(\pi)$ are finite free $R$-modules and $\pi \circ \sigma =
\mathrm{id}_M$, $\chi_{\mathrm{ext}_{\pi, \sigma}(f)}(X) = \chi_f(X) \cdot (X -
1)^{\mathrm{rank}_R(\ker(\pi))}$. -/
theorem charpoly_splitEnd {π : F →ₗ[R] M} {σ : M →ₗ[R] F} (h : π ∘ₗ σ = id)
    [Module.Finite R (ker π)] [Module.Free R (ker π)] (f : Module.End R M) :
    (splitEnd π σ h f).charpoly =
      f.charpoly * (X - 1) ^ Module.finrank R (ker π) := by
  nontriviality R
  rw [← splitProdKerEquiv_conj_prodMap_id π σ h f, LinearEquiv.charpoly_conj, charpoly_prodMap,
    ← Module.End.one_eq_id, charpoly_one]

/-- When $M$, $F$, and $\ker(\pi)$ are finite free $R$-modules and $\pi \circ \sigma =
\mathrm{id}_M$, $\chi_{\sigma \circ f \circ \pi}(X) = \chi_f(X) \cdot
X^{\mathrm{rank}_R(\ker(\pi))}$. -/
theorem charpoly_comp_of_comp_eq_id {π : F →ₗ[R] M} {σ : M →ₗ[R] F} (h : π ∘ₗ σ = id)
    [Module.Finite R (ker π)] [Module.Free R (ker π)] (f : Module.End R M) :
    (σ ∘ₗ f ∘ₗ π).charpoly =
      f.charpoly * X ^ Module.finrank R (ker π) := by
  nontriviality R
  rw [← splitProdKerEquiv_conj_prodMap_zero π σ h f, LinearEquiv.charpoly_conj, charpoly_prodMap,
    charpoly_zero]

end SplitFreeCharpoly

/-! ### Determinants and characteristic polynomials of rank-one endomorphisms -/

section RankOneProjective

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

private lemma toSpanSingleton_comp_eq_smulRight (φ : M →ₗ[R] R) (v : M) :
    toSpanSingleton R M v ∘ₗ φ = φ.smulRight v := by
  ext x
  rfl

private lemma comp_toSpanSingleton_eq_smul_id (φ : M →ₗ[R] R) (v : M) :
    φ ∘ₗ toSpanSingleton R M v = φ v • (id : Module.End R R) := by
  refine LinearMap.ext fun r ↦ ?_
  simp [toSpanSingleton_apply, mul_comm]

variable [Module.Finite R M] [Module.Projective R M]

/-- On any finitely generated projective $R$-module $M$, $\det^{\mathrm{proj}}(\mathrm{id}_M -
\varphi \otimes v) = 1 - \varphi(v)$. -/
@[simp]
theorem projectiveDet_one_sub_smulRight (φ : M →ₗ[R] R) (v : M) :
    projectiveDet (1 - φ.smulRight v) = 1 - φ v := by
  nontriviality R
  have h1 : (1 - φ v • (id : Module.End R R)) = (1 - φ v) • (id : Module.End R R) := by
    refine LinearMap.ext fun r ↦ ?_
    simp [sub_mul]
  rw [← toSpanSingleton_comp_eq_smulRight, projectiveDet_one_sub_comp_comm,
    comp_toSpanSingleton_eq_smul_id, projectiveDet_eq_det, h1, det_smul, det_id,
    Module.finrank_self, pow_one, mul_one]

/-- On any finitely generated projective $R$-module $M$, $\det^{\mathrm{proj}}(\mathrm{id}_M +
\varphi \otimes v) = 1 + \varphi(v)$. -/
@[simp]
theorem projectiveDet_one_add_smulRight (φ : M →ₗ[R] R) (v : M) :
    projectiveDet (1 + φ.smulRight v) = 1 + φ v := by
  have hmap : (1 + φ.smulRight v : Module.End R M) = 1 - (-φ).smulRight v := by
    refine LinearMap.ext fun x ↦ ?_
    simp [sub_eq_add_neg]
  rw [hmap, projectiveDet_one_sub_smulRight]
  simp [sub_eq_add_neg]

/-- On any finitely generated projective $R$-module $M$, the reversed characteristic polynomial of
$\varphi \otimes v$ is $P_{\varphi \otimes v}(X) = 1 - \varphi(v) X$. -/
@[simp]
theorem projectiveCharpolyRev_smulRight (φ : M →ₗ[R] R) (v : M) :
    projectiveCharpolyRev (φ.smulRight v) = 1 - C (φ v) * X := by
  rw [← toSpanSingleton_comp_eq_smulRight, projectiveCharpolyRev_comp_comm,
    comp_toSpanSingleton_eq_smul_id,
    projectiveCharpolyRev_eq_charpolyRev (Basis.singleton Unit R)]
  have hdiag : toMatrix (Basis.singleton Unit R) (Basis.singleton Unit R)
      (φ v • (id : Module.End R R)) = Matrix.diagonal fun _ : Unit ↦ φ v := by
    ext ⟨⟩ ⟨⟩
    simp
  rw [hdiag, Matrix.charpolyRev_diagonal]
  simp

end RankOneProjective

section RankOneFree

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M] [Module.Finite R M]
  [Module.Free R M]

/-- On a finite free $R$-module $M$, $\det(\mathrm{id}_M - \varphi \otimes v) = 1 - \varphi(v)$. -/
@[simp]
theorem det_one_sub_smulRight (φ : M →ₗ[R] R) (v : M) :
    LinearMap.det (1 - φ.smulRight v) = 1 - φ v := by
  rw [← projectiveDet_eq_det, projectiveDet_one_sub_smulRight]

/-- On a finite free $R$-module $M$, $\det(\mathrm{id}_M + \varphi \otimes v) = 1 + \varphi(v)$. -/
@[simp]
theorem det_one_add_smulRight (φ : M →ₗ[R] R) (v : M) :
    LinearMap.det (1 + φ.smulRight v) = 1 + φ v := by
  rw [← projectiveDet_eq_det, projectiveDet_one_add_smulRight]

/-- On a finite free $R$-module $M$ of positive rank $\mathrm{rank}_R M \ge 1$, the characteristic
polynomial of $\varphi \otimes v$ is $X^{\mathrm{rank}_R M - 1}(X - \varphi(v))$. -/
theorem charpoly_smulRight (hd : 1 ≤ Module.finrank R M) (φ : M →ₗ[R] R) (v : M) :
    (φ.smulRight v).charpoly = X ^ (Module.finrank R M - 1) * (X - C (φ v)) := by
  nontriviality R
  have hrect := X_pow_finrank_mul_charpoly_comp_comm φ (toSpanSingleton R M v)
  rw [toSpanSingleton_comp_eq_smulRight, comp_toSpanSingleton_eq_smul_id, Module.finrank_self]
    at hrect
  have hR : (φ v • (id : Module.End R R)).charpoly = X - C (φ v) := by
    rw [← charpoly_toMatrix _ (Basis.singleton Unit R)]
    have hmat : toMatrix (Basis.singleton Unit R) (Basis.singleton Unit R)
        (φ v • (id : Module.End R R)) = Matrix.diagonal fun _ : Unit ↦ φ v := by
      ext ⟨⟩ ⟨⟩
      simp
    rw [hmat, Matrix.charpoly_diagonal]
    simp
  rw [hR] at hrect
  have hpow : (X : R[X]) ^ Module.finrank R M = X ^ 1 * X ^ (Module.finrank R M - 1) := by
    rw [← pow_add, Nat.add_sub_of_le hd]
  rw [hpow, mul_assoc] at hrect
  exact (isRegular_X_pow 1).left.eq_iff.mp hrect

/-- On a finite free $R$-module $M$ of rank $\mathrm{rank}_R M \ge 2$, every rank-one endomorphism
$\varphi \otimes v$ has determinant $0$. -/
theorem det_smulRight_eq_zero (hd : 2 ≤ Module.finrank R M) (φ : M →ₗ[R] R) (v : M) :
    LinearMap.det (φ.smulRight v) = 0 := by
  have hc := coeff_projectiveCharpolyRev_finrank (φ.smulRight v)
  rw [projectiveCharpolyRev_smulRight] at hc
  have hd0 : Module.finrank R M ≠ 0 := by omega
  have hd1 : Module.finrank R M ≠ 1 := by omega
  have hzero : (1 - C (φ v) * X : R[X]).coeff (Module.finrank R M) = 0 := by
    rw [coeff_sub, coeff_one, ite_eq_right hd0, coeff_C_mul, coeff_X, ite_eq_right hd1.symm,
      mul_zero, sub_zero]
  rw [hzero] at hc
  have hunit : IsUnit ((-1 : R) ^ Module.finrank R M) := isUnit_neg_one.pow _
  exact (hunit.mul_right_eq_zero).mp hc.symm

end RankOneFree

/-! ### Non-free projective module witness on $\mathbb{Q} \times \mathbb{Q}$ -/

section NonFreeRatProd

/-- The principal ideal generated by the idempotent $(1, 0) \in \mathbb{Q} \times \mathbb{Q}$ is a
direct summand of $\mathbb{Q} \times \mathbb{Q}$, hence projective. -/
scoped instance instModuleProjectiveSpanOneZeroRatProd :
    Module.Projective (ℚ × ℚ) (Ideal.span {((1 : ℚ), (0 : ℚ))}) :=
  IsIdempotentElem.projective_span_singleton (e := ((1 : ℚ), (0 : ℚ))) (by simp [IsIdempotentElem])

/-- The finite projective $(\mathbb{Q} \times \mathbb{Q})$-module
$\mathrm{Ideal.span}\{(1, 0)\}$ is not free over $\mathbb{Q} \times \mathbb{Q}$. -/
theorem not_free_span_one_zero_ratProd :
    ¬ Module.Free (ℚ × ℚ) (Ideal.span {((1 : ℚ), (0 : ℚ))}) :=
  IsIdempotentElem.not_free_span_singleton (e := ((1 : ℚ), (0 : ℚ)))
    (by simp [IsIdempotentElem]) (by simp) (by simp)

/-- On the non-free projective $(\mathbb{Q} \times \mathbb{Q})$-module $M = (\mathbb{Q} \times
\mathbb{Q}) \cdot (1, 0)$, the identity endomorphism has projective trace $(1, 0)$. -/
theorem projectiveTrace_id_span_one_zero_ratProd :
    projectiveTrace (ℚ × ℚ) (Ideal.span {((1 : ℚ), (0 : ℚ))}) id = ((1 : ℚ), (0 : ℚ)) := by
  have hsplit :
      toSpanSingleton (ℚ × ℚ) (Ideal.span {((1 : ℚ), (0 : ℚ))})
          (TauCeti.spanSingletonGenerator ((1 : ℚ), (0 : ℚ))) ∘ₗ
        (Ideal.span {((1 : ℚ), (0 : ℚ))}).subtype = id :=
    LinearMap.ext
      (TauCeti.smul_spanSingletonGenerator (e := ((1 : ℚ), (0 : ℚ))) (by simp [IsIdempotentElem]))
  rw [← hsplit, projectiveTrace_cyclic, projectiveTrace_self_apply]
  simp

/-- On $M = (\mathbb{Q} \times \mathbb{Q}) \cdot (1, 0)$, the identity endomorphism has projective
determinant $1$. -/
theorem projectiveDet_id_span_one_zero_ratProd :
    projectiveDet (id : Module.End (ℚ × ℚ) (Ideal.span {((1 : ℚ), (0 : ℚ))})) = 1 :=
  projectiveDet_id

/-- On $M = (\mathbb{Q} \times \mathbb{Q}) \cdot (1, 0)$, the reversed characteristic polynomial of
the identity endomorphism is $1 - (1, 0) X \in (\mathbb{Q} \times \mathbb{Q})[X]$. -/
theorem projectiveCharpolyRev_id_span_one_zero_ratProd :
    projectiveCharpolyRev (id : Module.End (ℚ × ℚ) (Ideal.span {((1 : ℚ), (0 : ℚ))})) =
      1 - C ((1 : ℚ), (0 : ℚ)) * X := by
  have hsplit :
      toSpanSingleton (ℚ × ℚ) (Ideal.span {((1 : ℚ), (0 : ℚ))})
          (TauCeti.spanSingletonGenerator ((1 : ℚ), (0 : ℚ))) ∘ₗ
        (Ideal.span {((1 : ℚ), (0 : ℚ))}).subtype = id :=
    LinearMap.ext
      (TauCeti.smul_spanSingletonGenerator (e := ((1 : ℚ), (0 : ℚ))) (by simp [IsIdempotentElem]))
  have hcomm :
      (Ideal.span {((1 : ℚ), (0 : ℚ))}).subtype ∘ₗ
        toSpanSingleton (ℚ × ℚ) (Ideal.span {((1 : ℚ), (0 : ℚ))})
          (TauCeti.spanSingletonGenerator ((1 : ℚ), (0 : ℚ))) =
        (id : (ℚ × ℚ) →ₗ[ℚ × ℚ] (ℚ × ℚ)).smulRight ((1 : ℚ), (0 : ℚ)) := by
    refine LinearMap.ext fun x ↦ ?_
    ext <;> simp
  rw [← hsplit, projectiveCharpolyRev_comp_comm, hcomm, projectiveCharpolyRev_smulRight, id_apply]

/-- On $M = (\mathbb{Q} \times \mathbb{Q}) \cdot (1, 0)$, the reversed characteristic polynomial
$P_{\mathrm{id}_M}(X) = 1 - (1, 0) X$ is not monic. -/
theorem not_monic_projectiveCharpolyRev_id_span_one_zero_ratProd :
    ¬ (projectiveCharpolyRev
      (id : Module.End (ℚ × ℚ) (Ideal.span {((1 : ℚ), (0 : ℚ))}))).Monic := by
  rw [projectiveCharpolyRev_id_span_one_zero_ratProd]
  set p : (ℚ × ℚ)[X] := 1 - C ((1 : ℚ), (0 : ℚ)) * X
  intro hmonic
  have hdeg : p.natDegree ≤ 1 := by
    refine natDegree_le_iff_coeff_eq_zero.mpr fun n hn ↦ ?_
    have hn0 : n ≠ 0 := by omega
    have hn1 : 1 ≠ n := by omega
    simp [p, coeff_one, hn0, coeff_X, hn1]
  have hc1 : p.coeff 1 = ((-1 : ℚ), (0 : ℚ)) := by
    ext <;> simp [p, coeff_one]
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hdeg with hd0 | hd1
  · have hz : p.coeff 1 = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
    rw [hc1] at hz
    exact absurd (congrArg Prod.fst hz) (by norm_num)
  · have hl : p.leadingCoeff = 1 := hmonic.leadingCoeff
    rw [leadingCoeff, hd1, hc1] at hl
    exact absurd (congrArg Prod.snd hl) zero_ne_one

end NonFreeRatProd

end LinearMap
