module

public import Mathlib.Algebra.Ring.Idempotent
public import Mathlib.LinearAlgebra.GeneralLinearGroup.Basic
public import Mathlib.LinearAlgebra.Prod
public import Mathlib.RingTheory.Nilpotent.Defs
import Mathlib.Tactic.Abel

/-!
# Rank-One Endomorphisms and Perturbations of the Identity

For a left module $M$ over a semiring or associative ring $R$, a linear functional
$\varphi : M \to_R R$, and a vector $v \in M$, Mathlib's `LinearMap.smulRight φ v` represents the
coordinate-free rank-one operator $\varphi \otimes v : x \mapsto \varphi(x) \cdot v$ with scalar
self-pairing $\varphi(v) \in R$. This module develops the two-sided composition, positive power,
submodule, nilpotency, idempotency, and Sherman–Morrison–Woodbury perturbation calculus of
`LinearMap.smulRight` without finiteness or basis assumptions.

## Main declarations

- `LinearMap.comp_smulRight`, `LinearMap.smulRight_comp`, `Module.End.smulRight_mul_smulRight`,
  `Module.End.smulRight_mul_smulRight_eq_smul`: two-sided composition absorption and rank-one
  product identities over semirings and commutative semirings.
- `Module.End.smulRight_pow_succ`, `Module.End.smulRight_pow_succ_apply`,
  `Module.End.smulRight_pow_succ_eq_smul`, `Module.End.smulRight_sq`: positive power law and
  universal quadratic identity $(\varphi \otimes v)^2 = \varphi(v) \cdot (\varphi \otimes v)$.
- `LinearMap.range_smulRight_le`, `LinearMap.range_smulRight_of_surjective`,
  `LinearMap.range_smulRight_of_apply_eq_one`, `LinearMap.ker_le_ker_smulRight`,
  `LinearMap.ker_smulRight_of_smul_eq_zero`: image and kernel bounds and sharp equalities.
- `Module.End.smulRight_pow_succ_eq_zero_of_pow_eq_zero`,
  `Module.End.isNilpotent_smulRight_of_isNilpotent`, `Module.End.isNilpotent_smulRight_iff`,
  `Module.End.isIdempotentElem_smulRight_of_apply_eq_one`,
  `Module.End.isIdempotentElem_smulRight_iff`: nilpotency and idempotency characterizations reduced
  to the scalar self-pairing $\varphi(v)$.
- `Module.End.one_sub_smulRight_mul_one_sub_smulRight`, `Module.End.commute_one_sub_smulRight`,
  `Module.End.one_sub_smulRight_sq`, `Module.End.one_sub_smulRight_mul_one_add`,
  `Module.End.one_add_mul_one_sub_smulRight`, `LinearMap.GeneralLinearGroup.oneSubSmulRight`,
  `Module.End.one_sub_smulRight_sq_eq_one`, `Module.End.isUnit_one_sub_smulRight_iff`,
  `Module.End.isUnit_one_add_smulRight_iff`: Sherman–Morrison–Woodbury product, commutation,
  quadratic, explicit inverse, general-linear unit, involution, and sharp invertibility equivalence
  for rank-one perturbations of the identity, together with concrete witnesses on $\mathbb{Z}^2$.
-/

public section

/-! ### Bimodule absorption, range, and kernel of rank-one linear maps -/

namespace LinearMap

section Semiring

variable {R M₁ M N : Type*} [Semiring R] [AddCommMonoid M₁] [Module R M₁]
  [AddCommMonoid M] [Module R M] [AddCommMonoid N] [Module R N]

/-- Post-composing a rank-one map $\varphi \otimes v$ with an $R$-linear map $f : M \to N$ absorbs
$f$ into the vector slot: $f \circ (\varphi \otimes v) = \varphi \otimes f(v)$. -/
@[simp, grind =]
theorem comp_smulRight (f : M →ₗ[R] N) (φ : M₁ →ₗ[R] R) (v : M) :
    f ∘ₗ φ.smulRight v = φ.smulRight (f v) := by
  ext x
  simp

/-- Pre-composing a scalar-multiplication map $\varphi \otimes v$ with an $R$-linear map
$g : N \to M$ absorbs $g$ into the functional slot:
$(\varphi \otimes v) \circ g = (\varphi \circ g) \otimes v$. -/
@[simp, grind =]
theorem smulRight_comp {S : Type*} [Semiring S] [Module R S] [Module S M₁] [IsScalarTower R S M₁]
    (φ : M →ₗ[R] S) (v : M₁) (g : N →ₗ[R] M) :
    φ.smulRight v ∘ₗ g = (φ ∘ₗ g).smulRight v := by
  ext y
  rfl

/-- The image of a rank-one $R$-linear map $\varphi \otimes v$ is contained in the cyclic submodule
$R \cdot v$. -/
theorem range_smulRight_le (φ : M →ₗ[R] R) (v : N) :
    LinearMap.range (φ.smulRight v) ≤ R ∙ v := by
  rintro _ ⟨x, rfl⟩
  exact Submodule.mem_span_singleton.mpr ⟨φ x, rfl⟩

/-- When $\varphi : M \to R$ is surjective, the image of $\varphi \otimes v$ equals the cyclic
submodule $R \cdot v$. -/
theorem range_smulRight_of_surjective {φ : M →ₗ[R] R} {v : N} (hφ : Function.Surjective φ) :
    LinearMap.range (φ.smulRight v) = R ∙ v := by
  refine le_antisymm (range_smulRight_le φ v) ?_
  rw [Submodule.span_singleton_le_iff_mem]
  obtain ⟨u, hu⟩ := hφ 1
  exact ⟨u, by simp [smulRight_apply, hu]⟩

/-- If $\varphi(u) = 1$ for some $u \in M$, then $\varphi$ is surjective onto $R$ and the image of
$\varphi \otimes v$ equals $R \cdot v$. -/
theorem range_smulRight_of_apply_eq_one {φ : M →ₗ[R] R} {u : M} {v : N} (hu : φ u = 1) :
    LinearMap.range (φ.smulRight v) = R ∙ v :=
  range_smulRight_of_surjective fun r ↦ ⟨r • u, by rw [map_smul, hu, smul_eq_mul, mul_one]⟩

/-- The kernel of $\varphi : M \to R$ is always contained in the kernel of $\varphi \otimes v$. -/
theorem ker_le_ker_smulRight (φ : M →ₗ[R] R) (v : N) :
    LinearMap.ker φ ≤ LinearMap.ker (φ.smulRight v) := by
  intro x hx
  rw [mem_ker] at hx ⊢
  rw [smulRight_apply, hx, zero_smul]

/-- If $v \in N$ has trivial scalar annihilator ($r \cdot v = 0 \implies r = 0$ for all $r \in R$),
then $\ker(\varphi \otimes v) = \ker(\varphi)$. -/
theorem ker_smulRight_of_smul_eq_zero {φ : M →ₗ[R] R} {v : N}
    (hv : ∀ r : R, r • v = 0 → r = 0) :
    LinearMap.ker (φ.smulRight v) = LinearMap.ker φ := by
  refine le_antisymm (fun x hx ↦ ?_) (ker_le_ker_smulRight φ v)
  rw [mem_ker] at hx ⊢
  exact hv (φ x) hx

end Semiring

end LinearMap

/-! ### Multiplication, powers, nilpotency, and idempotency in `Module.End` -/

namespace Module.End

section Semiring

variable {R M : Type*} [Semiring R] [AddCommMonoid M] [Module R M]

/-- The product of two rank-one endomorphisms in $\mathrm{End}_R(M)$ satisfies
$(\varphi_1 \otimes v_1) \cdot (\varphi_2 \otimes v_2) = \varphi_2 \otimes (\varphi_1(v_2) \cdot
v_1)$. -/
@[simp, grind =]
theorem smulRight_mul_smulRight (φ₁ φ₂ : M →ₗ[R] R) (v₁ v₂ : M) :
    (φ₁.smulRight v₁ : Module.End R M) * φ₂.smulRight v₂ = φ₂.smulRight (φ₁ v₂ • v₁) := by
  rw [mul_eq_comp, LinearMap.comp_smulRight, LinearMap.smulRight_apply]

/-- Positive powers of a rank-one endomorphism over any semiring $R$ satisfy
$(\varphi \otimes v)^{n+1} = \varphi \otimes (\varphi(v)^n \cdot v)$. -/
theorem smulRight_pow_succ (φ : M →ₗ[R] R) (v : M) (n : ℕ) :
    (φ.smulRight v : Module.End R M) ^ (n + 1) = φ.smulRight ((φ v ^ n) • v) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ' _ (n + 1), ih, smulRight_mul_smulRight, map_smul, smul_eq_mul, ← pow_succ]

/-- Pointwise evaluation of positive powers of a rank-one endomorphism over any semiring $R$:
$(\varphi \otimes v)^{n+1}(x) = (\varphi(x) \, \varphi(v)^n) \cdot v$. -/
theorem smulRight_pow_succ_apply (φ : M →ₗ[R] R) (v : M) (n : ℕ) (x : M) :
    ((φ.smulRight v : Module.End R M) ^ (n + 1)) x = (φ x * φ v ^ n) • v := by
  rw [smulRight_pow_succ, LinearMap.smulRight_apply, mul_smul]

/-- If $\varphi(v)^n = 0$ in $R$, then $(\varphi \otimes v)^{n+1} = 0$ in $\mathrm{End}_R(M)$. -/
theorem smulRight_pow_succ_eq_zero_of_pow_eq_zero {φ : M →ₗ[R] R} {v : M} {n : ℕ}
    (h : φ v ^ n = 0) :
    (φ.smulRight v : Module.End R M) ^ (n + 1) = 0 := by
  rw [smulRight_pow_succ, h, zero_smul, LinearMap.smulRight_zero]

/-- If the scalar self-pairing $\varphi(v)$ is nilpotent in $R$, then $\varphi \otimes v$ is
nilpotent in $\mathrm{End}_R(M)$. -/
theorem isNilpotent_smulRight_of_isNilpotent {φ : M →ₗ[R] R} {v : M}
    (h : IsNilpotent (φ v)) :
    IsNilpotent (φ.smulRight v : Module.End R M) := by
  obtain ⟨n, hn⟩ := h
  exact ⟨n + 1, smulRight_pow_succ_eq_zero_of_pow_eq_zero hn⟩

/-- If $\varphi(u) = 1$ for some $u \in M$ and $r \cdot v = 0 \implies r = 0$ for all $r \in R$,
then $\varphi \otimes v$ is nilpotent in $\mathrm{End}_R(M)$ if and only if $\varphi(v)$ is
nilpotent in $R$. -/
theorem isNilpotent_smulRight_iff {φ : M →ₗ[R] R} {u v : M}
    (hu : φ u = 1) (hv : ∀ r : R, r • v = 0 → r = 0) :
    IsNilpotent (φ.smulRight v : Module.End R M) ↔ IsNilpotent (φ v) := by
  refine ⟨fun ⟨m, hm⟩ ↦ ⟨m, ?_⟩, isNilpotent_smulRight_of_isNilpotent⟩
  have hm1 : (φ.smulRight v : Module.End R M) ^ (m + 1) = 0 := by
    rw [pow_succ, hm, zero_mul]
  have eval_u := DFunLike.congr_fun hm1 u
  rw [smulRight_pow_succ_apply, hu, one_mul, LinearMap.zero_apply] at eval_u
  exact hv (φ v ^ m) eval_u

/-- If $\varphi(v) = 1$, then $\varphi \otimes v$ is an idempotent endomorphism in
$\mathrm{End}_R(M)$. -/
theorem isIdempotentElem_smulRight_of_apply_eq_one {φ : M →ₗ[R] R} {v : M} (h : φ v = 1) :
    IsIdempotentElem (φ.smulRight v : Module.End R M) := by
  rw [IsIdempotentElem, smulRight_mul_smulRight, h, one_smul]

/-- If $\varphi(u) = 1$ for some $u \in M$ and scalar multiplication on $v$ is injective
($r \cdot v = s \cdot v \implies r = s$), then $\varphi \otimes v$ is idempotent in
$\mathrm{End}_R(M)$ if and only if $\varphi(v) = 1$. -/
theorem isIdempotentElem_smulRight_iff {φ : M →ₗ[R] R} {u v : M}
    (hu : φ u = 1) (hv : ∀ r s : R, r • v = s • v → r = s) :
    IsIdempotentElem (φ.smulRight v : Module.End R M) ↔ φ v = 1 := by
  refine ⟨fun h ↦ ?_, isIdempotentElem_smulRight_of_apply_eq_one⟩
  have eval_u := DFunLike.congr_fun h.eq u
  rw [smulRight_mul_smulRight, LinearMap.smulRight_apply, LinearMap.smulRight_apply, hu,
    one_smul] at eval_u
  exact hv (φ v) 1 eval_u

end Semiring

section CommSemiring

variable {R M : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M]

/-- Over a commutative semiring $R$, the product of two rank-one endomorphisms scales
$\varphi_2 \otimes v_1$ by $\varphi_1(v_2)$. -/
theorem smulRight_mul_smulRight_eq_smul (φ₁ φ₂ : M →ₗ[R] R) (v₁ v₂ : M) :
    (φ₁.smulRight v₁ : Module.End R M) * φ₂.smulRight v₂ = φ₁ v₂ • φ₂.smulRight v₁ := by
  rw [smulRight_mul_smulRight]
  ext x
  rw [LinearMap.smulRight_apply, LinearMap.smul_apply, LinearMap.smulRight_apply, smul_comm]

/-- Over a commutative semiring $R$, positive powers of a rank-one endomorphism satisfy
$(\varphi \otimes v)^{n+1} = \varphi(v)^n \cdot (\varphi \otimes v)$. -/
theorem smulRight_pow_succ_eq_smul (φ : M →ₗ[R] R) (v : M) (n : ℕ) :
    (φ.smulRight v : Module.End R M) ^ (n + 1) = (φ v ^ n) • φ.smulRight v := by
  rw [smulRight_pow_succ]
  ext x
  rw [LinearMap.smulRight_apply, LinearMap.smul_apply, LinearMap.smulRight_apply, smul_comm]

/-- Over a commutative semiring $R$, every rank-one endomorphism satisfies the universal quadratic
identity $(\varphi \otimes v)^2 = \varphi(v) \cdot (\varphi \otimes v)$. -/
theorem smulRight_sq (φ : M →ₗ[R] R) (v : M) :
    (φ.smulRight v : Module.End R M) ^ 2 = φ v • φ.smulRight v := by
  simpa using smulRight_pow_succ_eq_smul φ v 1

end CommSemiring

/-! ### Sherman–Morrison–Woodbury calculus for rank-one perturbations of the identity -/

section Ring

variable {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]

private lemma smulRight_add_right (φ : M →ₗ[R] R) (v₁ v₂ : M) :
    φ.smulRight (v₁ + v₂) = φ.smulRight v₁ + φ.smulRight v₂ := by
  ext x
  exact smul_add (φ x) v₁ v₂

private lemma smulRight_sub_right (φ : M →ₗ[R] R) (v₁ v₂ : M) :
    φ.smulRight (v₁ - v₂) = φ.smulRight v₁ - φ.smulRight v₂ := by
  ext x
  exact smul_sub (φ x) v₁ v₂

/-- Product expansion for two rank-one perturbations of the identity in $\mathrm{End}_R(M)$:
$(1 - \varphi_1 \otimes v_1)(1 - \varphi_2 \otimes v_2) =
1 - \varphi_1 \otimes v_1 - \varphi_2 \otimes v_2 +
\varphi_2 \otimes (\varphi_1(v_2) \cdot v_1)$. -/
theorem one_sub_smulRight_mul_one_sub_smulRight (φ₁ φ₂ : M →ₗ[R] R) (v₁ v₂ : M) :
    (1 - φ₁.smulRight v₁ : Module.End R M) * (1 - φ₂.smulRight v₂) =
      1 - φ₁.smulRight v₁ - φ₂.smulRight v₂ + φ₂.smulRight (φ₁ v₂ • v₁) := by
  simp only [mul_sub, sub_mul, mul_one, one_mul, smulRight_mul_smulRight]
  abel

/-- If $\varphi_1(v_2) = 0$ and $\varphi_2(v_1) = 0$, then the rank-one perturbations
$1 - \varphi_1 \otimes v_1$ and $1 - \varphi_2 \otimes v_2$ commute in $\mathrm{End}_R(M)$. -/
theorem commute_one_sub_smulRight {φ₁ φ₂ : M →ₗ[R] R} {v₁ v₂ : M}
    (h₁₂ : φ₁ v₂ = 0) (h₂₁ : φ₂ v₁ = 0) :
    Commute (1 - φ₁.smulRight v₁ : Module.End R M) (1 - φ₂.smulRight v₂) := by
  rw [commute_iff_eq, one_sub_smulRight_mul_one_sub_smulRight,
    one_sub_smulRight_mul_one_sub_smulRight, h₁₂, h₂₁, zero_smul, zero_smul,
    LinearMap.smulRight_zero, LinearMap.smulRight_zero]
  abel

/-- Right Sherman–Morrison inverse identity: if $u \in R^\times$ satisfies $(u : R) = 1 -
\varphi(v)$, then $(1 - \varphi \otimes v)(1 + \varphi \otimes (u^{-1} \cdot v)) = 1$. -/
theorem one_sub_smulRight_mul_one_add (u : Rˣ) (φ : M →ₗ[R] R) (v : M)
    (hu : (u : R) = 1 - φ v) :
    (1 - φ.smulRight v : Module.End R M) * (1 + φ.smulRight (u⁻¹ • v)) = 1 := by
  have hφv : φ v = 1 - (u : R) := by
    rw [hu]
    abel
  have hvec : (u⁻¹ : Rˣ) • v - v - φ (u⁻¹ • v) • v = 0 := by
    rw [Units.smul_def, map_smul, smul_eq_mul, hφv, mul_sub, mul_one, Units.inv_mul, sub_smul,
      one_smul]
    abel
  simp only [mul_add, sub_mul, mul_one, one_mul, smulRight_mul_smulRight]
  have hcomb : φ.smulRight (u⁻¹ • v) - φ.smulRight v - φ.smulRight (φ (u⁻¹ • v) • v) = 0 := by
    rw [← smulRight_sub_right, ← smulRight_sub_right, hvec, LinearMap.smulRight_zero]
  calc
    1 - φ.smulRight v + (φ.smulRight (u⁻¹ • v) - φ.smulRight (φ (u⁻¹ • v) • v))
      = 1 + (φ.smulRight (u⁻¹ • v) - φ.smulRight v - φ.smulRight (φ (u⁻¹ • v) • v)) := by abel
    _ = 1 := by rw [hcomb, add_zero]

/-- Left Sherman–Morrison inverse identity: if $u \in R^\times$ satisfies $(u : R) = 1 -
\varphi(v)$, then $(1 + \varphi \otimes (u^{-1} \cdot v))(1 - \varphi \otimes v) = 1$. -/
theorem one_add_mul_one_sub_smulRight (u : Rˣ) (φ : M →ₗ[R] R) (v : M)
    (hu : (u : R) = 1 - φ v) :
    (1 + φ.smulRight (u⁻¹ • v) : Module.End R M) * (1 - φ.smulRight v) = 1 := by
  have hφv : φ v = 1 - (u : R) := by
    rw [hu]
    abel
  have hvec : (u⁻¹ : Rˣ) • v - v - φ v • (u⁻¹ • v) = 0 := by
    rw [Units.smul_def, ← mul_smul, hφv, sub_mul, one_mul, Units.mul_inv, sub_smul, one_smul]
    abel
  simp only [mul_sub, add_mul, mul_one, one_mul, smulRight_mul_smulRight]
  have hcomb : φ.smulRight (u⁻¹ • v) - φ.smulRight v - φ.smulRight (φ v • (u⁻¹ • v)) = 0 := by
    rw [← smulRight_sub_right, ← smulRight_sub_right, hvec, LinearMap.smulRight_zero]
  calc
    1 + φ.smulRight (u⁻¹ • v) - (φ.smulRight v + φ.smulRight (φ v • (u⁻¹ • v)))
      = 1 + (φ.smulRight (u⁻¹ • v) - φ.smulRight v - φ.smulRight (φ v • (u⁻¹ • v))) := by abel
    _ = 1 := by rw [hcomb, add_zero]

/-- When $\varphi(v) = 2$ over any associative ring $R$, the perturbation $1 - \varphi \otimes v$ is
an $R$-linear involution: $(1 - \varphi \otimes v)^2 = 1$. -/
theorem one_sub_smulRight_sq_eq_one {φ : M →ₗ[R] R} {v : M} (h : φ v = 2) :
    (1 - φ.smulRight v : Module.End R M) ^ 2 = 1 := by
  rw [sq, one_sub_smulRight_mul_one_sub_smulRight, h, two_smul, smulRight_add_right]
  abel

end Ring

section CommRing

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

/-- Over a commutative ring $R$, if $\varphi(v) = t + 1$, then $1 - \varphi \otimes v$ satisfies
the quadratic identity $(1 - \varphi \otimes v)^2 = (1 - t) \cdot (1 - \varphi \otimes v) + t \cdot
1$. -/
theorem one_sub_smulRight_sq {φ : M →ₗ[R] R} {v : M} {t : R} (ht : φ v = t + 1) :
    (1 - φ.smulRight v : Module.End R M) ^ 2 =
      (1 - t) • (1 - φ.smulRight v) + t • (1 : Module.End R M) := by
  have hsmul (r : R) : φ.smulRight (r • v) = r • φ.smulRight v := by
    ext x
    rw [LinearMap.smulRight_apply, LinearMap.smul_apply, LinearMap.smulRight_apply, smul_comm]
  rw [sq, one_sub_smulRight_mul_one_sub_smulRight, ht, hsmul, add_smul, one_smul, smul_sub,
    sub_smul, one_smul, sub_smul, one_smul]
  abel

end CommRing

end Module.End

namespace LinearMap.GeneralLinearGroup

section Ring

variable {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]

/-- Bundled general-linear automorphism $1 - \varphi \otimes v \in \mathrm{GL}_R(M)$ associated to a
unit $u \in R^\times$ witnessing $(u : R) = 1 - \varphi(v)$, with explicit inverse
$1 + \varphi \otimes (u^{-1} \cdot v)$. -/
def oneSubSmulRight (u : Rˣ) (φ : M →ₗ[R] R) (v : M) (hu : (u : R) = 1 - φ v) :
    GeneralLinearGroup R M where
  val := 1 - φ.smulRight v
  inv := 1 + φ.smulRight (u⁻¹ • v)
  val_inv := Module.End.one_sub_smulRight_mul_one_add u φ v hu
  inv_val := Module.End.one_add_mul_one_sub_smulRight u φ v hu

/-- Explicit structure definition of `LinearMap.GeneralLinearGroup.oneSubSmulRight`. -/
theorem oneSubSmulRight_def (u : Rˣ) (φ : M →ₗ[R] R) (v : M) (hu : (u : R) = 1 - φ v) :
    oneSubSmulRight u φ v hu =
      ⟨1 - φ.smulRight v, 1 + φ.smulRight (u⁻¹ • v),
        Module.End.one_sub_smulRight_mul_one_add u φ v hu,
        Module.End.one_add_mul_one_sub_smulRight u φ v hu⟩ := by
  rfl

/-- Coercion of `oneSubSmulRight` to `Module.End R M` is $1 - \varphi \otimes v$. -/
@[simp, grind =]
theorem coe_oneSubSmulRight (u : Rˣ) (φ : M →ₗ[R] R) (v : M) (hu : (u : R) = 1 - φ v) :
    ((oneSubSmulRight u φ v hu : GeneralLinearGroup R M) : Module.End R M) = 1 - φ.smulRight v := by
  rfl

/-- Coercion of the inverse of `oneSubSmulRight` to `Module.End R M` is
$1 + \varphi \otimes (u^{-1} \cdot v)$. -/
@[simp, grind =]
theorem coe_oneSubSmulRight_inv (u : Rˣ) (φ : M →ₗ[R] R) (v : M) (hu : (u : R) = 1 - φ v) :
    (((oneSubSmulRight u φ v hu)⁻¹ : GeneralLinearGroup R M) : Module.End R M) =
      1 + φ.smulRight (u⁻¹ • v) := by
  rfl

/-- Pointwise evaluation of `oneSubSmulRight` on $x \in M$. -/
@[grind =]
theorem oneSubSmulRight_apply (u : Rˣ) (φ : M →ₗ[R] R) (v : M) (hu : (u : R) = 1 - φ v) (x : M) :
    (oneSubSmulRight u φ v hu : M → M) x = x - φ x • v := by
  rfl

/-- Pointwise evaluation of the inverse of `oneSubSmulRight` on $x \in M$. -/
@[grind =]
theorem oneSubSmulRight_inv_apply (u : Rˣ) (φ : M →ₗ[R] R) (v : M) (hu : (u : R) = 1 - φ v)
    (x : M) :
    (((oneSubSmulRight u φ v hu)⁻¹ : GeneralLinearGroup R M) : M → M) x = x + φ x • (u⁻¹ • v) := by
  rfl

/-- Action of `oneSubSmulRight` on $x \in M$ sends $x$ to $x - \varphi(x) \cdot v$. -/
@[simp, grind =]
theorem oneSubSmulRight_smul (u : Rˣ) (φ : M →ₗ[R] R) (v : M) (hu : (u : R) = 1 - φ v) (x : M) :
    oneSubSmulRight u φ v hu • x = x - φ x • v := by
  rfl

/-- Action of the inverse of `oneSubSmulRight` on $x \in M$ sends $x$ to
$x + \varphi(x) \cdot (u^{-1} \cdot v)$. -/
@[simp, grind =]
theorem oneSubSmulRight_inv_smul (u : Rˣ) (φ : M →ₗ[R] R) (v : M) (hu : (u : R) = 1 - φ v)
    (x : M) :
    (oneSubSmulRight u φ v hu)⁻¹ • x = x + φ x • (u⁻¹ • v) := by
  rfl

end Ring

end LinearMap.GeneralLinearGroup

namespace Module.End

section IsUnit

variable {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]

/-- **Sharp Sherman–Morrison Invertibility Criterion**: over any associative ring $R$, the rank-one
perturbation $1 - \varphi \otimes v$ is a unit in $\mathrm{End}_R(M)$ if and only if $1 -
\varphi(v)$ is a unit in $R$. -/
@[simp]
theorem isUnit_one_sub_smulRight_iff (φ : M →ₗ[R] R) (v : M) :
    IsUnit (1 - φ.smulRight v : Module.End R M) ↔ IsUnit (1 - φ v) := by
  constructor
  · intro hf
    obtain ⟨g, hfg, hgf⟩ := isUnit_iff_exists.mp hf
    let c : R := 1 + φ (g v)
    have hgv : g v = c • v := by
      have hv := DFunLike.congr_fun hfg v
      rw [_root_.mul_apply_eq_comp, LinearMap.sub_apply, _root_.one_apply_eq_self,
        _root_.one_apply_eq_self, LinearMap.smulRight_apply] at hv
      rw [add_smul, one_smul, ← sub_eq_iff_eq_add.mp hv]
    have hright : c * (1 - φ v) = 1 := by
      have hφgv : φ (g v) = c * φ v := by
        simpa only [map_smul, smul_eq_mul] using congrArg φ hgv
      rw [mul_sub, mul_one, ← hφgv]
      dsimp [c]
      abel
    have hleft : (1 - φ v) * c = 1 := by
      have hfv : (1 - φ.smulRight v : Module.End R M) v = (1 - φ v) • v := by
        rw [LinearMap.sub_apply, _root_.one_apply_eq_self, LinearMap.smulRight_apply, sub_smul,
          one_smul]
      have hgfv : v = (1 - φ v) • g v := by
        have hv := DFunLike.congr_fun hgf v
        rw [_root_.mul_apply_eq_comp, hfv, map_smul, _root_.one_apply_eq_self] at hv
        exact hv.symm
      have hφv : φ v = (1 - φ v) * φ (g v) := by
        simpa only [map_smul, smul_eq_mul] using congrArg φ hgfv
      dsimp [c]
      rw [mul_add, mul_one, ← hφv]
      abel
    exact isUnit_iff_exists.mpr ⟨c, hleft, hright⟩
  · intro hu
    exact (LinearMap.GeneralLinearGroup.oneSubSmulRight hu.unit φ v hu.unit_spec.symm).isUnit

/-- Over any associative ring $R$, the rank-one perturbation $1 + \varphi \otimes v$ is a unit in
$\mathrm{End}_R(M)$ if and only if $1 + \varphi(v)$ is a unit in $R$. -/
@[simp]
theorem isUnit_one_add_smulRight_iff (φ : M →ₗ[R] R) (v : M) :
    IsUnit (1 + φ.smulRight v : Module.End R M) ↔ IsUnit (1 + φ v) := by
  have hmap : (1 + φ.smulRight v : Module.End R M) = 1 - (-φ).smulRight v := by
    ext x
    simp [sub_eq_add_neg]
  have hscal : (1 + φ v : R) = 1 - (-φ) v := by
    simp [sub_eq_add_neg]
  rw [hmap, hscal, isUnit_one_sub_smulRight_iff]

end IsUnit

/-! ### Domain-authentic non-vacuity and separation witnesses on $\mathbb{Z} \times \mathbb{Z}$ -/

/-- On the nontrivial $\mathbb{Z}$-module $\mathbb{Z} \times \mathbb{Z}$, the rank-one perturbation
$1 - \mathrm{fst} \otimes (2, 1)$ is an invertible involution ($1 - \mathrm{fst}(2, 1) = -1 \in
\mathbb{Z}^\times$). -/
theorem isUnit_one_sub_smulRight_intProd_two :
    IsUnit (1 - (LinearMap.fst ℤ ℤ ℤ).smulRight ((2 : ℤ), (1 : ℤ)) : Module.End ℤ (ℤ × ℤ)) := by
  rw [isUnit_one_sub_smulRight_iff]
  exact ⟨-1, by decide⟩

/-- On $\mathbb{Z} \times \mathbb{Z}$, the rank-one perturbation $1 - \mathrm{fst} \otimes (3, 1)$
is not invertible ($1 - \mathrm{fst}(3, 1) = -2 \notin \mathbb{Z}^\times$). -/
theorem not_isUnit_one_sub_smulRight_intProd_three :
    ¬ IsUnit (1 - (LinearMap.fst ℤ ℤ ℤ).smulRight ((3 : ℤ), (1 : ℤ)) : Module.End ℤ (ℤ × ℤ)) := by
  rw [isUnit_one_sub_smulRight_iff]
  intro h
  have h1 : (1 - (LinearMap.fst ℤ ℤ ℤ) ((3 : ℤ), (1 : ℤ))) = -2 := rfl
  rw [h1] at h
  rcases Int.isUnit_iff.mp h with h2 | h2 <;> omega

/-- On $\mathbb{Z} \times \mathbb{Z}$, the rank-one projection $\mathrm{fst} \otimes (1, 1)$ is
idempotent ($\mathrm{fst}(1, 1) = 1$). -/
theorem isIdempotentElem_smulRight_intProd_one :
    IsIdempotentElem ((LinearMap.fst ℤ ℤ ℤ).smulRight ((1 : ℤ), (1 : ℤ)) :
      Module.End ℤ (ℤ × ℤ)) :=
  isIdempotentElem_smulRight_of_apply_eq_one rfl

/-- On $\mathbb{Z} \times \mathbb{Z}$, the nonzero nilpotent rank-one shear $\mathrm{fst} \otimes
(0, 1)$ is nilpotent of index $2$ and not idempotent. -/
theorem not_isIdempotentElem_smulRight_intProd_zero :
    IsNilpotent ((LinearMap.fst ℤ ℤ ℤ).smulRight ((0 : ℤ), (1 : ℤ)) : Module.End ℤ (ℤ × ℤ)) ∧
      ¬ IsIdempotentElem ((LinearMap.fst ℤ ℤ ℤ).smulRight ((0 : ℤ), (1 : ℤ)) :
        Module.End ℤ (ℤ × ℤ)) := by
  refine ⟨isNilpotent_smulRight_of_isNilpotent ⟨1, rfl⟩, fun h ↦ ?_⟩
  have heval := congrArg Prod.snd (DFunLike.congr_fun h.eq ((1 : ℤ), (0 : ℤ)))
  simp [smulRight_mul_smulRight] at heval

end Module.End
