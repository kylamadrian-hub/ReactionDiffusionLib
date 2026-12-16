/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.ParabolicEmbedding.Internal.Bounded.SpaceChange
public import ReactionDiffusionLib.ParabolicEmbedding.Internal.Bounded.HalfSpaceExtension
import TauCeti.Analysis.Sobolev.WeakDeriv.Local

/-!
# Families of weak derivatives and the operations of a boundary chart (internal)

A `W21Fam n` bundles a function `u` on `ℝⁿ × ℝ` with candidates `ut`, `ux i`, `uxx i j` for its
derivatives `D_t u`, `D_i u`, `D_j D_i u`. The operations used to extend a function across one
boundary chart act on such families: multiplication by a spatial factor (`W21Fam.smulSpace`),
a spatial change of variables (`W21Fam.comp`), zero extension (`W21Fam.indicator`) and the
second-order reflection across `{x_k = 0}` (`W21Fam.reflect`). Each preserves the weak
derivatives (`SpaceChange.lean`, `HalfSpaceExtension.lean`) and is bounded for the sum `fnorm` of
the `L^q` norms of the components, with explicit constants.

## References

* Y.-Z. Chen (陈亚浙), 二阶抛物型偏微分方程 [Second Order Parabolic Partial Differential Equations] (in Chinese),
  Peking University Press, 2003, Ch. 2, Definition 1.1.
* See also L. C. Evans, *Partial Differential Equations*, 2nd ed., AMS, 2010.
-/

@[expose] public section
noncomputable section

namespace ReactionDiffusionLib.ParabolicEmbedding.Bounded

open MeasureTheory Set Filter TopologicalSpace TauCeti
open scoped ENNReal NNReal Topology ContDiff

variable {n : ℕ}

local notation "𝕏" => EuclideanSpace ℝ (Fin n) × ℝ
local notation "𝔼" => EuclideanSpace ℝ (Fin n)

/-- A function on `ℝⁿ × ℝ` with candidates for `D_t u`, `D_i u` and `D_j D_i u`. -/
structure W21Fam (n : ℕ) where
  /-- the function -/
  u : EuclideanSpace ℝ (Fin n) × ℝ → ℂ
  /-- the time derivative -/
  ut : EuclideanSpace ℝ (Fin n) × ℝ → ℂ
  /-- the spatial derivatives -/
  ux : Fin n → EuclideanSpace ℝ (Fin n) × ℝ → ℂ
  /-- the second spatial derivatives -/
  uxx : Fin n → Fin n → EuclideanSpace ℝ (Fin n) × ℝ → ℂ

namespace W21Fam

/-- The weak-derivative clauses on an open set. -/
def IsWeak (f : W21Fam n) (O : Opens 𝕏) : Prop := IsW21Weak O f.u f.ut f.ux f.uxx

/-- Multiplication by a spatial factor `ψ(x)`, with the Leibniz derivatives. -/
def smulSpace (ψ : 𝔼 → ℝ) (f : W21Fam n) : W21Fam n where
  u z := ψ z.1 • f.u z
  ut z := ψ z.1 • f.ut z
  ux i z := ψ z.1 • f.ux i z + sd ψ i z.1 • f.u z
  uxx i j z := ψ z.1 • f.uxx i j z + sd ψ j z.1 • f.ux i z +
    (sd ψ i z.1 • f.ux j z + sd (sd ψ i) j z.1 • f.u z)

/-- Composition with `(y, t) ↦ (F y, t)`, with the chain-rule derivatives. -/
def comp (F : 𝔼 → 𝔼) (f : W21Fam n) : W21Fam n where
  u z := f.u (spaceMap F z)
  ut z := f.ut (spaceMap F z)
  ux k z := ∑ i, jac F k i z.1 • f.ux i (spaceMap F z)
  uxx k l z := ∑ i, (jac F k i z.1 • ∑ j, jac F l j z.1 • f.uxx i j (spaceMap F z) +
    sd (jac F k i) l z.1 • f.ux i (spaceMap F z))

/-- Zero extension from `S`. -/
def indicator (S : Set 𝕏) (f : W21Fam n) : W21Fam n :=
  ⟨S.indicator f.u, S.indicator f.ut, fun i => S.indicator (f.ux i),
    fun i j => S.indicator (f.uxx i j)⟩

/-- The second-order reflection across `{x_k = 0}` (`reflS`). -/
def reflect (k : Fin n) (f : W21Fam n) : W21Fam n :=
  ⟨reflS k 0 f.u, reflS k 0 f.ut, fun i => reflS k (nrm k i) (f.ux i),
    fun i j => reflS k (nrm k i + nrm k j) (f.uxx i j)⟩

/-- The sum of the `L^q(μ)` norms of all components. -/
def fnorm (q : ℝ≥0∞) (μ : Measure 𝕏) (f : W21Fam n) : ℝ≥0∞ :=
  eLpNorm f.u q μ + eLpNorm f.ut q μ + ∑ i, eLpNorm (f.ux i) q μ +
    ∑ i, ∑ j, eLpNorm (f.uxx i j) q μ

/-! ### Weak derivatives -/

theorem IsWeak.smulSpace {f : W21Fam n} {O : Opens 𝕏} (h : f.IsWeak O) {A : Set 𝔼}
    (hA : IsOpen A) (hOA : ∀ z ∈ (O : Set 𝕏), z.1 ∈ A) {ψ : 𝔼 → ℝ} (hψ : ContDiffOn ℝ 2 ψ A) :
    (f.smulSpace ψ).IsWeak O :=
  IsW21Weak.smul_space hA hOA hψ h

theorem IsWeak.comp {f : W21Fam n} {A B : Set 𝔼} (hA : IsOpen A) (hB : IsOpen B)
    (h : f.IsWeak ⟨B ×ˢ univ, hB.prod isOpen_univ⟩) {F : 𝔼 → 𝔼} (hF : ContDiffOn ℝ 2 F A)
    (hinj : InjOn F A) (hdet : ∀ y ∈ A, (fderiv ℝ F y).det ≠ 0) (hmaps : MapsTo F A B) :
    (f.comp F).IsWeak ⟨A ×ˢ univ, hA.prod isOpen_univ⟩ :=
  IsW21Weak.comp_spaceMap hA hB hF hinj hdet hmaps h

/-- Componentwise agreement on `O` transfers the weak derivatives. -/
theorem IsWeak.congr {f g : W21Fam n} {O : Opens 𝕏} (h : f.IsWeak O)
    (hu : ∀ z ∈ (O : Set 𝕏), f.u z = g.u z) (hut : ∀ z ∈ (O : Set 𝕏), f.ut z = g.ut z)
    (hux : ∀ i, ∀ z ∈ (O : Set 𝕏), f.ux i z = g.ux i z)
    (huxx : ∀ i j, ∀ z ∈ (O : Set 𝕏), f.uxx i j z = g.uxx i j z) : g.IsWeak O := by
  have hae : ∀ {a b : 𝕏 → ℂ}, (∀ z ∈ (O : Set 𝕏), a z = b z) →
      a =ᵐ[volume.restrict (O : Set 𝕏)] b := fun hab =>
    (ae_restrict_mem O.isOpen.measurableSet).mono fun z hz => hab z hz
  obtain ⟨h1, h2, h3⟩ := h
  exact ⟨fun i => ((h1 i).congr_ae (hae hu)).congr_ae_deriv (hae (hux i)),
    fun i j => ((h2 i j).congr_ae (hae (hux i))).congr_ae_deriv (hae (huxx i j)),
    (h3.congr_ae (hae hu)).congr_ae_deriv (hae hut)⟩

/-- A family vanishing on `O` has the weak derivatives there. -/
theorem isWeak_of_eq_zero {f : W21Fam n} {O : Opens 𝕏} (hu : ∀ z ∈ (O : Set 𝕏), f.u z = 0)
    (hut : ∀ z ∈ (O : Set 𝕏), f.ut z = 0) (hux : ∀ i, ∀ z ∈ (O : Set 𝕏), f.ux i z = 0)
    (huxx : ∀ i j, ∀ z ∈ (O : Set 𝕏), f.uxx i j z = 0) : f.IsWeak O := by
  have h0 : (⟨0, 0, fun _ => 0, fun _ _ => 0⟩ : W21Fam n).IsWeak O :=
    ⟨fun _ => hasWeakLineDerivOn_zero, fun _ _ => hasWeakLineDerivOn_zero,
      hasWeakLineDerivOn_zero⟩
  exact h0.congr (fun z hz => (hu z hz).symm) (fun z hz => (hut z hz).symm)
    (fun i z hz => (hux i z hz).symm) (fun i j z hz => (huxx i j z hz).symm)

/-- Gluing on a union of two open sets. -/
theorem IsWeak.sup {f : W21Fam n} {O O' : Opens 𝕏} (h : f.IsWeak O) (h' : f.IsWeak O') :
    f.IsWeak (O ⊔ O') :=
  ⟨fun i => (h.1 i).sup (h'.1 i), fun i j => (h.2.1 i j).sup (h'.2.1 i j), h.2.2.sup h'.2.2⟩

/-! ### Norms -/

theorem eLpNorm_u_le_fnorm (q : ℝ≥0∞) (μ : Measure 𝕏) (f : W21Fam n) :
    eLpNorm f.u q μ ≤ f.fnorm q μ := by
  unfold fnorm; exact le_add_right (le_add_right le_self_add)

theorem eLpNorm_ut_le_fnorm (q : ℝ≥0∞) (μ : Measure 𝕏) (f : W21Fam n) :
    eLpNorm f.ut q μ ≤ f.fnorm q μ := by
  unfold fnorm; exact le_add_right (le_add_right le_add_self)

theorem eLpNorm_ux_le_fnorm (q : ℝ≥0∞) (μ : Measure 𝕏) (f : W21Fam n) (i : Fin n) :
    eLpNorm (f.ux i) q μ ≤ f.fnorm q μ := by
  unfold fnorm
  refine le_add_right (le_trans ?_ le_add_self)
  exact Finset.single_le_sum (f := fun i => eLpNorm (f.ux i) q μ) (fun _ _ => zero_le)
    (Finset.mem_univ i)

theorem eLpNorm_uxx_le_fnorm (q : ℝ≥0∞) (μ : Measure 𝕏) (f : W21Fam n) (i j : Fin n) :
    eLpNorm (f.uxx i j) q μ ≤ f.fnorm q μ := by
  unfold fnorm
  refine le_trans ?_ le_add_self
  refine le_trans ?_ (Finset.single_le_sum (f := fun i => ∑ j, eLpNorm (f.uxx i j) q μ)
    (fun _ _ => zero_le) (Finset.mem_univ i))
  exact Finset.single_le_sum (f := fun j => eLpNorm (f.uxx i j) q μ) (fun _ _ => zero_le)
    (Finset.mem_univ j)

/-- The number of components of a family, as a factor. -/
def ncomp (n : ℕ) : ℝ≥0∞ := 2 + n + n * n

theorem ncomp_ne_top (n : ℕ) : ncomp n ≠ ⊤ := by
  unfold ncomp; finiteness

theorem fnorm_le_of_forall {q : ℝ≥0∞} {μ : Measure 𝕏} {f : W21Fam n} {B : ℝ≥0∞}
    (hu : eLpNorm f.u q μ ≤ B) (hut : eLpNorm f.ut q μ ≤ B)
    (hux : ∀ i, eLpNorm (f.ux i) q μ ≤ B) (huxx : ∀ i j, eLpNorm (f.uxx i j) q μ ≤ B) :
    f.fnorm q μ ≤ ncomp n * B := by
  unfold fnorm ncomp
  calc _ ≤ B + B + ∑ _i : Fin n, B + ∑ _i : Fin n, ∑ _j : Fin n, B :=
        add_le_add (add_le_add (add_le_add hu hut) (Finset.sum_le_sum fun i _ => hux i))
          (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => huxx i j)
    _ = (2 + n + n * n) * B := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring

/-- `‖a • g‖_q ≤ M ‖g‖_q` when `|a| ≤ M` almost everywhere. -/
theorem eLpNorm_smul_le_of_ae_le {μ : Measure 𝕏} {a : 𝕏 → ℝ} {g : 𝕏 → ℂ} {M : ℝ≥0}
    (ham : AEStronglyMeasurable a μ) (hg : AEStronglyMeasurable g μ)
    (ha : ∀ᵐ z ∂μ, |a z| ≤ M) (q : ℝ≥0∞) :
    eLpNorm (fun z => a z • g z) q μ ≤ M * eLpNorm g q μ := by
  refine eLpNorm_le_nnreal_smul_eLpNorm_of_ae_le_mul (ham.smul hg) (ha.mono fun z hz => ?_) q
  rw [Pi.smul_apply', nnNorm_smul]
  gcongr
  rw [← NNReal.coe_le_coe, coe_nnNorm, Real.norm_eq_abs]
  exact hz

end W21Fam

end ReactionDiffusionLib.ParabolicEmbedding.Bounded

end

end
