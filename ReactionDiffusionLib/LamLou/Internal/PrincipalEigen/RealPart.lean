/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.LamLou.Ch01.IsObliqueEllipticSetting
public import ReactionDiffusionLib.LamLou.Ch01.IsObliqueEigenvalue
public import ReactionDiffusionLib.LamLou.Ch01.IsObliqueStrongSolution
import ReactionDiffusionLib.LamLou.Ch01.Lem1_3_5
import ReactionDiffusionLib.GilbargTrudinger.Internal.Ch09.W2nBridge
import ReactionDiffusionLib.GilbargTrudinger.Internal.GT98.Cor924Setup
import ReactionDiffusionLib.LamLou.Internal.StrongMax.SmoothW2p
import ReactionDiffusionLib.LamLou.Internal.PrincipalEigen.Setting
import ReactionDiffusionLib.LamLou.Internal.PrincipalEigen.WeakDeriv
import ReactionDiffusionLib.LamLou.Internal.PrincipalEigen.WeakCalculus
import ReactionDiffusionLib.LamLou.Internal.PrincipalEigen.MaxPrinciple

/-!
# Eigenvalues with real part at most `μ₁` (Lam–Lou, (1.26)–(1.30))

Lam–Lou, proof of Theorem 1.3.6, item 2 (pp. 17–18): for an eigenvalue `μ` with eigenfunction
`φ = u + iw` and the principal eigenfunction `φ₁ > 0` (eigenvalue `μ₁`), the quotient
`v = φ/φ₁` satisfies (1.27) `K v = (μ − μ₁) v` in `Ω`, `p · D v = 0` on `∂Ω`, with the book's
operator `K = −aⁱʲ Dᵢⱼ − b̃ⁱ Dᵢ`. Below, `K` denotes the negative of the book's operator,
`K v = aⁱʲ Dᵢⱼ v + b̃ʲ Dⱼ v` with `b̃ʲ = bʲ + (aⁱʲ + aʲⁱ) Dᵢφ₁/φ₁` (`tiltedDrift`), so that
`K v = (μ₁ − μ) v`; then
`K |v|² = 2 (μ₁ − Re μ) |v|² + 2 aⁱʲ (Dᵢ Re v Dⱼ Re v + Dᵢ Im v Dⱼ Im v) ≥ 0` if `Re μ ≤ μ₁`,
and Lemma 1.3.5 applied to `max |v|² − |v|²` shows that `|v|²` is constant. Hence
`Re μ = μ₁`, `D v = 0`, and `μ = μ₁`.

## Main statements

* `tiltedDrift`: the drift `bʲ + (aⁱʲ + aʲⁱ) Dᵢφ₁/φ₁` of `K`.
* `setting_eq_of_re_le`: an eigenvalue `μ` with `Re μ ≤ μ₁` equals `μ₁`.

## References

* K.-Y. Lam and Y. Lou, *Introduction to Reaction-Diffusion Equations*, Springer 2022, proof of
  Theorem 1.3.6, (1.26)–(1.30), pp. 17–18; Lemma 1.3.5.
-/

public section

open MeasureTheory Filter Set
open scoped ENNReal NNReal

namespace ReactionDiffusionLib.LamLou.Internal.PrincipalEigen

open ReactionDiffusionLib.GilbargTrudinger

variable {N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin N))}
  {a : EuclideanSpace ℝ (Fin N) → Matrix (Fin N) (Fin N) ℝ}
  {b p : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
  {c p0 : EuclideanSpace ℝ (Fin N) → ℝ}

/-- The drift `b̃ʲ = bʲ + (aⁱʲ + aʲⁱ) Dᵢφ / φ` of the operator `K`. Lam–Lou, p. 17 (between
(1.26) and (1.27)), write `b̃ⁱ = bⁱ + (2/φ₁) aⁱʲ Dⱼφ₁`; the form used here reduces to it when `a`
is symmetric (the setting of §1.1 does not assume symmetry of `a`). -/
@[expose] noncomputable def tiltedDrift (a : EuclideanSpace ℝ (Fin N) → Matrix (Fin N) (Fin N) ℝ)
    (b : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)) (φ : EuclideanSpace ℝ (Fin N) → ℝ)
    (Dφ : Fin N → EuclideanSpace ℝ (Fin N) → ℝ) :
    EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N) :=
  fun x => WithLp.toLp 2 fun k => b x k + ∑ i, (a x i k + a x k i) * Dφ i x * (φ x)⁻¹

theorem tiltedDrift_apply (φ : EuclideanSpace ℝ (Fin N) → ℝ)
    (Dφ : Fin N → EuclideanSpace ℝ (Fin N) → ℝ) (x : EuclideanSpace ℝ (Fin N)) (k : Fin N) :
    tiltedDrift a b φ Dφ x k = b x k + ∑ i, (a x i k + a x k i) * Dφ i x * (φ x)⁻¹ :=
  rfl

/-- `K` with `φ₁ > 0` continuous with continuous gradient on `Ω̄`, `c = 0` and `p₀ = 0` is again in
the standing setting. -/
theorem setting_tilted (hset : IsObliqueEllipticSetting Ω a b c p p0)
    {φ : EuclideanSpace ℝ (Fin N) → ℝ} {Dφ : Fin N → EuclideanSpace ℝ (Fin N) → ℝ}
    (hφ : ContinuousOn φ (closure Ω)) (hDφ : ∀ i, ContinuousOn (Dφ i) (closure Ω))
    (hpos : ∀ x ∈ closure Ω, 0 < φ x) :
    IsObliqueEllipticSetting Ω a (tiltedDrift a b φ Dφ) (fun _ => 0) p (fun _ => 0) := by
  refine ⟨hset.1, hset.2.1, ?_, continuousOn_const, hset.2.2.2.2.1, hset.2.2.2.2.2.1,
    fun _ _ => le_rfl⟩
  refine (PiLp.continuous_toLp 2 _).comp_continuousOn (continuousOn_pi.2 fun k => ?_)
  have hbk : ContinuousOn (fun x => b x k) (closure Ω) :=
    ((continuous_apply k).comp (PiLp.continuous_ofLp 2 _)).comp_continuousOn hset.2.2.1
  have hak : ∀ i j, ContinuousOn (fun x => a x i j) (closure Ω) := fun i j =>
    (continuous_id.matrix_elem i j).comp_continuousOn hset.2.1
  exact hbk.add (continuousOn_finsetSum _ fun i _ => (((hak i k).add (hak k i)).mul (hDφ i)).mul
    (hφ.inv₀ fun x hx => (hpos x hx).ne'))

/-- The algebra of `L(φ v) = v L φ + φ K v`. -/
theorem tilt_identity (A : Fin N → Fin N → ℝ) (B Dφ Dv : Fin N → ℝ) (C φ v : ℝ)
    (D2φ D2v : Fin N → Fin N → ℝ) (hφ : φ ≠ 0) :
    ∑ i, ∑ j, A i j * (D2φ i j * v + Dφ i * Dv j + Dφ j * Dv i + φ * D2v i j) +
        ∑ i, B i * (Dφ i * v + φ * Dv i) + C * (φ * v) =
      v * (∑ i, ∑ j, A i j * D2φ i j + ∑ i, B i * Dφ i + C * φ) +
        φ * (∑ i, ∑ j, A i j * D2v i j +
          ∑ k, (B k + ∑ i, (A i k + A k i) * Dφ i * φ⁻¹) * Dv k + 0 * v) := by
  have h1 : ∑ i, ∑ j, A i j * (D2φ i j * v + Dφ i * Dv j + Dφ j * Dv i + φ * D2v i j) =
      v * ∑ i, ∑ j, A i j * D2φ i j + ∑ i, ∑ j, A i j * Dφ i * Dv j +
        ∑ i, ∑ j, A i j * Dφ j * Dv i + φ * ∑ i, ∑ j, A i j * D2v i j := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have hk : ∀ k, φ * ((B k + ∑ i, (A i k + A k i) * Dφ i * φ⁻¹) * Dv k) =
      φ * (B k * Dv k) + ∑ i, A i k * Dφ i * Dv k + ∑ i, A k i * Dφ i * Dv k := by
    intro k
    have e : ∑ i, (A i k + A k i) * Dφ i * φ⁻¹ =
        φ⁻¹ * (∑ i, A i k * Dφ i + ∑ i, A k i * Dφ i) := by
      rw [mul_add, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [e, ← Finset.sum_mul, ← Finset.sum_mul]
    field_simp
    ring
  have h2 : φ * ∑ k, (B k + ∑ i, (A i k + A k i) * Dφ i * φ⁻¹) * Dv k =
      φ * ∑ k, B k * Dv k + ∑ i, ∑ j, A i j * Dφ i * Dv j +
        ∑ i, ∑ j, A i j * Dφ j * Dv i := by
    rw [Finset.mul_sum, Finset.sum_congr rfl fun k _ => hk k, Finset.sum_add_distrib,
      Finset.sum_add_distrib, ← Finset.mul_sum]
    congr 2
    exact Finset.sum_comm
  have h3 : ∑ i, B i * (Dφ i * v + φ * Dv i) = v * ∑ i, B i * Dφ i + φ * ∑ i, B i * Dv i := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [h1, h3, mul_add φ, mul_add φ, h2]
  ring

/-- The algebra of `K (v² + w²) = 2 v K v + 2 w K w + 2 a(Dv, Dv) + 2 a(Dw, Dw)` (`c = 0`). -/
theorem sq_identity (A : Fin N → Fin N → ℝ) (B Dv Dw : Fin N → ℝ) (v w : ℝ)
    (D2v D2w : Fin N → Fin N → ℝ) :
    ∑ i, ∑ j, A i j * ((D2v i j * v + Dv i * Dv j + Dv j * Dv i + v * D2v i j) +
        (D2w i j * w + Dw i * Dw j + Dw j * Dw i + w * D2w i j)) +
        ∑ i, B i * (Dv i * v + v * Dv i + (Dw i * w + w * Dw i)) + 0 * (v * v + w * w) =
      2 * v * (∑ i, ∑ j, A i j * D2v i j + ∑ i, B i * Dv i + 0 * v) +
        2 * w * (∑ i, ∑ j, A i j * D2w i j + ∑ i, B i * Dw i + 0 * w) +
        2 * ∑ i, ∑ j, A i j * Dv i * Dv j + 2 * ∑ i, ∑ j, A i j * Dw i * Dw j := by
  have hA : ∑ i, ∑ j, A i j * ((D2v i j * v + Dv i * Dv j + Dv j * Dv i + v * D2v i j) +
      (D2w i j * w + Dw i * Dw j + Dw j * Dw i + w * D2w i j)) =
        2 * v * ∑ i, ∑ j, A i j * D2v i j + 2 * w * ∑ i, ∑ j, A i j * D2w i j +
          2 * ∑ i, ∑ j, A i j * Dv i * Dv j + 2 * ∑ i, ∑ j, A i j * Dw i * Dw j := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have hB : ∑ i, B i * (Dv i * v + v * Dv i + (Dw i * w + w * Dw i)) =
      2 * v * ∑ i, B i * Dv i + 2 * w * ∑ i, B i * Dw i := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [hA, hB]
  ring

variable {q : ℝ≥0∞}

/-- The quotient `u / φ` (`φ > 0` on `Ω̄`) of two `W^{2,q}` functions with continuous gradients on
`Ω̄`, with the first derivatives `Du/φ − u Dφ/φ²`. -/
theorem exists_quotient (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    {u φ : EuclideanSpace ℝ (Fin N) → ℝ} {Du Dφ : Fin N → EuclideanSpace ℝ (Fin N) → ℝ}
    {D2u D2φ : Fin N → Fin N → EuclideanSpace ℝ (Fin N) → ℝ}
    (hu : HasW2pWeakDerivs Ω q u Du D2u) (huc : ContinuousOn u (closure Ω))
    (hDuc : ∀ i, ContinuousOn (Du i) (closure Ω)) (hφ : HasW2pWeakDerivs Ω q φ Dφ D2φ)
    (hφc : ContinuousOn φ (closure Ω)) (hDφc : ∀ i, ContinuousOn (Dφ i) (closure Ω))
    (hpos : ∀ x ∈ closure Ω, 0 < φ x) :
    ∃ (Dv : Fin N → EuclideanSpace ℝ (Fin N) → ℝ)
      (D2v : Fin N → Fin N → EuclideanSpace ℝ (Fin N) → ℝ),
      HasW2pWeakDerivs Ω q (fun x => u x * (φ x)⁻¹) Dv D2v ∧
      (∀ i, ContinuousOn (Dv i) (closure Ω)) ∧
      ∀ i x, Dv i x = Du i x * (φ x)⁻¹ + u x * (-Dφ i x * (φ x)⁻¹ ^ 2) := by
  have hh := HasW2pWeakDerivs.inv_of_continuousOn hΩ hΩb hφ hφc hDφc hpos
  have hhc : ContinuousOn (fun x => (φ x)⁻¹) (closure Ω) :=
    hφc.inv₀ fun x hx => (hpos x hx).ne'
  have hDhc : ∀ i, ContinuousOn (fun x => -Dφ i x * (φ x)⁻¹ ^ 2) (closure Ω) := fun i =>
    ((hDφc i).neg).mul (hhc.pow 2)
  exact ⟨_, _, HasW2pWeakDerivs.mul_of_continuousOn hΩ hΩb hu hh huc hDuc hhc hDhc,
    fun i => ((hDuc i).mul hhc).add (huc.mul (hDhc i)), fun i x => rfl⟩

/-- `v² + w²` for two `W^{2,q}` functions with continuous gradients on `Ω̄`. -/
theorem exists_sq_add_sq (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    {v w : EuclideanSpace ℝ (Fin N) → ℝ} {Dv Dw : Fin N → EuclideanSpace ℝ (Fin N) → ℝ}
    {D2v D2w : Fin N → Fin N → EuclideanSpace ℝ (Fin N) → ℝ}
    (hv : HasW2pWeakDerivs Ω q v Dv D2v) (hvc : ContinuousOn v (closure Ω))
    (hDvc : ∀ i, ContinuousOn (Dv i) (closure Ω)) (hw : HasW2pWeakDerivs Ω q w Dw D2w)
    (hwc : ContinuousOn w (closure Ω)) (hDwc : ∀ i, ContinuousOn (Dw i) (closure Ω)) :
    ∃ (DZ : Fin N → EuclideanSpace ℝ (Fin N) → ℝ)
      (D2Z : Fin N → Fin N → EuclideanSpace ℝ (Fin N) → ℝ),
      HasW2pWeakDerivs Ω q (fun x => v x * v x + w x * w x) DZ D2Z ∧
      (∀ i, ContinuousOn (DZ i) (closure Ω)) ∧
      (∀ i x, DZ i x = Dv i x * v x + v x * Dv i x + (Dw i x * w x + w x * Dw i x)) ∧
      ∀ i j x, D2Z i j x = (D2v i j x * v x + Dv i x * Dv j x + Dv j x * Dv i x +
        v x * D2v i j x) + (D2w i j x * w x + Dw i x * Dw j x + Dw j x * Dw i x + w x * D2w i j x)
    := by
  have h1 := HasW2pWeakDerivs.mul_of_continuousOn hΩ hΩb hv hv hvc hDvc hvc hDvc
  have h2 := HasW2pWeakDerivs.mul_of_continuousOn hΩ hΩb hw hw hwc hDwc hwc hDwc
  exact ⟨_, _, StrongMax.HasW2pWeakDerivs.add h1 h2,
    fun i => (((hDvc i).mul hvc).add (hvc.mul (hDvc i))).add
      (((hDwc i).mul hwc).add (hwc.mul (hDwc i))), fun i x => rfl, fun i j x => rfl⟩

/-- **`L(φ v) = v L φ + φ K v`** a.e. in `Ω`, for `u = φ v` (Lam–Lou, (1.27), with `K` of the
opposite sign). -/
theorem strongOp_ae_eq_of_eq_mul (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    {u φ v : EuclideanSpace ℝ (Fin N) → ℝ} {Du Dφ Dv : Fin N → EuclideanSpace ℝ (Fin N) → ℝ}
    {D2u D2φ D2v : Fin N → Fin N → EuclideanSpace ℝ (Fin N) → ℝ}
    (hu : HasW2pWeakDerivs Ω q u Du D2u) (hφ : HasW2pWeakDerivs Ω q φ Dφ D2φ)
    (hv : HasW2pWeakDerivs Ω q v Dv D2v) (hφc : ContinuousOn φ (closure Ω))
    (hDφc : ∀ i, ContinuousOn (Dφ i) (closure Ω)) (hvc : ContinuousOn v (closure Ω))
    (hDvc : ∀ i, ContinuousOn (Dv i) (closure Ω)) (heq : ∀ x ∈ Ω, u x = φ x * v x)
    (hne : ∀ x ∈ Ω, φ x ≠ 0) :
    ∀ᵐ x ∂(volume.restrict Ω), strongOp a b c u Du D2u x =
      v x * strongOp a b c φ Dφ D2φ x +
        φ x * strongOp a (tiltedDrift a b φ Dφ) (fun _ => 0) v Dv D2v x := by
  have hP := HasW2pWeakDerivs.mul_of_continuousOn hΩ hΩb hφ hv hφc hDφc hvc hDvc
  have huu : u =ᵐ[volume.restrict Ω] fun x => φ x * v x :=
    (ae_restrict_iff' hΩ.measurableSet).2 (Eventually.of_forall heq)
  have hD := ae_all_iff.2 fun i => HasW2pWeakDerivs.ae_eq_grad hΩ hu hP huu i
  have hD2 := ae_all_iff.2 fun i => ae_all_iff.2 fun j =>
    HasW2pWeakDerivs.ae_eq_hess hΩ hu hP huu i j
  filter_upwards [hD, hD2, ae_restrict_mem hΩ.measurableSet] with x hx1 hx2 hxΩ
  simp only [strongOp, hx1, hx2, heq x hxΩ, tiltedDrift_apply]
  exact tilt_identity (a x) (fun i => b x i) (fun i => Dφ i x) (fun i => Dv i x) (c x) (φ x)
    (v x) (fun i j => D2φ i j x) (fun i j => D2v i j x) (hne x hxΩ)

/-- **Lam–Lou, (1.26)–(1.30).** In the setting of §1.1, let `φ₁ > 0` on `Ω̄` be an eigenfunction
for `μ₁ ∈ ℝ`. Every eigenvalue `μ` of (1.23) with `Re μ ≤ μ₁` equals `μ₁`. -/
theorem setting_eq_of_re_le (hset : IsObliqueEllipticSetting Ω a b c p p0) {μ₁ : ℝ}
    {φ₁ : EuclideanSpace ℝ (Fin N) → ℝ}
    (hφ₁ : IsObliqueStrongSolution Ω a b c p p0 φ₁ (fun x => μ₁ * φ₁ x))
    (hpos : ∀ x ∈ closure Ω, 0 < φ₁ x) {μ : ℂ} (hμ : IsObliqueEigenvalue Ω a b c p p0 μ)
    (hre : μ.re ≤ μ₁) : μ = μ₁ := by
  have hΩo := setting_isOpen hset
  have hΩb := setting_isBounded hset
  have hΩm := hΩo.measurableSet
  set q : ℝ≥0∞ := ((N + 2 : ℕ) : ℝ≥0∞) with hq
  have hqN : (N : ℝ≥0∞) < q := lt_exponent N
  have hq1 : 1 < q := by rw [hq]; exact_mod_cast (by omega : 1 < N + 2)
  have hqt : q < ∞ := ENNReal.natCast_lt_top _
  obtain ⟨u, w, ⟨x₀, hx₀, hne0⟩, hu, hw⟩ := hμ
  obtain ⟨huc, Du, D2u, huW, hDuc, hueq, hubc⟩ := hu
  obtain ⟨hwc, Dw, D2w, hwW, hDwc, hweq, hwbc⟩ := hw
  obtain ⟨hφc, Dφ, D2φ, hφW, hDφc, hφeq, hφbc⟩ := hφ₁
  have huq := huW q hq1 hqt
  have hwq := hwW q hq1 hqt
  have hφq := hφW q hq1 hqt
  have hne : ∀ x ∈ closure Ω, φ₁ x ≠ 0 := fun x hx => (hpos x hx).ne'
  have hhc : ContinuousOn (fun x => (φ₁ x)⁻¹) (closure Ω) := hφc.inv₀ hne
  obtain ⟨Dv₁, D2v₁, hv1, hDv1c, hDv1⟩ :=
    exists_quotient hΩo hΩb huq huc hDuc hφq hφc hDφc hpos
  obtain ⟨Dv₂, D2v₂, hv2, hDv2c, hDv2⟩ :=
    exists_quotient hΩo hΩb hwq hwc hDwc hφq hφc hDφc hpos
  set v₁ : EuclideanSpace ℝ (Fin N) → ℝ := fun x => u x * (φ₁ x)⁻¹ with hv₁
  set v₂ : EuclideanSpace ℝ (Fin N) → ℝ := fun x => w x * (φ₁ x)⁻¹ with hv₂
  have hv1c : ContinuousOn v₁ (closure Ω) := huc.mul hhc
  have hv2c : ContinuousOn v₂ (closure Ω) := hwc.mul hhc
  have hu' : ∀ x ∈ closure Ω, u x = φ₁ x * v₁ x := fun x hx => by
    simp only [v₁]; field_simp [hne x hx]
  have hw' : ∀ x ∈ closure Ω, w x = φ₁ x * v₂ x := fun x hx => by
    simp only [v₂]; field_simp [hne x hx]
  obtain ⟨DZ, D2Z, hZ, hDZc, hDZ, hD2Z⟩ :=
    exists_sq_add_sq hΩo hΩb hv1 hv1c hDv1c hv2 hv2c hDv2c
  set Z : EuclideanSpace ℝ (Fin N) → ℝ := fun x => v₁ x * v₁ x + v₂ x * v₂ x with hZdef
  have hZc : ContinuousOn Z (closure Ω) := (hv1c.mul hv1c).add (hv2c.mul hv2c)
  set B := tiltedDrift a b φ₁ Dφ with hB
  have hsetK := setting_tilted hset hφc hDφc hpos
  -- (1.27), `K` of the opposite sign: `K v₁ = (μ₁ − Re μ) v₁ + (Im μ) v₂`,
  -- `K v₂ = −(Im μ) v₁ + (μ₁ − Re μ) v₂`
  have hK1 : ∀ᵐ x ∂(volume.restrict Ω), strongOp a B (fun _ => 0) v₁ Dv₁ D2v₁ x =
      (μ₁ - μ.re) * v₁ x + μ.im * v₂ x := by
    have hA := strongOp_ae_eq_of_eq_mul (a := a) (b := b) (c := c) hΩo hΩb huq hφq hv1 hφc
      hDφc hv1c hDv1c (fun x hx => hu' x (subset_closure hx))
      (fun x hx => hne x (subset_closure hx))
    filter_upwards [hA, hueq, hφeq, ae_restrict_mem hΩm] with x hA hu hφ hx
    have hx' := subset_closure hx
    apply mul_left_cancel₀ (hne x hx')
    linear_combination -hA - hu + v₁ x * hφ - μ.re * hu' x hx' + μ.im * hw' x hx'
  have hK2 : ∀ᵐ x ∂(volume.restrict Ω), strongOp a B (fun _ => 0) v₂ Dv₂ D2v₂ x =
      -μ.im * v₁ x + (μ₁ - μ.re) * v₂ x := by
    have hA := strongOp_ae_eq_of_eq_mul (a := a) (b := b) (c := c) hΩo hΩb hwq hφq hv2 hφc
      hDφc hv2c hDv2c (fun x hx => hw' x (subset_closure hx))
      (fun x hx => hne x (subset_closure hx))
    filter_upwards [hA, hweq, hφeq, ae_restrict_mem hΩm] with x hA hw hφ hx
    have hx' := subset_closure hx
    apply mul_left_cancel₀ (hne x hx')
    linear_combination -hA - hw + v₂ x * hφ - μ.im * hu' x hx' - μ.re * hw' x hx'
  -- `K |v|² = 2 (μ₁ − Re μ) |v|² + 2 a(Dv₁, Dv₁) + 2 a(Dv₂, Dv₂)`
  set Q : (Fin N → EuclideanSpace ℝ (Fin N) → ℝ) → EuclideanSpace ℝ (Fin N) → ℝ :=
    fun D x => ∑ i, ∑ j, a x i j * D i x * D j x with hQ
  have hKZ : ∀ᵐ x ∂(volume.restrict Ω), strongOp a B (fun _ => 0) Z DZ D2Z x =
      2 * (μ₁ - μ.re) * Z x + 2 * Q Dv₁ x + 2 * Q Dv₂ x := by
    filter_upwards [hK1, hK2] with x h1 h2
    have e := sq_identity (a x) (fun i => B x i) (fun i => Dv₁ i x) (fun i => Dv₂ i x) (v₁ x)
      (v₂ x) (fun i j => D2v₁ i j x) (fun i j => D2v₂ i j x)
    simp only [strongOp] at h1 h2 ⊢
    simp only [hDZ, hD2Z]
    rw [e, h1, h2]
    simp only [Z, Q]
    ring
  obtain ⟨lam0, hlam0, hell⟩ := hset.2.2.2.2.1
  have hQnn : ∀ D : Fin N → EuclideanSpace ℝ (Fin N) → ℝ, ∀ x ∈ Ω,
      lam0 * ‖(WithLp.toLp 2 fun i => D i x : EuclideanSpace ℝ (Fin N))‖ ^ 2 ≤ Q D x :=
    fun D x hx => hell x hx _
  -- the maximum of `|v|²`
  obtain ⟨xm, hxm, hmax⟩ := (setting_isCompact_closure hset).exists_isMaxOn
    ⟨x₀, subset_closure hx₀⟩ hZc
  set M := Z xm with hM
  have hZle : ∀ x ∈ closure Ω, Z x ≤ M := fun x hx => hmax hx
  have hMpos : 0 < M := by
    have h0 : 0 < Z x₀ := by
      have hφ0 := hne x₀ (subset_closure hx₀)
      rcases hne0 with h | h
      · have : v₁ x₀ ≠ 0 := by simp only [v₁]; exact mul_ne_zero h (inv_ne_zero hφ0)
        have := mul_self_pos.2 this
        have := mul_self_nonneg (v₂ x₀)
        simp only [Z]; linarith
      · have : v₂ x₀ ≠ 0 := by simp only [v₂]; exact mul_ne_zero h (inv_ne_zero hφ0)
        have := mul_self_pos.2 this
        have := mul_self_nonneg (v₁ x₀)
        simp only [Z]; linarith
    exact h0.trans_le (hZle x₀ (subset_closure hx₀))
  -- Lemma 1.3.5 for `M − |v|²`
  have hW := GilbargTrudinger.Internal.GT98.HasW2pWeakDerivs.add_const
    (StrongMax.HasW2pWeakDerivs.const_mul hZ (-1)) hΩb.measure_lt_top.ne M
  have hW0 := lamlou_lem_1_3_5 hsetK hqN hW
    (continuousOn_const.mul hZc |>.add continuousOn_const)
    (fun i => continuousOn_const.mul (hDZc i))
    (fun x hx => by linarith [hZle x (subset_closure hx)])
    (by
      filter_upwards [hKZ, ae_restrict_mem hΩm] with x hx hxΩ
      have h1 := hQnn Dv₁ x hxΩ
      have h2 := hQnn Dv₂ x hxΩ
      have h3 : 0 ≤ Z x := add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)
      have h4 : 0 ≤ (μ₁ - μ.re) * Z x := mul_nonneg (by linarith) h3
      have e : -strongOp a B (fun _ => 0) (fun x => -1 * Z x + M) (fun i x => -1 * DZ i x)
          (fun i j x => -1 * D2Z i j x) x = strongOp a B (fun _ => 0) Z DZ D2Z x := by
        simp only [strongOp, zero_mul, add_zero, neg_one_mul, mul_neg, Finset.sum_neg_distrib]
        ring
      rw [e, hx]
      nlinarith [sq_nonneg ‖(WithLp.toLp 2 fun i => Dv₁ i x : EuclideanSpace ℝ (Fin N))‖,
        sq_nonneg ‖(WithLp.toLp 2 fun i => Dv₂ i x : EuclideanSpace ℝ (Fin N))‖])
    (fun x hx => by
      have hx' := frontier_subset_closure hx
      have hφx := hne x hx'
      have hb1 : ∑ i, p x i * Dv₁ i x = 0 := by
        have e : ∑ i, p x i * Dv₁ i x = (φ₁ x)⁻¹ * ∑ i, p x i * Du i x -
            u x * (φ₁ x)⁻¹ ^ 2 * ∑ i, p x i * Dφ i x := by
          simp only [hDv1, Finset.mul_sum, ← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun i _ => by ring
        have h1 : ∑ i, p x i * Du i x = -(p0 x * u x) := by linarith [hubc x hx]
        have h2 : ∑ i, p x i * Dφ i x = -(p0 x * φ₁ x) := by linarith [hφbc x hx]
        rw [e, h1, h2]
        field_simp
        ring
      have hb2 : ∑ i, p x i * Dv₂ i x = 0 := by
        have e : ∑ i, p x i * Dv₂ i x = (φ₁ x)⁻¹ * ∑ i, p x i * Dw i x -
            w x * (φ₁ x)⁻¹ ^ 2 * ∑ i, p x i * Dφ i x := by
          simp only [hDv2, Finset.mul_sum, ← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun i _ => by ring
        have h1 : ∑ i, p x i * Dw i x = -(p0 x * w x) := by linarith [hwbc x hx]
        have h2 : ∑ i, p x i * Dφ i x = -(p0 x * φ₁ x) := by linarith [hφbc x hx]
        rw [e, h1, h2]
        field_simp
        ring
      have e : ∑ i, p x i * (-1 * DZ i x) + 0 * (-1 * Z x + M) =
          -(2 * v₁ x * ∑ i, p x i * Dv₁ i x + 2 * v₂ x * ∑ i, p x i * Dv₂ i x) := by
        simp only [hDZ, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
        simp only [zero_mul, add_zero]
        exact Finset.sum_congr rfl fun i _ => by ring
      rw [e, hb1, hb2]
      simp)
    (sInf_image_eq_zero (continuousOn_const.mul hZc |>.add continuousOn_const)
      (fun x hx => by linarith [hZle x (subset_closure hx)]) hxm (by simp [M]))
  have hZM : ∀ x ∈ Ω, Z x = M := fun x hx => by
    have := hW0 x (subset_closure hx)
    change -1 * Z x + M = 0 at this
    linarith
  -- consequences: `Re μ = μ₁` and `D v = 0`
  have hKZ0 := strongOp_ae_eq_of_eqOn_const (a := a) (b := B) (c := fun _ => 0) hΩo hΩb hZ hZM
  have hnb : (ae (volume.restrict Ω)).NeBot :=
    ae_restrict_neBot.2 (hΩo.measure_pos volume ⟨x₀, hx₀⟩).ne'
  have hall : ∀ᵐ x ∂(volume.restrict Ω), (μ₁ - μ.re) * M = 0 ∧ Q Dv₁ x = 0 ∧ Q Dv₂ x = 0 := by
    filter_upwards [hKZ, hKZ0, ae_restrict_mem hΩm] with x h1 h2 hxΩ
    rw [h2, hZM x hxΩ] at h1
    have q1 := hQnn Dv₁ x hxΩ
    have q2 := hQnn Dv₂ x hxΩ
    have n1 : 0 ≤ lam0 * ‖(WithLp.toLp 2 fun i => Dv₁ i x : EuclideanSpace ℝ (Fin N))‖ ^ 2 :=
      by positivity
    have n2 : 0 ≤ lam0 * ‖(WithLp.toLp 2 fun i => Dv₂ i x : EuclideanSpace ℝ (Fin N))‖ ^ 2 :=
      by positivity
    have h4 : 0 ≤ (μ₁ - μ.re) * M := mul_nonneg (by linarith) hMpos.le
    refine ⟨by linarith, by linarith, by linarith⟩
  obtain ⟨x₁, hx₁, -, -⟩ := hall.exists
  have hreq : μ.re = μ₁ := by
    rcases mul_eq_zero.1 hx₁ with h | h
    · linarith
    · exact absurd h hMpos.ne'
  -- `D vₖ = 0` and `D² vₖ = 0` a.e., hence `K vₖ = 0`
  have hD0 : ∀ (D : Fin N → EuclideanSpace ℝ (Fin N) → ℝ),
      (∀ᵐ x ∂(volume.restrict Ω), Q D x = 0) → ∀ i, D i =ᵐ[volume.restrict Ω] 0 := by
    intro D hD i
    filter_upwards [hD, ae_restrict_mem hΩm] with x hx hxΩ
    have h1 := hQnn D x hxΩ
    rw [hx] at h1
    have h2 : ‖(WithLp.toLp 2 fun i => D i x : EuclideanSpace ℝ (Fin N))‖ = 0 := by
      have := mul_nonpos_iff.1 (h1.trans_eq (by ring) : lam0 *
        ‖(WithLp.toLp 2 fun i => D i x : EuclideanSpace ℝ (Fin N))‖ ^ 2 ≤ 0)
      rcases this with ⟨-, h⟩ | ⟨h, -⟩
      · exact pow_eq_zero_iff (n := 2) (by norm_num) |>.1 (le_antisymm h (by positivity))
      · exact absurd h (not_le.2 hlam0)
    have := congrArg (fun ξ : EuclideanSpace ℝ (Fin N) => ξ i) (norm_eq_zero.1 h2)
    simpa using this
  have hK0 : ∀ {v : EuclideanSpace ℝ (Fin N) → ℝ} {Dv : Fin N → EuclideanSpace ℝ (Fin N) → ℝ}
      {D2v : Fin N → Fin N → EuclideanSpace ℝ (Fin N) → ℝ}, HasW2pWeakDerivs Ω q v Dv D2v →
      (∀ i, Dv i =ᵐ[volume.restrict Ω] 0) →
      ∀ᵐ x ∂(volume.restrict Ω), strongOp a B (fun _ => 0) v Dv D2v x = 0 := by
    intro v Dv D2v hv hDv
    have hD2 : ∀ i j, D2v i j =ᵐ[volume.restrict Ω] 0 := fun i j =>
      ((hasWeakLineDerivOn_D2u (Ω := ⟨Ω, hΩo⟩) hv i j).congr_ae (hDv i)).ae_eq
        TauCeti.hasWeakLineDerivOn_zero
    filter_upwards [ae_all_iff.2 hDv, ae_all_iff.2 fun i => ae_all_iff.2 (hD2 i)] with x h1 h2
    simp [strongOp, h1, h2]
  have hv10 := hK0 hv1 (hD0 Dv₁ (hall.mono fun x hx => hx.2.1))
  have hv20 := hK0 hv2 (hD0 Dv₂ (hall.mono fun x hx => hx.2.2))
  have him : ∀ᵐ x ∂(volume.restrict Ω), μ.im * μ.im * M = 0 := by
    filter_upwards [hK1, hK2, hv10, hv20, ae_restrict_mem hΩm] with x h1 h2 h3 h4 hxΩ
    rw [h3, hreq, sub_self, zero_mul, zero_add] at h1
    rw [h4, hreq, sub_self, zero_mul, add_zero] at h2
    rw [← hZM x hxΩ]
    simp only [Z]
    linear_combination (μ.im * v₂ x) * h1.symm - (μ.im * v₁ x) * h2.symm
  obtain ⟨x₂, hx₂⟩ := him.exists
  have himz : μ.im = 0 := by
    rcases mul_eq_zero.1 hx₂ with h | h
    · exact mul_self_eq_zero.1 h
    · exact absurd h hMpos.ne'
  exact Complex.ext (by simp [hreq]) (by simp [himz])

end ReactionDiffusionLib.LamLou.Internal.PrincipalEigen

end
