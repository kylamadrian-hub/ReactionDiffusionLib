/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.LamLou.Internal.Ch02Large.Assembly
public import ReactionDiffusionLib.LamLou.Ch02.IsPeriodicParabolicPrincipalEigenvalue
import ReactionDiffusionLib.LamLou.Internal.Ch02Adj2.Adjoint
import ReactionDiffusionLib.LamLou.Internal.Ch02Adj2.DerivD
import ReactionDiffusionLib.LamLou.Internal.Ch02Large.Coercive
import ReactionDiffusionLib.LamLou.Internal.Ch02Large.LamBound
import ReactionDiffusionLib.LamLou.Internal.Ch02Large.TimeLarge
import ReactionDiffusionLib.LamLou.Internal.Ch02Reg.Lem2210Aux
import ReactionDiffusionLib.LamLou.Internal.Ch02Reg.Lem221Mass

/-!
# Monotonicity of `λ₁(d)` for large diffusion (internal)

Lam–Lou, Remark 2.2.12 (p. 45). For `c` continuous
on `Ω̄ × ℝ` and `1`-periodic in `t`, the principal eigenvalue `λ₁(d)` of
`φ_t − d Δφ − c φ = λ φ` (Neumann, periodic) is nondecreasing for large `d`
(`monotoneOn_lam_large`). By the derivative formula `λ₁'(d) = ∫∫ ∇φ·∇ψ / ∫∫ φ ψ`
(`Ch02Adj2.exists_hasDerivAt_lam`) it suffices that `∫∫ ∇φ·∇ψ ≥ 0` for large `d`
(`eventually_grad_nonneg`):

* if `Q = ∫∫ (c − c̄)² > 0` (`c̄ = ⨍_Ω c`), by `grad_lower`, the coercivity bound
  `κ b(0) ≤ d ‖∇ψ‖` (`coercive`), the time estimate (`eventually_time_est`), `dev_bound` and
  `integral_sq_le_savg` (`eventually_grad_nonneg_pos`);
* if `Q = 0`, then `c = c̄(t)` a.e., the energy identity gives `d ‖∇φ‖² ≤ 2 M C_P ‖∇φ‖²`, so
  `∇φ = 0` a.e. for `d > 2 M C_P` and `∫∫ ∇φ·∇ψ = 0` (`grad_eq_zero_of_Q`).

Only the continuity of `c` is used.

## Main statements

* `ReactionDiffusionLib.LamLou.Internal.Ch02Large.eventually_grad_nonneg`
* `ReactionDiffusionLib.LamLou.Internal.Ch02Large.monotoneOn_lam_large`
-/

public section

noncomputable section

namespace ReactionDiffusionLib.LamLou.Internal.Ch02Large

open MeasureTheory Set Filter Topology TauCeti TauCeti.PDE TopologicalSpace
  ReactionDiffusionLib.LamLou.Internal.Ch02Reg ReactionDiffusionLib.LamLou.Internal.Ch02Adj2
open scoped ENNReal NNReal

variable {N : ℕ}

set_option hygiene false in
local notation "E" => EuclideanSpace ℝ (Fin N)

attribute [local instance] volume_isAddHaarMeasure_prod

variable {Ω : Set E} {O : Opens (E × ℝ)} {φ : E × ℝ → ℝ} {Dφ : E × ℝ → E →L[ℝ] ℝ}
  {φxx : Fin N → Fin N → E × ℝ → ℝ} {φt : E × ℝ → ℝ}

/-- **The case `Q = 0`**: if `∫∫ (c − c̄)² = 0`, then `∇φ = 0` a.e. for `d > 2 M C_P`, so
`∫∫ ∇φ·∇ψ = 0` for every `ψ`. -/
theorem grad_eq_zero_of_Q (hΩ : IsSmoothConnectedDomain Ω) (hφ : PerData Ω O φ Dφ φxx φt)
    (hφpos : ∀ X ∈ closure Ω ×ˢ Icc (0 : ℝ) 1, 0 < φ X) (Dψ : E × ℝ → E →L[ℝ] ℝ)
    {c : E × ℝ → ℝ} (hcc : ContinuousOn c (closure Ω ×ˢ Icc 0 1)) {d ℓ : ℝ}
    (hφeq : ∀ᵐ X ∂(volume.restrict (Ω ×ˢ Ioo 0 1)),
      φt X - ∑ i, d * φxx i i X - c X * φ X = ℓ * φ X)
    {M : ℝ} (hM : ∀ X ∈ closure Ω ×ˢ Icc 0 1, |c X| ≤ M) (hℓ : |ℓ| ≤ M) {CP : ℝ}
    (hCP : ∀ (f : E → ℝ) (Df : E → E →L[ℝ] ℝ), ContinuousOn f (closure Ω) →
      ContinuousOn Df (closure Ω) → (∀ x ∈ Ω, HasFDerivAt f (Df x) x) →
      ∫ x in Ω, (f x - ⨍ y in Ω, f y) ^ 2 ≤
        CP * ∫ x in Ω, ∑ i, (Df x (EuclideanSpace.single i 1)) ^ 2)
    (hQ : ∫ X in Ω ×ˢ Ioo (0 : ℝ) 1, (c X - savg Ω c X.2) ^ 2 = 0) (hd : 2 * M * CP < d) :
    ∫ X in Ω ×ˢ Ioo (0 : ℝ) 1,
      ∑ i, Dφ X (EuclideanSpace.single i 1) * Dψ X (EuclideanSpace.single i 1) = 0 := by
  have hΩo := hΩ.isOpen
  have hΩb := hΩ.isBounded
  have hQm : MeasurableSet (Ω ×ˢ Ioo (0 : ℝ) 1) := hΩo.measurableSet.prod measurableSet_Ioo
  have hcs := continuousOn_dev hΩo hΩb hcc
  have hae : ∀ᵐ X ∂(volume.restrict (Ω ×ˢ Ioo 0 1)), c X = savg Ω c X.2 := by
    have h := (integral_eq_zero_iff_of_nonneg (fun X => sq_nonneg (c X - savg Ω c X.2))
      (integrableOn_cyl_of_continuousOn hΩb (hcs.pow 2))).1 hQ
    filter_upwards [h] with X hX
    have h1 : (c X - savg Ω c X.2) ^ 2 = 0 := hX
    have h2 := (pow_eq_zero_iff two_ne_zero).1 h1
    linarith
  have hen := energy_dev hΩ hφ hφpos hcc hφeq
  have hφs := continuousOn_dev hΩo hΩb hφ.cont
  have hsa := continuousOn_savg hΩo hΩb hφ.cont
  have hca := continuousOn_savg hΩo hΩb hcc
  have hcl : ContinuousOn (fun X => c X + ℓ) (closure Ω ×ˢ Icc 0 1) :=
    hcc.add continuousOn_const
  have hsa' : ContinuousOn (fun X : E × ℝ => savg Ω φ X.2) (closure Ω ×ˢ Icc 0 1) :=
    hsa.comp continuous_snd.continuousOn fun _ hX => hX.2
  have hzero : ∫ X in Ω ×ˢ Ioo (0 : ℝ) 1,
      (c X + ℓ) * savg Ω φ X.2 * (φ X - savg Ω φ X.2) = 0 := by
    have h0 := integral_tweight_dev hΩ hφ.cont (w := fun t => (savg Ω c t + ℓ) * savg Ω φ t)
      ((hca.add continuousOn_const).mul hsa)
    refine Eq.trans (integral_congr_ae ?_) h0
    filter_upwards [hae] with X hX
    rw [hX]
  have i1 : IntegrableOn (fun X => (c X + ℓ) * (φ X - savg Ω φ X.2) ^ 2)
      (Ω ×ˢ Ioo (0 : ℝ) 1) := integrableOn_cyl_of_continuousOn hΩb (hcl.mul (hφs.pow 2))
  have i2 : IntegrableOn (fun X => (c X + ℓ) * savg Ω φ X.2 * (φ X - savg Ω φ X.2))
      (Ω ×ˢ Ioo (0 : ℝ) 1) := integrableOn_cyl_of_continuousOn hΩb ((hcl.mul hsa').mul hφs)
  have hsplit : ∫ X in Ω ×ˢ Ioo (0 : ℝ) 1, (c X + ℓ) * φ X * (φ X - savg Ω φ X.2) =
      (∫ X in Ω ×ˢ Ioo (0 : ℝ) 1, (c X + ℓ) * (φ X - savg Ω φ X.2) ^ 2) +
        ∫ X in Ω ×ˢ Ioo (0 : ℝ) 1, (c X + ℓ) * savg Ω φ X.2 * (φ X - savg Ω φ X.2) := by
    rw [← integral_add i1 i2]
    exact setIntegral_congr_fun hQm fun X _ => by ring
  have hle : ∫ X in Ω ×ˢ Ioo (0 : ℝ) 1, (c X + ℓ) * (φ X - savg Ω φ X.2) ^ 2 ≤
      2 * M * ∫ X in Ω ×ˢ Ioo (0 : ℝ) 1, (φ X - savg Ω φ X.2) ^ 2 := by
    rw [← integral_const_mul]
    refine setIntegral_mono_on i1
      (integrableOn_cyl_of_continuousOn hΩb (continuousOn_const.mul (hφs.pow 2))) hQm
      fun X hX => mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    have h1 := hM X ⟨subset_closure hX.1, Ioo_subset_Icc_self hX.2⟩
    have h2 := le_abs_self (c X)
    have h3 := le_abs_self ℓ
    linarith
  have hY := integral_dev_sq_le hφ hCP
  have hM0 : 0 ≤ M := (abs_nonneg ℓ).trans hℓ
  have hG2 : ContinuousOn (fun X => ∑ i, (Dφ X (EuclideanSpace.single i 1)) ^ 2)
      (closure Ω ×ˢ Icc 0 1) :=
    continuousOn_finsetSum _ fun i _ => (hφ.contDi i).pow 2
  obtain ⟨Xφ, hXd⟩ : ∃ X, ∫ X in Ω ×ˢ Ioo (0 : ℝ) 1,
      ∑ i, (Dφ X (EuclideanSpace.single i 1)) ^ 2 = X := ⟨_, rfl⟩
  have hX0 : 0 ≤ Xφ := hXd ▸ integral_nonneg fun X =>
    Finset.sum_nonneg fun i _ => sq_nonneg (Dφ X (EuclideanSpace.single i 1))
  rw [hXd] at hen hY
  have hXφ : Xφ = 0 := by
    rw [hsplit, hzero, add_zero] at hen
    have h1 := mul_le_mul_of_nonneg_left hY (by positivity : (0 : ℝ) ≤ 2 * M)
    nlinarith
  rw [hXφ] at hXd
  have hae2 := (integral_eq_zero_iff_of_nonneg (fun X => Finset.sum_nonneg fun i _ =>
    sq_nonneg (Dφ X (EuclideanSpace.single i 1)))
    (integrableOn_cyl_of_continuousOn hΩb hG2)).1 hXd
  rw [integral_congr_ae (g := fun _ => (0 : ℝ)) ?_, integral_zero]
  filter_upwards [hae2] with X hX
  have hX' : ∑ i, (Dφ X (EuclideanSpace.single i 1)) ^ 2 = 0 := hX
  have hi := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => sq_nonneg _).1 hX'
  exact Finset.sum_eq_zero fun i hi' => by
    rw [(pow_eq_zero_iff two_ne_zero).1 (hi i hi'), zero_mul]

/-- The final real-number estimate of `eventually_grad_nonneg_pos`. -/
theorem alg_large {d M CP e4 V κ η K0 a0 b0 x Y Et Φ G : ℝ} (hd0 : 0 < d) (hM0 : 0 ≤ M)
    (hCP0 : 0 ≤ CP) (he4p : 0 < e4) (hV0 : 0 ≤ V) (hη0 : 0 < η) (ha0 : 0 < a0) (hb0 : 0 < b0)
    (hx0 : 0 ≤ x) (hY0 : 0 ≤ Y) (hΦ0 : 0 ≤ Φ) (hK0 : 4 * √e4 * √V * √CP = K0)
    (hηK : η * K0 ≤ κ / (2 * e4)) (h3 : 8 * M * CP * e4 * e4 ≤ d) (h6' : 4 * M ^ 2 * CP ≤ d * η)
    (hco : κ * b0 ≤ d * x) (hT : Et ≤ η ^ 2 * Φ) (hdev : d ^ 2 * Y ≤ 4 * M ^ 2 * CP ^ 2 * Φ)
    (hΦ : Φ ≤ 4 * e4 * a0 ^ 2 * V)
    (hlow : d * (a0 / b0 / e4) * x ^ 2 - 4 * M * (e4 * (a0 / b0)) * CP * x ^ 2 -
      (2 * M * √Y + √Et) * √CP * x ≤ d * G) : 0 ≤ G := by
  have sΦ : √Φ ≤ 2 * a0 * √e4 * √V := by
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    have e : (2 * a0 * √e4 * √V) ^ 2 = 4 * e4 * a0 ^ 2 * V := by
      rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt he4p.le, Real.sq_sqrt hV0]; ring
    rw [e]; exact hΦ
  have sE : √Et ≤ η * √Φ := by
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    rw [mul_pow, Real.sq_sqrt hΦ0]; exact hT
  have sY : d * √Y ≤ 2 * M * CP * √Φ := by
    have e1 : (d * √Y) ^ 2 = d ^ 2 * Y := by rw [mul_pow, Real.sq_sqrt hY0]
    have e2 : (2 * M * CP * √Φ) ^ 2 = 4 * M ^ 2 * CP ^ 2 * Φ := by
      rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt hΦ0]; ring
    have h := Real.sqrt_le_sqrt (show (d * √Y) ^ 2 ≤ (2 * M * CP * √Φ) ^ 2 by
      rw [e1, e2]; exact hdev)
    rwa [Real.sqrt_sq (by positivity), Real.sqrt_sq (by positivity)] at h
  have sY2 : 2 * M * √Y ≤ η * √Φ := by
    have h : d * (2 * M * √Y) ≤ d * (η * √Φ) :=
      calc d * (2 * M * √Y) = 2 * M * (d * √Y) := by ring
        _ ≤ 2 * M * (2 * M * CP * √Φ) := mul_le_mul_of_nonneg_left sY (by positivity)
        _ = 4 * M ^ 2 * CP * √Φ := by ring
        _ ≤ d * η * √Φ := mul_le_mul_of_nonneg_right h6' (Real.sqrt_nonneg _)
        _ = d * (η * √Φ) := by ring
    exact le_of_mul_le_mul_left h hd0
  have hTb : (2 * M * √Y + √Et) * √CP ≤ a0 * κ / (2 * e4) :=
    calc (2 * M * √Y + √Et) * √CP ≤ (η * √Φ + η * √Φ) * √CP :=
          mul_le_mul_of_nonneg_right (add_le_add sY2 sE) (Real.sqrt_nonneg _)
      _ = 2 * η * √CP * √Φ := by ring
      _ ≤ 2 * η * √CP * (2 * a0 * √e4 * √V) :=
          mul_le_mul_of_nonneg_left sΦ (by positivity)
      _ = a0 * (η * K0) := by rw [← hK0]; ring
      _ ≤ a0 * (κ / (2 * e4)) := mul_le_mul_of_nonneg_left hηK ha0.le
      _ = a0 * κ / (2 * e4) := by ring
  have hL : a0 * κ / (2 * e4) ≤
      d * (a0 / b0 / e4) / 2 * x :=
    calc a0 * κ / (2 * e4) =
          a0 * (κ * b0) / (2 * b0 * e4) := by
          field_simp
      _ ≤ a0 * (d * x) / (2 * b0 * e4) := by gcongr
      _ = d * (a0 / b0 / e4) / 2 * x := by field_simp
  have hK : 4 * M * (e4 * (a0 / b0)) * CP ≤
      d * (a0 / b0 / e4) / 2 := by
    have hr := div_pos ha0 hb0
    calc 4 * M * (e4 * (a0 / b0)) * CP =
          8 * M * CP * e4 * e4 * (a0 / b0 / e4) / 2 := by
          field_simp; ring
      _ ≤ d * (a0 / b0 / e4) / 2 := by gcongr
  have ha := mul_le_mul_of_nonneg_right hK (sq_nonneg x)
  have hb := mul_nonneg hx0 (sub_nonneg.2 (hTb.trans hL))
  have hfin : d * 0 ≤ d * G := by linear_combination hlow + ha + hb
  exact le_of_mul_le_mul_left hfin hd0

/-- **`∫∫ ∇φ·∇ψ ≥ 0` for large `d`, spatially heterogeneous case** (`Q > 0`). -/
theorem eventually_grad_nonneg_pos (hΩ : IsSmoothConnectedDomain Ω) {c : E × ℝ → ℝ}
    (hcc : ContinuousOn c (closure Ω ×ˢ Icc 0 1)) (hc01 : ∀ x ∈ closure Ω, c (x, 0) = c (x, 1))
    {M : ℝ} (hM : ∀ X ∈ closure Ω ×ˢ Icc 0 1, |c X| ≤ M)
    (hQ : 0 < ∫ X in Ω ×ˢ Ioo (0 : ℝ) 1, (c X - savg Ω c X.2) ^ 2) :
    ∃ D : ℝ, 0 < D ∧ ∀ d : ℝ, D ≤ d → ∀ (O : Opens (E × ℝ)) (φ ψ : E × ℝ → ℝ)
      (Dφ Dψ : E × ℝ → E →L[ℝ] ℝ) (φxx ψxx : Fin N → Fin N → E × ℝ → ℝ) (φt ψt : E × ℝ → ℝ)
      (ℓ : ℝ), PerData Ω O φ Dφ φxx φt → PerData Ω O ψ Dψ ψxx ψt →
      (∀ X ∈ closure Ω ×ˢ Icc (0 : ℝ) 1, 0 < φ X) →
      (∀ X ∈ closure Ω ×ˢ Icc (0 : ℝ) 1, 0 < ψ X) → |ℓ| ≤ M →
      (∀ᵐ X ∂(volume.restrict (Ω ×ˢ Ioo 0 1)),
        φt X - ∑ i, d * φxx i i X - c X * φ X = ℓ * φ X) →
      (∀ᵐ X ∂(volume.restrict (Ω ×ˢ Ioo 0 1)),
        -ψt X - ∑ i, d * ψxx i i X - c X * ψ X = ℓ * ψ X) →
      0 ≤ ∫ X in Ω ×ˢ Ioo (0 : ℝ) 1,
        ∑ i, Dφ X (EuclideanSpace.single i 1) * Dψ X (EuclideanSpace.single i 1) := by
  obtain ⟨x₀, hx₀⟩ := hΩ.nonempty
  have hM0 : 0 ≤ M :=
    (abs_nonneg _).trans (hM (x₀, 0) ⟨subset_closure hx₀, left_mem_Icc.2 zero_le_one⟩)
  obtain ⟨κ, hκ, D1, -, hcoer⟩ := coercive hΩ hcc hc01 hM hQ
  obtain ⟨CP, hCP0, hCP⟩ := exists_poincare_C1 hΩ
  obtain ⟨V, hV⟩ : ∃ V, volume.real (Ω ×ˢ Ioo (0 : ℝ) 1) = V := ⟨_, rfl⟩
  have hV0 : 0 ≤ V := hV ▸ measureReal_nonneg
  obtain ⟨e4, he4⟩ : ∃ e, Real.exp (4 * M) = e := ⟨_, rfl⟩
  have he4p : 0 < e4 := he4 ▸ Real.exp_pos _
  obtain ⟨K0, hK0⟩ : ∃ K, 4 * √e4 * √V * √CP = K := ⟨_, rfl⟩
  have hK00 : 0 ≤ K0 := hK0 ▸ by positivity
  obtain ⟨η, hη⟩ : ∃ η, κ / (2 * e4 * (K0 + 1)) = η := ⟨_, rfl⟩
  have hη0 : 0 < η := hη ▸ by positivity
  have hηK : η * K0 ≤ κ / (2 * e4) := by
    rw [← hη, div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_pos hκ he4p]
  obtain ⟨Dt, -, htime⟩ := eventually_time_est hΩ hcc hc01 hM (ε := η ^ 2) (by positivity)
  refine ⟨max (max D1 Dt) (max (8 * M * CP * e4 * e4)
    (max (4 * M ^ 2 * CP / η) (max (4 * M * CP) 1))), ?_, ?_⟩
  · exact lt_of_lt_of_le one_pos
      (le_max_of_le_right (le_max_of_le_right (le_max_of_le_right (le_max_right _ _))))
  intro d hd O φ ψ Dφ Dψ φxx ψxx φt ψt ℓ hφ hψ hφpos hψpos hℓ hφeq hψeq
  simp only [max_le_iff] at hd
  obtain ⟨⟨h1, h2⟩, h3, h6, h5, h7⟩ := hd
  have hd0 : 0 < d := by linarith
  have hdM : 16 * M ^ 2 * CP ^ 2 ≤ d ^ 2 := by
    have := pow_le_pow_left₀ (by positivity) h5 2
    nlinarith
  have hlow := grad_lower hΩ hφ hφpos hψ hψpos hcc hφeq hψeq hM hℓ hCP0 hCP hd0
  have hco := hcoer d h1 O ψ Dψ ψxx ψt ℓ hψ hψpos hℓ hψeq
  have hT := htime d h2 O φ Dφ φxx φt ℓ hφ hφpos hℓ hφeq
  have hdev := dev_bound hΩ hφ hφpos hcc hφeq hM hℓ hCP0 hCP
  have hΦ := integral_sq_le_savg hΩ hφ hφpos hcc hφeq hM hℓ hCP0 hCP hd0 hdM
    (left_mem_Icc.2 zero_le_one)
  rw [hV, he4] at hΦ
  rw [he4] at hlow
  have ha0 := savg_pos hΩ hφ hφpos (left_mem_Icc.2 zero_le_one)
  have hb0 := savg_pos hΩ hψ hψpos (left_mem_Icc.2 zero_le_one)
  obtain ⟨X, hX⟩ : ∃ X, ∫ X in Ω ×ˢ Ioo (0 : ℝ) 1,
      ∑ i, (Dψ X (EuclideanSpace.single i 1)) ^ 2 = X := ⟨_, rfl⟩
  have hX0 : 0 ≤ X := hX ▸ integral_nonneg fun X =>
    Finset.sum_nonneg fun i _ => sq_nonneg (Dψ X (EuclideanSpace.single i 1))
  obtain ⟨Y, hY⟩ : ∃ Y, ∫ X in Ω ×ˢ Ioo (0 : ℝ) 1, (φ X - savg Ω φ X.2) ^ 2 = Y := ⟨_, rfl⟩
  have hY0 : 0 ≤ Y := hY ▸ integral_nonneg fun X => sq_nonneg _
  obtain ⟨Et, hE⟩ : ∃ Et, ∫ X in Ω ×ˢ Ioo (0 : ℝ) 1, (φt X - sder Ω c ℓ φ X.2) ^ 2 = Et :=
    ⟨_, rfl⟩
  obtain ⟨Φ, hΦd⟩ : ∃ Φ, ∫ X in Ω ×ˢ Ioo (0 : ℝ) 1, φ X ^ 2 = Φ := ⟨_, rfl⟩
  have hΦ0 : 0 ≤ Φ := hΦd ▸ integral_nonneg fun X => sq_nonneg _
  obtain ⟨G, hG⟩ : ∃ G, ∫ X in Ω ×ˢ Ioo (0 : ℝ) 1,
      ∑ i, Dφ X (EuclideanSpace.single i 1) * Dψ X (EuclideanSpace.single i 1) = G := ⟨_, rfl⟩
  rw [hX, hY, hE, hG] at hlow
  rw [hX] at hco
  rw [hE, hΦd] at hT
  rw [hY, hΦd] at hdev
  rw [hΦd] at hΦ
  rw [hG]
  obtain ⟨x, hx⟩ : ∃ x, √X = x := ⟨_, rfl⟩
  have hx0 : 0 ≤ x := hx ▸ Real.sqrt_nonneg _
  have hXx : X = x ^ 2 := by rw [← hx, Real.sq_sqrt hX0]
  rw [hx] at hlow hco
  rw [hXx] at hlow
  have h6' : 4 * M ^ 2 * CP ≤ d * η := (div_le_iff₀ hη0).1 h6
  exact alg_large hd0 hM0 hCP0 he4p hV0 hη0 ha0 hb0 hx0 hY0 hΦ0 hK0 hηK h3 h6' hco hT hdev
    hΦ hlow

/-- **`∫∫ ∇φ·∇ψ ≥ 0` for large `d`** (continuous `c` with `c(·, 0) = c(·, 1)`, `|c| ≤ M`): for
every positive principal and adjoint eigenfunction pair with eigenvalue `|ℓ| ≤ M`. -/
theorem eventually_grad_nonneg (hΩ : IsSmoothConnectedDomain Ω) {c : E × ℝ → ℝ}
    (hcc : ContinuousOn c (closure Ω ×ˢ Icc 0 1)) (hc01 : ∀ x ∈ closure Ω, c (x, 0) = c (x, 1))
    {M : ℝ} (hM : ∀ X ∈ closure Ω ×ˢ Icc 0 1, |c X| ≤ M) :
    ∃ D : ℝ, 0 < D ∧ ∀ d : ℝ, D ≤ d → ∀ (O : Opens (E × ℝ)) (φ ψ : E × ℝ → ℝ)
      (Dφ Dψ : E × ℝ → E →L[ℝ] ℝ) (φxx ψxx : Fin N → Fin N → E × ℝ → ℝ) (φt ψt : E × ℝ → ℝ)
      (ℓ : ℝ), PerData Ω O φ Dφ φxx φt → PerData Ω O ψ Dψ ψxx ψt →
      (∀ X ∈ closure Ω ×ˢ Icc (0 : ℝ) 1, 0 < φ X) →
      (∀ X ∈ closure Ω ×ˢ Icc (0 : ℝ) 1, 0 < ψ X) → |ℓ| ≤ M →
      (∀ᵐ X ∂(volume.restrict (Ω ×ˢ Ioo 0 1)),
        φt X - ∑ i, d * φxx i i X - c X * φ X = ℓ * φ X) →
      (∀ᵐ X ∂(volume.restrict (Ω ×ˢ Ioo 0 1)),
        -ψt X - ∑ i, d * ψxx i i X - c X * ψ X = ℓ * ψ X) →
      0 ≤ ∫ X in Ω ×ˢ Ioo (0 : ℝ) 1,
        ∑ i, Dφ X (EuclideanSpace.single i 1) * Dψ X (EuclideanSpace.single i 1) := by
  rcases (integral_nonneg fun X => sq_nonneg (c X - savg Ω c X.2) :
      (0 : ℝ) ≤ ∫ X in Ω ×ˢ Ioo (0 : ℝ) 1, (c X - savg Ω c X.2) ^ 2).lt_or_eq with hQ | hQ
  · exact eventually_grad_nonneg_pos hΩ hcc hc01 hM hQ
  · obtain ⟨x₀, hx₀⟩ := hΩ.nonempty
    have hM0 : 0 ≤ M :=
      (abs_nonneg _).trans (hM (x₀, 0) ⟨subset_closure hx₀, left_mem_Icc.2 zero_le_one⟩)
    obtain ⟨CP, hCP0, hCP⟩ := exists_poincare_C1 hΩ
    refine ⟨2 * M * CP + 1, by positivity, ?_⟩
    intro d hd O φ ψ Dφ Dψ φxx ψxx φt ψt ℓ hφ _ hφpos _ hℓ hφeq _
    exact (grad_eq_zero_of_Q hΩ hφ hφpos Dψ hcc hφeq hM hℓ hCP hQ.symm (by linarith)).ge

/-- **Lam–Lou, Remark 2.2.12 (internal form)**: for `c` continuous on `Ω̄ × ℝ` and `1`-periodic
in `t`, the principal eigenvalue `λ₁(d)` is nondecreasing on `(d₀, ∞)` for some `d₀ > 0`. -/
theorem monotoneOn_lam_large (hN : 0 < N) (hΩ : IsSmoothConnectedDomain Ω) {c : E × ℝ → ℝ}
    (hc : ContinuousOn c (closure Ω ×ˢ univ))
    (hcper : ∀ x ∈ closure Ω, ∀ t : ℝ, c (x, t + 1) = c (x, t)) {lam : ℝ → ℝ}
    (hlam : ∀ d : ℝ, 0 < d → IsPeriodicParabolicPrincipalEigenvalue Ω 1
      (fun _ => d • (1 : Matrix (Fin N) (Fin N) ℝ)) 0 c (fun X => -inwardUnitNormal Ω X.1) 0
      (lam d)) :
    ∃ d₀ : ℝ, 0 < d₀ ∧ MonotoneOn lam (Ioi d₀) := by
  have hcc : ContinuousOn c (closure Ω ×ˢ Icc 0 1) :=
    hc.mono (prod_mono subset_rfl (subset_univ _))
  have hc01 : ∀ x ∈ closure Ω, c (x, 0) = c (x, 1) := fun x hx => by
    simpa using (hcper x hx 0).symm
  obtain ⟨M, hM⟩ := (hΩ.isBounded.isCompact_closure.prod isCompact_Icc).exists_bound_of_continuousOn
    hcc
  have hM' : ∀ X ∈ closure Ω ×ˢ Icc 0 1, |c X| ≤ M := fun X hX => by
    simpa only [Real.norm_eq_abs] using hM X hX
  obtain ⟨D, hD, hG⟩ := eventually_grad_nonneg hΩ hcc hc01 hM'
  have hd : ∀ d ∈ Ioi D, ∃ D' : ℝ, 0 ≤ D' ∧ HasDerivAt lam D' d := fun d hdD => by
    have hd0 : 0 < d := hD.trans hdD
    obtain ⟨φ, ψ, Dφ, Dψ, φxx, ψxx, φt, ψt, hφD, hψD, hφpos, hψpos, hφeq, hψeq, hder⟩ :=
      exists_hasDerivAt_lam hN hΩ hc hcper hlam hd0
    have hℓ := abs_ell_le hΩ hφD hφpos hcc hφeq hM'
    refine ⟨_, div_nonneg (hG d (le_of_lt hdD) _ φ ψ Dφ Dψ φxx ψxx φt ψt _ hφD hψD hφpos hψpos
      hℓ hφeq hψeq) (integral_pos_of_pos hΩ (hφD.cont.mul hψD.cont) fun X hX =>
        mul_pos (hφpos X hX) (hψpos X hX)).le, hder⟩
  refine ⟨D, hD, monotoneOn_of_deriv_nonneg (convex_Ioi D) (fun d hdD => ?_) ?_ ?_⟩
  · obtain ⟨D', -, h⟩ := hd d hdD
    exact h.continuousAt.continuousWithinAt
  · rw [interior_Ioi]
    intro d hdD
    obtain ⟨D', -, h⟩ := hd d hdD
    exact h.differentiableAt.differentiableWithinAt
  · rw [interior_Ioi]
    intro d hdD
    obtain ⟨D', hD', h⟩ := hd d hdD
    rw [h.deriv]
    exact hD'

end ReactionDiffusionLib.LamLou.Internal.Ch02Large

end
