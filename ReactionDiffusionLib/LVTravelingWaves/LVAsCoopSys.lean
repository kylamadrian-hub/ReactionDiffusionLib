/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.LVTravelingWaves.LVWaveEntireDefs
public import ReactionDiffusionLib.Foundations.SharedDefs.MetzlerIrreducibleJacobian
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Normed.Group.Constructions
import ReactionDiffusionLib.LVTravelingWaves.LVWaveSpeedTailBounds

/-!
# The Lotka–Volterra wave system as a cooperative system

With `W = 1 − V` the travelling-wave system `U'' + cU' + U(1 − U − aV) = 0`,
`dV'' + cV' + rV(1 − V − bU) = 0` becomes the cooperative system
`U'' + cU' + F₁(U, W) = 0`, `dW'' + cW' + F₂(U, W) = 0` with

    F₁(U, W) = U(1 − a − U + aW),   F₂(U, W) = r(1 − W)(bU − W),

right state `E⁺ = 0` and left state `E⁻ = (u⋆, 1 − v⋆)`. States are indexed by
`Fin 1 ⊕ Fin 1`: `Sum.inl 0` is `U` and `Sum.inr 0` is `W`.

* `lvH`, `lvEMinus`, `lvDiffusion`: the nonlinearity, `E⁻` and the diffusion vector;
* `lvH_contDiff`, `lvH_equilibria` … `lvH_strictMono_near_zero`, for `a ∈ (0, 1)`, `b > 0`, `b ≠ 1`,
  `r > 0`: `H` is `C²`; (H1) `E⁻ > 0` and `H(0) = H(E⁻) = 0`; (H2) the Jacobian of `H` is Metzler on
  `[0, E⁻]` and irreducible in its interior; (H3) `DH(E⁻) a⁻ ≤ −μ a⁻` for some `a⁻ > 0`, `μ > 0`;
  (H4) the `U`-component of `H` vanishes when `U = 0`, and its Jacobian block at `0` is Metzler and
  irreducible; (H5) a strict monotonicity of the `W`-component of `H` near `0`.
-/

public section

namespace ReactionDiffusionLib.LV

open Set Filter Topology

/-- Index of the `U` component. -/
abbrev idxU : Fin 1 ⊕ Fin 1 := Sum.inl 0

/-- Index of the `W = 1 − V` component. -/
abbrev idxW : Fin 1 ⊕ Fin 1 := Sum.inr 0

/-- `F₁(U, W) = U(1 − a − U + aW)`, as a function of the state. -/
@[expose] def lvF₁Vec (a : ℝ) (z : Fin 1 ⊕ Fin 1 → ℝ) : ℝ := z idxU * (1 - a - z idxU + a * z idxW)

/-- `F₂(U, W) = r(1 − W)(bU − W)`, as a function of the state. -/
@[expose] def lvF₂Vec (r b : ℝ) (z : Fin 1 ⊕ Fin 1 → ℝ) : ℝ := r * (1 - z idxW) *
    (b * z idxU - z idxW)

/-- The components of the nonlinearity. -/
@[expose] def lvHComponent (r a b : ℝ) : Fin 1 ⊕ Fin 1 → (Fin 1 ⊕ Fin 1 → ℝ) → ℝ :=
  Sum.elim (fun _ => lvF₁Vec a) (fun _ => lvF₂Vec r b)

/-- The nonlinearity `H = (F₁, F₂)` of the cooperative LV system. -/
@[expose] def lvH (r a b : ℝ) (z : Fin 1 ⊕ Fin 1 → ℝ) : Fin 1 ⊕ Fin 1 → ℝ :=
  fun i => lvHComponent r a b i z

/-- `E⁻ = (u⋆, 1 − v⋆)`. -/
@[expose] noncomputable def lvEMinus (a b : ℝ) : Fin 1 ⊕ Fin 1 → ℝ :=
  Sum.elim (fun _ => lvUStar a b) (fun _ => 1 - lvVStar a b)

/-- The diffusion vector `(1, d)`. -/
@[expose] def lvDiffusion (d : ℝ) : Fin 1 ⊕ Fin 1 → ℝ := Sum.elim (fun _ => 1) (fun _ => d)

@[simp] theorem lvH_inl (r a b : ℝ) (z : Fin 1 ⊕ Fin 1 → ℝ) (i : Fin 1) :
    lvH r a b z (Sum.inl i) = lvF₁Vec a z := rfl

@[simp] theorem lvH_inr (r a b : ℝ) (z : Fin 1 ⊕ Fin 1 → ℝ) (i : Fin 1) :
    lvH r a b z (Sum.inr i) = lvF₂Vec r b z := rfl

@[simp] private theorem lvEm_inl (a b : ℝ) (i : Fin 1) : lvEMinus a b
    (Sum.inl i) = lvUStar a b := rfl

@[simp] private theorem lvEm_inr (a b : ℝ) (i : Fin 1) : lvEMinus a b
    (Sum.inr i) = 1 - lvVStar a b := rfl

/-! ### Equilibria -/

theorem lvUStar_pos {a b : ℝ} (ha1 : a < 1) (hb0 : 0 < b) : 0 < lvUStar a b := by
  unfold lvUStar
  split_ifs with h
  · norm_num
  · push Not at h
    have : a * b < 1 := by nlinarith
    exact div_pos (by linarith) (by linarith)

theorem lvVStar_lt_one {a b : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (hb0 : 0 < b) : lvVStar a b < 1 := by
  unfold lvVStar
  split_ifs with h
  · norm_num
  · push Not at h
    have h1 : 0 < 1 - a * b := by nlinarith
    rw [div_lt_one h1]
    nlinarith

/-- `u⋆ − a(1 − v⋆) = 1 − a`. -/
theorem lvUStar_sub_mul_one_sub_lvVStar {a b : ℝ} (ha1 : a < 1) (hb0 : 0 < b) :
    lvUStar a b - a * (1 - lvVStar a b) = 1 - a := by
  unfold lvUStar lvVStar
  split_ifs with h
  · ring
  · push Not at h
    have h1 : 1 - a * b ≠ 0 := by nlinarith
    field_simp
    ring

/-- For `b < 1`: `1 − v⋆ = b u⋆`. -/
theorem one_sub_lvVStar_of_lt_one {a b : ℝ} (ha1 : a < 1) (hb0 : 0 < b) (hb1 : b < 1) :
    1 - lvVStar a b = b * lvUStar a b := by
  have h : ¬ 1 ≤ b := not_le.2 hb1
  unfold lvUStar lvVStar
  simp only [h, ite_false]
  have h1 : 1 - a * b ≠ 0 := by nlinarith
  rw [mul_div_assoc', eq_div_iff h1, sub_mul, div_mul_cancel₀ _ h1]
  ring

/-- For `b > 1`: `u⋆ = 1`, `v⋆ = 0`. -/
theorem lvUStar_lvVStar_of_one_lt {a b : ℝ} (hb1 : 1 < b) : lvUStar a b = 1 ∧ lvVStar a b = 0 := by
  simp [lvUStar, lvVStar, hb1.le]

/-! ### Derivative of `H` -/

/-- The derivative of `H` at `z`, applied to `v`. -/
@[expose] def lvHDeriv (r a b : ℝ) (z v : Fin 1 ⊕ Fin 1 → ℝ) : Fin 1 ⊕ Fin 1 → ℝ :=
  Sum.elim (fun _ => (1 - a - 2 * z idxU + a * z idxW) * v idxU + a * z idxU * v idxW)
    (fun _ => r * b * (1 - z idxW) * v idxU + r * (2 * z idxW - b * z idxU - 1) * v idxW)

private theorem hasFDerivAt_lvF1 (a : ℝ) (z : Fin 1 ⊕ Fin 1 → ℝ) :
    HasFDerivAt (lvF₁Vec a) ((1 - a - 2 * z idxU + a * z idxW) •
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ⊕ Fin 1 => ℝ) idxU +
      (a * z idxU) • ContinuousLinearMap.proj (R := ℝ)
          (φ := fun _ : Fin 1 ⊕ Fin 1 => ℝ) idxW) z := by
  have hu := hasFDerivAt_apply (𝕜 := ℝ) idxU z
  have hw := hasFDerivAt_apply (𝕜 := ℝ) idxW z
  have h := hu.mul ((((hasFDerivAt_const (1 - a) z).sub hu).add (hw.const_mul a)))
  refine h.congr_fderiv ?_
  ext v
  simp
  ring

private theorem hasFDerivAt_lvF2 (r b : ℝ) (z : Fin 1 ⊕ Fin 1 → ℝ) :
    HasFDerivAt (lvF₂Vec r b) ((r * b * (1 - z idxW)) •
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ⊕ Fin 1 => ℝ) idxU +
      (r * (2 * z idxW - b * z idxU - 1)) •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ⊕ Fin 1 => ℝ) idxW) z := by
  have hu := hasFDerivAt_apply (𝕜 := ℝ) idxU z
  have hw := hasFDerivAt_apply (𝕜 := ℝ) idxW z
  have h := (((hasFDerivAt_const 1 z).sub hw).const_mul r).mul ((hu.const_mul b).sub hw)
  refine h.congr_fderiv ?_
  ext v
  simp
  ring

private theorem lvH_fderiv (r a b : ℝ) (z v : Fin 1 ⊕ Fin 1 → ℝ) :
    fderiv ℝ (lvH r a b) z v = lvHDeriv r a b z v := by
  have h : HasFDerivAt (lvH r a b) (ContinuousLinearMap.pi fun i => Sum.elim
      (fun _ => (1 - a - 2 * z idxU + a * z idxW) •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ⊕ Fin 1 => ℝ) idxU +
        (a * z idxU) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ⊕ Fin 1 => ℝ) idxW)
      (fun _ => (r * b * (1 - z idxW)) •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ⊕ Fin 1 => ℝ) idxU +
        (r * (2 * z idxW - b * z idxU - 1)) •
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ⊕ Fin 1 => ℝ) idxW) i) z := by
    refine hasFDerivAt_pi.2 fun i => ?_
    rcases i with i | i
    · exact hasFDerivAt_lvF1 a z
    · exact hasFDerivAt_lvF2 r b z
  rw [h.fderiv]
  funext i
  rcases i with i | i <;> simp [lvHDeriv]

private theorem lvH_jacobian (r a b : ℝ) (z : Fin 1 ⊕ Fin 1 → ℝ) (i j : Fin 1 ⊕ Fin 1) :
    jacobian (lvH r a b) z i j = lvHDeriv r a b z (Pi.single j 1) i := by
  simp only [jacobian, lvH_fderiv]

theorem lvH_jacobian_U_W (r a b : ℝ) (z : Fin 1 ⊕ Fin 1 → ℝ) :
    jacobian (lvH r a b) z idxU idxW = a * z idxU := by
  rw [lvH_jacobian]; simp [lvHDeriv]

theorem lvH_jacobian_W_U (r a b : ℝ) (z : Fin 1 ⊕ Fin 1 → ℝ) :
    jacobian (lvH r a b) z idxW idxU = r * b * (1 - z idxW) := by
  rw [lvH_jacobian]; simp [lvHDeriv]

/-! ### The structural hypotheses (H1)–(H5) -/

theorem lvH_contDiff (r a b : ℝ) : ContDiff ℝ 2 (lvH r a b) := by
  refine contDiff_pi.2 fun i => ?_
  rcases i with i | i
  · change ContDiff ℝ 2 (lvF₁Vec a)
    unfold lvF₁Vec
    fun_prop
  · change ContDiff ℝ 2 (lvF₂Vec r b)
    unfold lvF₂Vec
    fun_prop

/-- (H1). -/
theorem lvH_equilibria {r a b : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (hb0 : 0 < b) :
    (∀ i, 0 < lvEMinus a b i) ∧ lvH r a b 0 = 0 ∧ lvH r a b (lvEMinus a b) = 0 := by
  refine ⟨fun i => ?_, ?_, ?_⟩
  · rcases i with i | i
    · exact lvUStar_pos ha1 hb0
    · simpa using lvVStar_lt_one ha0 ha1 hb0
  · funext i
    rcases i with i | i <;> simp [lvF₁Vec, lvF₂Vec]
  · have hs := lvUStar_sub_mul_one_sub_lvVStar ha1 hb0
    funext i
    rcases i with i | i
    · simp only [lvH_inl, lvF₁Vec, lvEm_inl, lvEm_inr, Pi.zero_apply]
      rw [show 1 - a - lvUStar a b + a * (1 - lvVStar a b) = 0 by linarith]
      ring
    · simp only [lvH_inr, lvF₂Vec, lvEm_inl, lvEm_inr, Pi.zero_apply]
      rcases le_or_gt 1 b with h | h
      · simp [lvVStar, h]
      · rw [one_sub_lvVStar_of_lt_one ha1 hb0 h]
        ring

/-- (H2): `DH` is Metzler on `[0, E⁻]` and irreducible in its interior. -/
theorem lvH_jacobian_metzler_irreducible {r a b : ℝ} (hr : 0 < r) (ha0 : 0 < a) (ha1 : a < 1)
    (hb0 : 0 < b) :
    (∀ z : Fin 1 ⊕ Fin 1 → ℝ, (∀ i, 0 ≤ z i ∧ z i ≤ lvEMinus a b i) →
      IsMetzler (jacobian (lvH r a b) z)) ∧
    ∀ z : Fin 1 ⊕ Fin 1 → ℝ, (∀ i, 0 < z i ∧ z i < lvEMinus a b i) →
      IsIrreducible (jacobian (lvH r a b) z) := by
  have hv := lvVStar_nonneg (b := b) ha0.le ha1
  refine ⟨fun z hz i j hij => ?_, fun z hz S hS hSc => ?_⟩
  · have hu := (hz idxU).1
    have hw : z idxW ≤ 1 := by have := (hz idxW).2; simp at this; linarith
    rcases i with i | i <;> rcases j with j | j
    · exact absurd (by rw [Fin.fin_one_eq_zero i, Fin.fin_one_eq_zero j]) hij
    · rw [Fin.fin_one_eq_zero i, Fin.fin_one_eq_zero j, lvH_jacobian_U_W]; positivity
    · rw [Fin.fin_one_eq_zero i, Fin.fin_one_eq_zero j, lvH_jacobian_W_U]
      exact mul_nonneg (mul_nonneg hr.le hb0.le) (by linarith)
    · exact absurd (by rw [Fin.fin_one_eq_zero i, Fin.fin_one_eq_zero j]) hij
  · have hu := (hz idxU).1
    have hw : z idxW < 1 := by have := (hz idxW).2; simp at this; linarith
    have hcases : ∀ x : Fin 1 ⊕ Fin 1, x = idxU ∨ x = idxW := by
      intro x; rcases x with x | x
      · left; rw [Fin.fin_one_eq_zero x]
      · right; rw [Fin.fin_one_eq_zero x]
    by_cases hS1 : idxU ∈ S
    · have hS2 : idxW ∉ S := by
        intro hS2
        obtain ⟨x, hx⟩ := hSc
        rcases hcases x with rfl | rfl <;> contradiction
      refine ⟨idxU, hS1, idxW, hS2, ?_⟩
      rw [lvH_jacobian_U_W]
      exact mul_ne_zero ha0.ne' hu.ne'
    · have hS2 : idxW ∈ S := by
        obtain ⟨x, hx⟩ := hS
        rcases hcases x with rfl | rfl
        · contradiction
        · exact hx
      refine ⟨idxW, hS2, idxU, hS1, ?_⟩
      rw [lvH_jacobian_W_U]
      exact mul_ne_zero (mul_ne_zero hr.ne' hb0.ne') (by linarith)

/-- The `W`-row of `DH(E⁻)·(1, 1)` is negative. -/
theorem lvH_deriv_rowW_neg {r a b : ℝ} (hr : 0 < r) (ha0 : 0 < a) (ha1 : a < 1) (hb0 : 0 < b)
    (hb1 : b ≠ 1) :
    r * b * (1 - (1 - lvVStar a b)) + r * (2 * (1 - lvVStar a b) - b * lvUStar a b - 1) < 0 := by
  rcases lt_or_gt_of_ne hb1 with h | h
  · rw [one_sub_lvVStar_of_lt_one ha1 hb0 h]
    have hvs : 0 < lvVStar a b := by
      unfold lvVStar
      simp only [show ¬ 1 ≤ b from not_le.2 h, ↓reduceIte]
      exact div_pos (by linarith) (by nlinarith)
    have h1 := one_sub_lvVStar_of_lt_one ha1 hb0 h
    nlinarith [mul_pos (mul_pos hr hvs) (show 0 < 1 - b by linarith)]
  · obtain ⟨hu, hv⟩ := lvUStar_lvVStar_of_one_lt (a := a) h
    rw [hu, hv]
    nlinarith

/-- (H3) with `a⁻ = (1, 1)`. -/
theorem lvH_exists_stable_direction {r a b : ℝ} (hr : 0 < r) (ha0 : 0 < a)
    (ha1 : a < 1) (hb0 : 0 < b)
    (hb1 : b ≠ 1) :
    ∃ am : Fin 1 ⊕ Fin 1 → ℝ, ∃ μ : ℝ, 0 < μ ∧ (∀ i, 0 < am i) ∧
      ∀ i, fderiv ℝ (lvH r a b) (lvEMinus a b) am i ≤ -(μ * am i) := by
  have hrow := lvH_deriv_rowW_neg hr ha0 ha1 hb0 hb1
  have hs := lvUStar_sub_mul_one_sub_lvVStar ha1 hb0
  have hu := lvUStar_pos ha1 hb0
  set R := r * b * (1 - (1 - lvVStar a b)) + r * (2 * (1 - lvVStar a b) - b * lvUStar a b - 1)
  refine ⟨fun _ => 1, min ((1 - a) * lvUStar a b) (-R), lt_min (by nlinarith) (by linarith),
    fun _ => one_pos, fun i => ?_⟩
  rw [lvH_fderiv]
  rcases i with i | i
  · simp only [lvHDeriv, Sum.elim_inl, lvEm_inl, lvEm_inr, mul_one]
    have := min_le_left ((1 - a) * lvUStar a b) (-R)
    nlinarith
  · simp only [lvHDeriv, Sum.elim_inr, lvEm_inl, lvEm_inr, mul_one]
    have := min_le_right ((1 - a) * lvUStar a b) (-R)
    linarith

/-- (H4). -/
theorem lvH_invariant_face (r a b : ℝ) :
    (∀ z : Fin 1 ⊕ Fin 1 → ℝ, (∀ i, 0 ≤ z i ∧ z i ≤ lvEMinus a b i) →
        (∀ i, z (Sum.inl i) = 0) → ∀ i, lvH r a b z (Sum.inl i) = 0) ∧
      IsMetzler (fun i j : Fin 1 => jacobian (lvH r a b) 0 (Sum.inl i) (Sum.inl j)) ∧
      IsIrreducible (fun i j : Fin 1 => jacobian (lvH r a b) 0 (Sum.inl i) (Sum.inl j)) := by
  refine ⟨fun z _ hz i => ?_, fun i j hij => ?_, fun S hS hSc => ?_⟩
  · simp [lvF₁Vec, hz 0]
  · exact absurd (by rw [Fin.fin_one_eq_zero i, Fin.fin_one_eq_zero j]) hij
  · exfalso
    obtain ⟨x, hx⟩ := hS
    obtain ⟨y, hy⟩ := hSc
    rw [Fin.fin_one_eq_zero y, ← Fin.fin_one_eq_zero x] at hy
    exact hy hx

/-- (H5) with `δ₂ = 1/4`, `a⁺ = 1`. -/
theorem lvH_strictMono_near_zero {r a b : ℝ} (hr : 0 < r) (hb0 : 0 < b) :
    ∃ δ₂ : ℝ, 0 < δ₂ ∧ ∃ ap : Fin 1 → ℝ, (∀ k, 0 < ap k) ∧
      ∀ z Δ : Fin 1 ⊕ Fin 1 → ℝ, ‖z‖ < δ₂ → (∀ i, 0 ≤ Δ (Sum.inl i)) →
        (∀ i, 0 ≤ z i ∧ z i ≤ lvEMinus a b i) → (∀ i, 0 ≤ (z + Δ) i ∧ (z + Δ) i ≤ lvEMinus a b i) →
        ∀ k, (∀ j, Δ (Sum.inr k) / ap k ≤ Δ (Sum.inr j) / ap j) → Δ (Sum.inr k) / ap k < 0 →
          lvH r a b z (Sum.inr k) < lvH r a b (z + Δ) (Sum.inr k) := by
  refine ⟨1 / 4, by norm_num, fun _ => 1, fun _ => one_pos,
    fun z Δ hz hΔ hz0 hzΔ k _ hk => ?_⟩
  rw [Fin.fin_one_eq_zero k] at hk ⊢
  simp only [div_one] at hk
  have hzw : z idxW < 1 / 4 := by
    have := norm_le_pi_norm z idxW
    rw [Real.norm_eq_abs] at this
    linarith [le_abs_self (z idxW)]
  have hu0 := (hz0 idxU).1
  have hw0 := (hz0 idxW).1
  have hw1 := (hzΔ idxW).1
  have hΔu := hΔ 0
  simp only [Pi.add_apply] at hw1
  simp only [lvH_inr, lvF₂Vec, Pi.add_apply]
  have key : r * (1 - (z idxW + Δ idxW)) * (b * (z idxU + Δ idxU) - (z idxW + Δ idxW)) -
      r * (1 - z idxW) * (b * z idxU - z idxW) =
      r * ((1 - (z idxW + Δ idxW)) * b * Δ idxU +
        (-Δ idxW) * (1 + b * z idxU - z idxW - (z idxW + Δ idxW))) := by ring
  have h1 : 0 ≤ (1 - (z idxW + Δ idxW)) * b * Δ idxU :=
    mul_nonneg (mul_nonneg (by linarith) hb0.le) hΔu
  have h2 : 0 < (-Δ idxW) * (1 + b * z idxU - z idxW - (z idxW + Δ idxW)) :=
    mul_pos (by linarith) (by nlinarith [mul_nonneg hb0.le hu0])
  rw [← sub_pos, key]
  exact mul_pos hr (by linarith)

end ReactionDiffusionLib.LV
