/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.LamLou.Internal.Ch01KS.Expansion
public import ReactionDiffusionLib.LamLou.Internal.Ch01Huska.NoMax

/-!
# The weighted barrier for boundary expansion of positivity (internal)

The barrier `φ = E^{−m} ((1 − s)₊)⁴` of `Ch01KS.Barrier` (centre `z`, radius `ρ`,
`E(t) = N_b (t − t₀)/ρ² + 1/64`), multiplied by the weight
`w = exp(−K (t − t₀) − μ (⟪e, x − z⟫ + ρ))` with a unit vector `e`:

`Ψ = w φ`, `Ψ_t = w (φ_t − K φ)`, `D_i Ψ = w (D_i φ − μ eᵢ φ)`,
`D_l D_i Ψ = w (D_{il} φ − μ e_l D_i φ − μ eᵢ D_l φ + μ² eᵢ e_l φ)`.

The weight produces the term `−μ φ ⟪p, e⟫` in the oblique boundary operator, which absorbs
`p⁰ φ` when `p⁰ ≤ μ ⟪p, e⟫`. In the interior it adds the drift `−μ (a + aᵀ) e` (absorbed in the
choice of `N_b`) and zero-order terms (absorbed by `K = μΛ + Λ`): `bep_op_nonpos`.

## Main statements

* `ReactionDiffusionLib.LamLou.Internal.Ch01Huska.isW21pSobolev_bep`
* `ReactionDiffusionLib.LamLou.Internal.Ch01Huska.bep_op_nonpos`
* `ReactionDiffusionLib.LamLou.Internal.Ch01Huska.hasFDerivAt_bepF`
* `ReactionDiffusionLib.LamLou.Internal.Ch01Huska.bep_bdry_nonpos`
-/

public section

noncomputable section

namespace ReactionDiffusionLib.LamLou.Internal.Ch01Huska

open MeasureTheory Set Filter TauCeti Metric ReactionDiffusionLib.ParabolicEmbedding
open ReactionDiffusionLib.LamLou.Internal.Ch01KS
open scoped ENNReal Topology RealInnerProductSpace

variable {n : ℕ}

local notation "𝔼" => EuclideanSpace ℝ (Fin n)

/-- The weight `w = exp(−K (t − t₀) − μ (⟪e, x − z⟫ + ρ))`. -/
@[expose] def bepW (z e : 𝔼) (μ K ρ t₀ : ℝ) (X : 𝔼 × ℝ) : ℝ :=
  Real.exp (-K * (X.2 - t₀) - μ * (⟪e, X.1 - z⟫ + ρ))

/-- `Ψ = w φ`. -/
@[expose] def bepF (z e : 𝔼) (μ K ρ t₀ Nb : ℝ) (m : ℕ) (X : 𝔼 × ℝ) : ℝ :=
  bepW z e μ K ρ t₀ X * barrier z ρ t₀ Nb (1 / 8) m X.1 X.2

/-- `Ψ_t = w (φ_t − K φ)`. -/
@[expose] def bepT (z e : 𝔼) (μ K ρ t₀ Nb : ℝ) (m : ℕ) (X : 𝔼 × ℝ) : ℝ :=
  bepW z e μ K ρ t₀ X *
    (barrierT z ρ t₀ Nb (1 / 8) m X.1 X.2 - K * barrier z ρ t₀ Nb (1 / 8) m X.1 X.2)

/-- `D_i Ψ = w (D_i φ − μ eᵢ φ)`. -/
@[expose] def bepX (z e : 𝔼) (μ K ρ t₀ Nb : ℝ) (m : ℕ) (i : Fin n) (X : 𝔼 × ℝ) : ℝ :=
  bepW z e μ K ρ t₀ X *
    (barrierX z ρ t₀ Nb (1 / 8) m i X.1 X.2 - μ * e i * barrier z ρ t₀ Nb (1 / 8) m X.1 X.2)

/-- `D_l D_i Ψ`. -/
@[expose] def bepXX (z e : 𝔼) (μ K ρ t₀ Nb : ℝ) (m : ℕ) (i l : Fin n) (X : 𝔼 × ℝ) : ℝ :=
  bepW z e μ K ρ t₀ X *
    (barrierXX z ρ t₀ Nb (1 / 8) m i l X.1 X.2 - μ * e l * barrierX z ρ t₀ Nb (1 / 8) m i X.1 X.2 -
      μ * e i * barrierX z ρ t₀ Nb (1 / 8) m l X.1 X.2 +
      μ ^ 2 * e i * e l * barrier z ρ t₀ Nb (1 / 8) m X.1 X.2)

/-! ### Line derivatives -/

theorem hasLineDerivAt_mul' {F G : 𝔼 × ℝ → ℝ} {f g : ℝ} {X v : 𝔼 × ℝ}
    (hF : HasLineDerivAt ℝ F f X v) (hG : HasLineDerivAt ℝ G g X v) :
    HasLineDerivAt ℝ (fun Y => F Y * G Y) (f * G X + F X * g) X v := by
  unfold HasLineDerivAt at *
  have h := hF.mul hG
  rw [zero_smul, add_zero] at h
  exact h

theorem hasLineDerivAt_sub_const_mul {F G : 𝔼 × ℝ → ℝ} {f g : ℝ} {X v : 𝔼 × ℝ} (c : ℝ)
    (hF : HasLineDerivAt ℝ F f X v) (hG : HasLineDerivAt ℝ G g X v) :
    HasLineDerivAt ℝ (fun Y => F Y - c * G Y) (f - c * g) X v := by
  unfold HasLineDerivAt at *
  exact hF.sub (hG.const_mul c)

theorem hasLineDerivAt_bepW (z e : 𝔼) (μ K ρ t₀ : ℝ) (X v : 𝔼 × ℝ) :
    HasLineDerivAt ℝ (bepW z e μ K ρ t₀) ((-K * v.2 - μ * ⟪e, v.1⟫) * bepW z e μ K ρ t₀ X)
      X v := by
  unfold HasLineDerivAt bepW
  set A := -K * (X.2 - t₀) - μ * (⟪e, X.1 - z⟫ + ρ) with hA
  set B := -K * v.2 - μ * ⟪e, v.1⟫ with hB
  have hfun : (fun τ : ℝ => -K * ((X + τ • v).2 - t₀) - μ * (⟪e, (X + τ • v).1 - z⟫ + ρ)) =
      fun τ => A + τ * B := by
    funext τ
    simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, hA, hB]
    rw [show X.1 + τ • v.1 - z = (X.1 - z) + τ • v.1 by abel, inner_add_right,
      real_inner_smul_right]
    ring
  have h1 : HasDerivAt (fun τ : ℝ => A + τ * B) B 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const B).const_add A
  have h2 := h1.exp
  refine (h2.congr_of_eventuallyEq (Eventually.of_forall fun τ => ?_)).congr_deriv ?_
  · exact congrArg Real.exp (congrFun hfun τ)
  · rw [zero_mul, add_zero, mul_comm]

theorem hasLineDerivAt_barrier_time (z : 𝔼) {ρ t₀ Nb : ℝ} (hρ : ρ ≠ 0) (m : ℕ) {X : 𝔼 × ℝ}
    (hE : 0 < bE ρ t₀ Nb (1 / 8) X.2) :
    HasLineDerivAt ℝ (fun Y : 𝔼 × ℝ => barrier z ρ t₀ Nb (1 / 8) m Y.1 Y.2)
      (barrierT z ρ t₀ Nb (1 / 8) m X.1 X.2) X ((0 : 𝔼), (1 : ℝ)) := by
  have h1 : HasDerivAt (fun τ => barrier z ρ t₀ Nb (1 / 8) m X.1 τ)
      (barrierT z ρ t₀ Nb (1 / 8) m X.1 X.2) (X.2 + 0) := by
    simpa using hasDerivAt_barrier_time z hρ m X.1 hE
  have h2 : HasDerivAt (fun τ : ℝ => X.2 + τ) 1 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).const_add X.2
  have h := h1.comp (0 : ℝ) h2
  simp only [mul_one] at h
  unfold HasLineDerivAt
  refine h.congr_of_eventuallyEq (Eventually.of_forall fun τ => ?_) |>.congr_deriv rfl
  simp [Function.comp]

theorem hasLineDerivAt_barrier_space (z : 𝔼) {ρ t₀ Nb : ℝ} (hρ : ρ ≠ 0) (m : ℕ)
    {X : 𝔼 × ℝ} (hE : 0 < bE ρ t₀ Nb (1 / 8) X.2) (i : Fin n) :
    HasLineDerivAt ℝ (fun Y : 𝔼 × ℝ => barrier z ρ t₀ Nb (1 / 8) m Y.1 Y.2)
      (barrierX z ρ t₀ Nb (1 / 8) m i X.1 X.2) X (EuclideanSpace.single i (1 : ℝ), 0) := by
  have h := hasDerivAt_barrier_space z hρ m X.1 (EuclideanSpace.single i 1) hE
  have hin : ⟪X.1 - z, EuclideanSpace.single i (1 : ℝ)⟫ = (X.1 - z) i := by
    simp [EuclideanSpace.inner_single_right]
  rw [hin] at h
  unfold HasLineDerivAt
  refine h.congr_of_eventuallyEq (Eventually.of_forall fun τ => ?_) |>.congr_deriv ?_
  · simp
  · simp [barrierX]

theorem hasLineDerivAt_barrierX_space (z : 𝔼) {ρ t₀ Nb : ℝ} (hρ : ρ ≠ 0) (m : ℕ)
    {X : 𝔼 × ℝ} (hE : 0 < bE ρ t₀ Nb (1 / 8) X.2) (i l : Fin n) :
    HasLineDerivAt ℝ (fun Y : 𝔼 × ℝ => barrierX z ρ t₀ Nb (1 / 8) m i Y.1 Y.2)
      (barrierXX z ρ t₀ Nb (1 / 8) m i l X.1 X.2) X (EuclideanSpace.single l (1 : ℝ), 0) := by
  have h := hasDerivAt_barrierX_space z hρ m i l X.1 hE
  unfold HasLineDerivAt
  refine h.congr_of_eventuallyEq (Eventually.of_forall fun τ => ?_) |>.congr_deriv rfl
  simp

/-! ### The `W^{2,1}` fields -/

theorem continuous_bepW (z e : 𝔼) (μ K ρ t₀ : ℝ) : Continuous (bepW z e μ K ρ t₀) := by
  unfold bepW; fun_prop

/-- **`Ψ ∈ W^{2,1}_p(Q)`** for bounded open `Q` with `E > 0` on a compact `K ⊇ Q`. -/
theorem isW21pSobolev_bep {p : ℝ} (z e : 𝔼) {μ K ρ t₀ Nb : ℝ} (hρ : ρ ≠ 0) (m : ℕ)
    {Q Kc : Set (𝔼 × ℝ)} (hQ : IsOpen Q) (hKc : IsCompact Kc) (hQK : Q ⊆ Kc)
    (hE : ∀ X ∈ Kc, 0 < bE ρ t₀ Nb (1 / 8) X.2) :
    IsW21pSobolev p Q (fun X => (bepF z e μ K ρ t₀ Nb m X : ℂ))
      (fun X => (bepT z e μ K ρ t₀ Nb m X : ℂ)) (fun i X => (bepX z e μ K ρ t₀ Nb m i X : ℂ))
      (fun i j X => (bepXX z e μ K ρ t₀ Nb m i j X : ℂ)) := by
  obtain ⟨hcF, hcT, hcX, hcXX⟩ := continuousOn_barrier_family z hρ m hE
  have hw := (continuous_bepW z e μ K ρ t₀).continuousOn (s := Kc)
  refine isW21pSobolev_of_classical hQ hKc hQK (hw.mul hcF)
    (hw.mul (hcT.sub (continuousOn_const.mul hcF)))
    (fun i => hw.mul ((hcX i).sub (continuousOn_const.mul hcF)))
    (fun i l => hw.mul ((((hcXX i l).sub (continuousOn_const.mul (hcX i))).sub
      (continuousOn_const.mul (hcX l))).add (continuousOn_const.mul hcF))) ?_ ?_ ?_
  · intro X hX
    have h := hasLineDerivAt_mul' (hasLineDerivAt_bepW z e μ K ρ t₀ X ((0 : 𝔼), (1 : ℝ)))
      (hasLineDerivAt_barrier_time z hρ m (hE X (hQK hX)))
    refine h.congr_deriv ?_
    simp only [bepT, inner_zero_right]
    ring
  · intro X hX i
    have h := hasLineDerivAt_mul'
      (hasLineDerivAt_bepW z e μ K ρ t₀ X (EuclideanSpace.single i (1 : ℝ), 0))
      (hasLineDerivAt_barrier_space z hρ m (hE X (hQK hX)) i)
    refine h.congr_deriv ?_
    simp only [bepX, EuclideanSpace.inner_single_right]
    simp only [mul_zero, one_mul, zero_sub, starRingEnd_apply, star_trivial]
    ring
  · intro X hX i l
    have hEX := hE X (hQK hX)
    have h1 := hasLineDerivAt_mul'
      (hasLineDerivAt_bepW z e μ K ρ t₀ X (EuclideanSpace.single l (1 : ℝ), 0))
      (hasLineDerivAt_sub_const_mul (μ * e i) (hasLineDerivAt_barrierX_space z hρ m hEX i l)
        (hasLineDerivAt_barrier_space z hρ m hEX l))
    unfold bepX
    refine h1.congr_deriv ?_
    simp only [bepXX, EuclideanSpace.inner_single_right]
    simp only [mul_zero, one_mul, zero_sub, starRingEnd_apply, star_trivial]
    ring

/-! ### The operator inequality -/

/-- The drift bound of the weighted barrier: `n (Λ + 2 n μ Λ) + Λ`. -/
@[expose] def bepΛ (n : ℕ) (Λ μ : ℝ) : ℝ := n * (Λ + 2 * n * μ * Λ) + Λ

theorem norm_le_of_abs_le {x : 𝔼} {M : ℝ} (hM : 0 ≤ M) (h : ∀ i, |x i| ≤ M) :
    ‖x‖ ≤ n * M := by
  have h1 : ‖x‖ ^ 2 ≤ (n * M) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    calc ∑ i, ‖x i‖ ^ 2 ≤ ∑ _i : Fin n, M ^ 2 := Finset.sum_le_sum fun i _ => by
          rw [Real.norm_eq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) (h i) 2
      _ = n * M ^ 2 := by simp
      _ ≤ (n * M) ^ 2 := by
          rcases Nat.eq_zero_or_pos n with h0 | h0
          · simp [h0]
          · have : (1 : ℝ) ≤ n := by exact_mod_cast h0
            nlinarith [sq_nonneg M]
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 h1

theorem barrier_nonneg' (z : 𝔼) (ρ t₀ Nb : ℝ) (m : ℕ) (X : 𝔼 × ℝ)
    (hE : 0 < bE ρ t₀ Nb (1 / 8) X.2) : 0 ≤ barrier z ρ t₀ Nb (1 / 8) m X.1 X.2 := by
  unfold barrier pp; positivity

/-- **`Ψ_t − aⁱˡ D_{il} Ψ − bⁱ D_i Ψ − c Ψ ≤ 0`** pointwise, for `0 < E ≤ 2`, `K ≥ μΛ + Λ`
and `N_b`, `m` as in `barrier_op_nonpos` with the drift bound `bepΛ n Λ μ`, `R₀ = 1`. -/
theorem bep_op_nonpos {lam Λ μ K ρ t₀ Nb : ℝ} {m : ℕ} {z e : 𝔼} {X : 𝔼 × ℝ}
    {A : Matrix (Fin n) (Fin n) ℝ} {bv : 𝔼} {cc : ℝ} (hlam : 0 < lam) (hρ : 0 < ρ)
    (hρ1 : ρ ≤ 1) (hΛ : 0 ≤ Λ) (hμ : 0 ≤ μ) (hK : μ * Λ + Λ ≤ K) (he : ‖e‖ = 1)
    (hE : 0 < bE ρ t₀ Nb (1 / 8) X.2) (hE1 : bE ρ t₀ Nb (1 / 8) X.2 ≤ 2)
    (hell : ∀ ξ : 𝔼, lam * ‖ξ‖ ^ 2 ≤ ∑ i, ∑ k, A i k * ξ i * ξ k)
    (hA : ∀ i l, |A i l| ≤ Λ) (hb : ‖bv‖ ≤ Λ) (hc : |cc| ≤ Λ)
    (hN : 8 * (n * bepΛ n Λ μ + 2 * bepΛ n Λ μ * 1) + 1 ≤ Nb)
    (hm : 5 ≤ (m : ℝ) * min (1 / 2)
      (24 * lam / (4 * Nb + 8 * (n * bepΛ n Λ μ + 2 * bepΛ n Λ μ * 1)))) :
    bepT z e μ K ρ t₀ Nb m X - ∑ i, ∑ l, A i l * bepXX z e μ K ρ t₀ Nb m i l X -
      ∑ i, bv i * bepX z e μ K ρ t₀ Nb m i X - cc * bepF z e μ K ρ t₀ Nb m X ≤ 0 := by
  set w := bepW z e μ K ρ t₀ X with hw
  set φ := barrier z ρ t₀ Nb (1 / 8) m X.1 X.2 with hφ
  set φT := barrierT z ρ t₀ Nb (1 / 8) m X.1 X.2 with hφT
  set φX : Fin n → ℝ := fun i => barrierX z ρ t₀ Nb (1 / 8) m i X.1 X.2 with hφX
  set φXX : Fin n → Fin n → ℝ := fun i l => barrierXX z ρ t₀ Nb (1 / 8) m i l X.1 X.2
    with hφXX
  set ΛA := bepΛ n Λ μ with hΛA
  have he1 : ∀ i, |e i| ≤ 1 := fun i => by
    have := PiLp.norm_apply_le e i; rwa [he, Real.norm_eq_abs] at this
  set b' : 𝔼 := WithLp.toLp 2 (fun i => bv i - μ * ∑ l, (A i l + A l i) * e l) with hb'
  have hb'i : ∀ i, b' i = bv i - μ * ∑ l, (A i l + A l i) * e l := fun i => rfl
  have hb'n : ‖b'‖ ≤ ΛA := by
    have hcomp : ∀ i, |b' i| ≤ Λ + 2 * n * μ * Λ := by
      intro i
      rw [hb'i]
      have h1 : |bv i| ≤ Λ := by
        have := PiLp.norm_apply_le bv i; rw [Real.norm_eq_abs] at this; linarith
      have h2 : |∑ l, (A i l + A l i) * e l| ≤ 2 * n * Λ := by
        calc |∑ l, (A i l + A l i) * e l| ≤ ∑ l, |(A i l + A l i) * e l| :=
              Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _l : Fin n, 2 * Λ := Finset.sum_le_sum fun l _ => by
              rw [abs_mul]
              have := abs_add_le (A i l) (A l i)
              have h3 := hA i l; have h4 := hA l i
              have h5 := he1 l
              have h6 : 0 ≤ |e l| := abs_nonneg _
              nlinarith [abs_nonneg (A i l + A l i)]
          _ = 2 * n * Λ := by simp; ring
      calc |bv i - μ * ∑ l, (A i l + A l i) * e l|
          ≤ |bv i| + |μ * ∑ l, (A i l + A l i) * e l| := abs_sub _ _
        _ = |bv i| + μ * |∑ l, (A i l + A l i) * e l| := by rw [abs_mul, abs_of_nonneg hμ]
        _ ≤ Λ + μ * (2 * n * Λ) := by gcongr
        _ = Λ + 2 * n * μ * Λ := by ring
    have := norm_le_of_abs_le (by positivity) hcomp
    rw [hΛA, bepΛ]; linarith
  have hΛΛA : Λ ≤ ΛA := by
    have : 0 ≤ (n : ℝ) * (Λ + 2 * n * μ * Λ) := by positivity
    rw [hΛA, bepΛ]; linarith
  have hop := barrier_op_nonpos (x₀ := z) (x := X.1) (t := X.2) (A := A) (bv := b') (m := m)
    (R₀ := 1) hlam hρ hρ1 (hΛ.trans hΛΛA) hE hE1 hell (fun i => (hA i i).trans hΛΛA) hb'n hN hm
  have hφ0 : 0 ≤ φ := barrier_nonneg' z ρ t₀ Nb m X hE
  have hw0 : 0 < w := Real.exp_pos _
  -- the expansion
  have hXX : ∑ i, ∑ l, A i l * bepXX z e μ K ρ t₀ Nb m i l X =
      w * (∑ i, ∑ l, A i l * φXX i l - μ * ∑ i, (∑ l, A i l * e l) * φX i -
        μ * ∑ i, (∑ l, A l i * e l) * φX i + μ ^ 2 * (∑ i, ∑ l, A i l * e i * e l) * φ) := by
    have h1 : ∀ i l, A i l * bepXX z e μ K ρ t₀ Nb m i l X =
        w * (A i l * φXX i l) - w * μ * (A i l * e l * φX i) - w * μ * (A i l * e i * φX l) +
          w * μ ^ 2 * φ * (A i l * e i * e l) := by
      intro i l; simp only [bepXX, ← hw, ← hφ, hφX, hφXX]; ring
    simp only [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    have hswap : ∑ i, ∑ l, A i l * e i * φX l = ∑ i, (∑ l, A l i * e l) * φX i := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_mul]
    have hrow : ∑ i, ∑ l, A i l * e l * φX i = ∑ i, (∑ l, A i l * e l) * φX i := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_mul]
    rw [hswap, hrow]
    ring
  have hX1 : ∑ i, bv i * bepX z e μ K ρ t₀ Nb m i X =
      w * (∑ i, bv i * φX i - μ * φ * ∑ i, bv i * e i) := by
    simp only [bepX, ← hw, ← hφ, hφX, mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
    congr 1
    · exact Finset.sum_congr rfl fun i _ => by ring
    · exact Finset.sum_congr rfl fun i _ => by ring
  have hb'sum : ∑ i, b' i * φX i = ∑ i, bv i * φX i - μ * ∑ i, (∑ l, A i l * e l) * φX i -
      μ * ∑ i, (∑ l, A l i * e l) * φX i := by
    simp only [hb'i, sub_mul, Finset.sum_sub_distrib, Finset.mul_sum, Finset.sum_mul, add_mul,
      Finset.sum_add_distrib, mul_add]
    ring_nf
  have hopX : φT - ∑ i, ∑ l, A i l * φXX i l - ∑ i, b' i * φX i ≤ 0 := hop
  have hT : bepT z e μ K ρ t₀ Nb m X = w * (φT - K * φ) := rfl
  have hF : bepF z e μ K ρ t₀ Nb m X = w * φ := rfl
  rw [hXX, hX1, hT, hF]
  have hq : 0 ≤ ∑ i, ∑ l, A i l * e i * e l := by
    have := hell e; rw [he] at this; nlinarith
  have hbe : ∑ i, bv i * e i ≤ Λ := by
    have h1 : ∑ i, bv i * e i = ⟪bv, e⟫ := by
      simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [h1]
    calc ⟪bv, e⟫ ≤ ‖bv‖ * ‖e‖ := real_inner_le_norm _ _
      _ ≤ Λ := by rw [he, mul_one]; exact hb
  have hcc : -cc ≤ Λ := by have := neg_abs_le cc; linarith
  have hbr : φ * (-K - μ ^ 2 * (∑ i, ∑ l, A i l * e i * e l) + μ * ∑ i, bv i * e i - cc) ≤ 0 := by
    apply mul_nonpos_of_nonneg_of_nonpos hφ0
    have : μ * ∑ i, bv i * e i ≤ μ * Λ := mul_le_mul_of_nonneg_left hbe hμ
    have : 0 ≤ μ ^ 2 * (∑ i, ∑ l, A i l * e i * e l) := by positivity
    linarith
  have hid : w * (φT - K * φ) -
      w * (∑ i, ∑ l, A i l * φXX i l - μ * ∑ i, (∑ l, A i l * e l) * φX i -
        μ * ∑ i, (∑ l, A l i * e l) * φX i + μ ^ 2 * (∑ i, ∑ l, A i l * e i * e l) * φ) -
      w * (∑ i, bv i * φX i - μ * φ * ∑ i, bv i * e i) - cc * (w * φ) =
      w * ((φT - ∑ i, ∑ l, A i l * φXX i l - ∑ i, b' i * φX i) +
        φ * (-K - μ ^ 2 * (∑ i, ∑ l, A i l * e i * e l) + μ * ∑ i, bv i * e i - cc)) := by
    rw [hb'sum]; ring
  rw [hid]
  exact mul_nonpos_of_nonneg_of_nonpos hw0.le (by linarith)

/-! ### The spatial derivative and the boundary operator -/

/-- The spatial derivative `DΨ = w (D φ − μ φ ⟪e, ·⟫)` as a linear form. -/
@[expose] def bepD (z e : 𝔼) (μ K ρ t₀ Nb : ℝ) (m : ℕ) (X : 𝔼 × ℝ) : 𝔼 →L[ℝ] ℝ :=
  (bepW z e μ K ρ t₀ X * (-8 * (bE ρ t₀ Nb (1 / 8) X.2)⁻¹ ^ (m + 1) *
      pp 3 (1 - bS z ρ t₀ Nb (1 / 8) X.1 X.2) / ρ ^ 2)) • innerSL ℝ (X.1 - z) -
    (bepW z e μ K ρ t₀ X * μ * barrier z ρ t₀ Nb (1 / 8) m X.1 X.2) • innerSL ℝ e

theorem hasFDerivAt_bepF (z e : 𝔼) {μ K ρ t₀ Nb : ℝ} (hρ : ρ ≠ 0) (m : ℕ) {X : 𝔼 × ℝ}
    (hE : 0 < bE ρ t₀ Nb (1 / 8) X.2) :
    HasFDerivAt (fun y => bepF z e μ K ρ t₀ Nb m (y, X.2)) (bepD z e μ K ρ t₀ Nb m X) X.1 := by
  obtain ⟨x, t⟩ := X
  simp only at hE ⊢
  set E := bE ρ t₀ Nb (1 / 8) t with hEdef
  have hE0 : E ≠ 0 := hE.ne'
  have hn2 : HasFDerivAt (fun y : 𝔼 => ‖y - z‖ ^ 2)
      (2 • (innerSL ℝ (x - z)).comp (ContinuousLinearMap.id ℝ 𝔼)) x :=
    ((hasFDerivAt_id x).sub_const z).norm_sq
  have hS : HasFDerivAt (fun y : 𝔼 => bS z ρ t₀ Nb (1 / 8) y t)
      ((ρ ^ 2 * E)⁻¹ • (2 • (innerSL ℝ (x - z)).comp (ContinuousLinearMap.id ℝ 𝔼))) x := by
    have := hn2.const_mul (ρ ^ 2 * E)⁻¹
    refine this.congr_of_eventuallyEq (Eventually.of_forall fun y => ?_)
    simp only [bS, ← hEdef]; field_simp
  have hP := (hasDerivAt_pp 2 (1 - bS z ρ t₀ Nb (1 / 8) x t)).comp_hasFDerivAt x
    (hS.const_sub 1)
  have hφ := hP.const_mul (E⁻¹ ^ m)
  have hlin : HasFDerivAt (fun y : 𝔼 => -K * (t - t₀) - μ * (⟪e, y - z⟫ + ρ))
      (-(μ • innerSL ℝ e)) x := by
    have h1 : HasFDerivAt (fun y : 𝔼 => ⟪e, y - z⟫) (innerSL ℝ e) x := by
      have h0 := (innerSL ℝ e).hasFDerivAt (x := x)
      refine (h0.sub_const ⟪e, z⟫).congr_of_eventuallyEq (Eventually.of_forall fun y => ?_)
      simp [inner_sub_right]
    have h2 := ((h1.add_const ρ).const_mul μ).const_sub (-K * (t - t₀))
    simpa using h2
  have hw := hlin.exp
  have h := hw.mul hφ
  unfold bepF bepW barrier
  refine h.congr_fderiv ?_
  ext v
  simp only [bepD, bepW, barrier, ← hEdef, add_apply, smul_apply, sub_apply, neg_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, innerSL_apply_apply,
    smul_eq_mul, Function.comp_apply]
  push_cast
  field_simp
  simp only [nsmul_eq_mul, pow_succ]
  field_simp
  ring

/-- Where `s ≥ 1`, `Ψ` and `DΨ` vanish. -/
theorem bep_eq_zero_of_one_le (z e : 𝔼) (μ K ρ t₀ Nb : ℝ) (m : ℕ) {X : 𝔼 × ℝ}
    (hs : 1 ≤ bS z ρ t₀ Nb (1 / 8) X.1 X.2) :
    bepF z e μ K ρ t₀ Nb m X = 0 ∧ bepD z e μ K ρ t₀ Nb m X = 0 := by
  have h3 : pp 3 (1 - bS z ρ t₀ Nb (1 / 8) X.1 X.2) = 0 := pp_eq_zero (by norm_num) (by linarith)
  have h4 : pp 4 (1 - bS z ρ t₀ Nb (1 / 8) X.1 X.2) = 0 := pp_eq_zero (by norm_num) (by linarith)
  refine ⟨by simp only [bepF, barrier, h4, mul_zero], ?_⟩
  simp only [bepD, barrier, h3, h4, mul_zero, zero_div, zero_smul, sub_self]

/-- **The boundary operator on `Ψ`**: `DΨ(p) + p⁰ Ψ ≤ 0` if `⟪x − z, p⟫ ≥ 0` and
`p⁰ ≤ μ ⟪e, p⟫`. -/
theorem bep_bdry_nonpos (z e : 𝔼) {μ K ρ t₀ Nb : ℝ} (m : ℕ) {X : 𝔼 × ℝ} {P : 𝔼} {P0 : ℝ}
    (hE : 0 < bE ρ t₀ Nb (1 / 8) X.2) (hP : 0 ≤ ⟪X.1 - z, P⟫) (hP0 : P0 ≤ μ * ⟪e, P⟫) :
    bepD z e μ K ρ t₀ Nb m X P + P0 * bepF z e μ K ρ t₀ Nb m X ≤ 0 := by
  have hw := Real.exp_pos (-K * (X.2 - t₀) - μ * (⟪e, X.1 - z⟫ + ρ))
  have hφ0 : 0 ≤ barrier z ρ t₀ Nb (1 / 8) m X.1 X.2 := by unfold barrier pp; positivity
  have hc : -8 * (bE ρ t₀ Nb (1 / 8) X.2)⁻¹ ^ (m + 1) * pp 3 (1 - bS z ρ t₀ Nb (1 / 8) X.1 X.2) /
      ρ ^ 2 ≤ 0 := by
    have : 0 ≤ (bE ρ t₀ Nb (1 / 8) X.2)⁻¹ ^ (m + 1) * pp 3 (1 - bS z ρ t₀ Nb (1 / 8) X.1 X.2) /
        ρ ^ 2 := by unfold pp; positivity
    have e : -8 * (bE ρ t₀ Nb (1 / 8) X.2)⁻¹ ^ (m + 1) * pp 3 (1 - bS z ρ t₀ Nb (1 / 8) X.1 X.2) /
        ρ ^ 2 = -8 * ((bE ρ t₀ Nb (1 / 8) X.2)⁻¹ ^ (m + 1) *
          pp 3 (1 - bS z ρ t₀ Nb (1 / 8) X.1 X.2) / ρ ^ 2) := by ring
    rw [e]; linarith
  simp only [bepD, bepF, sub_apply, smul_apply, innerSL_apply_apply, smul_eq_mul]
  unfold bepW at *
  set w := Real.exp (-K * (X.2 - t₀) - μ * (⟪e, X.1 - z⟫ + ρ))
  set φ := barrier z ρ t₀ Nb (1 / 8) m X.1 X.2
  set c := -8 * (bE ρ t₀ Nb (1 / 8) X.2)⁻¹ ^ (m + 1) * pp 3 (1 - bS z ρ t₀ Nb (1 / 8) X.1 X.2) /
      ρ ^ 2
  have h1 : w * c * ⟪X.1 - z, P⟫ ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hw.le hc) hP
  have h2 : w * φ * (P0 - μ * ⟪e, P⟫) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hw.le hφ0) (by linarith)
  nlinarith

end ReactionDiffusionLib.LamLou.Internal.Ch01Huska

end
