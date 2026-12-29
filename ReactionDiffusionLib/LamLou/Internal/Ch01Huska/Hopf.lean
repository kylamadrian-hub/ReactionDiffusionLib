/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.LamLou.Internal.Ch01Huska.NoMax
public import ReactionDiffusionLib.LamLou.Internal.Ch01Hopf.StrongMax
import Mathlib.Analysis.Calculus.FDeriv.Extend
import Mathlib.Analysis.Calculus.Deriv.Slope

/-!
# The boundary point lemma for strong supersolutions (internal)

Lam–Lou, Theorem 1.1.7 (G. M. Lieberman, *Second Order Parabolic Differential Equations*, 1996,
Lemma 2.8) for nonnegative strong supersolutions with bounded measurable coefficients: on the
paraboloid shell `O = {R/2 < |x − y|, |x − y|² + s − t < R², t < s}` below `(y, s)`, the
Gaussian barrier `h = e^{−α(|x − y|² + s − t)} − e^{−α R²}` satisfies
`h_t − aⁱʲ D_{ij} h − bⁱ D_i h + K h ≤ −e^{−α R²}` for large `α`; comparison of `ε h` with `v`
(`no_backward_max`, i.e. the parabolic ABP estimate, at a positive maximum of `ε h − v` on
`O ∩ {t ≤ s − η}`) gives `v ≥ ε h` on `O` and, by continuity, at time `s`
(`hopf_barrier_le`). A barrier inequality at a boundary point gives the sign of the derivative
along an outward direction (`fderiv_neg_of_barrier`).

## Main statements

* `ReactionDiffusionLib.LamLou.Internal.Ch01Huska.hopf_barrier_le`
* `ReactionDiffusionLib.LamLou.Internal.Ch01Huska.fderiv_neg_of_barrier`
-/

public section

noncomputable section

namespace ReactionDiffusionLib.LamLou.Internal.Ch01Huska

open MeasureTheory Set Filter TauCeti Metric ReactionDiffusionLib.ParabolicEmbedding
open ReactionDiffusionLib.LamLou.Internal.Ch01KS
open scoped ENNReal Topology RealInnerProductSpace

/-- A continuous positive function has a positive lower bound on a compact set. -/
theorem exists_pos_lb {α : Type*} [TopologicalSpace α] {S : Set α} (hS : IsCompact S)
    {v : α → ℝ} (hc : ContinuousOn v S) (hp : ∀ X ∈ S, 0 < v X) :
    ∃ m : ℝ, 0 < m ∧ ∀ X ∈ S, m ≤ v X := by
  rcases S.eq_empty_or_nonempty with h | h
  · exact ⟨1, one_pos, by simp [h]⟩
  · obtain ⟨X, hX, hmin⟩ := hS.exists_isMinOn h hc
    exact ⟨v X, hp X hX, fun Y hY => hmin hY⟩

/-- The Gaussian profile `φ(r) = e^{−α (r + s)} − e^{−α R²}` and its derivatives. -/
theorem hasDerivAt_gauss (α s R r : ℝ) :
    HasDerivAt (fun r : ℝ => Real.exp (-α * (r + s)) - Real.exp (-α * R ^ 2))
      (-α * Real.exp (-α * (r + s))) r := by
  have h := (((hasDerivAt_id r).add_const s).const_mul (-α)).exp.sub_const
    (Real.exp (-α * R ^ 2))
  simp only [id, mul_one] at h
  exact h.congr_deriv (by ring)

theorem hasDerivAt_gauss' (α s r : ℝ) :
    HasDerivAt (fun r : ℝ => -α * Real.exp (-α * (r + s)))
      (α ^ 2 * Real.exp (-α * (r + s))) r := by
  have h := ((((hasDerivAt_id r).add_const s).const_mul (-α)).exp).const_mul (-α)
  simp only [id, mul_one] at h
  exact h.congr_deriv (by ring)

/-- The algebra of the barrier inequality. -/
theorem gauss_bracket_le {E₀ α lam R n Λ K azz tra bz : ℝ} (hE₀ : 0 < E₀) (hα : 1 ≤ α)
    (hK : 0 ≤ K) (hazz : lam * (R / 2) ^ 2 ≤ azz) (htr : tra ≤ n * Λ)
    (hbz : bz ≤ Λ * R) (hbig : 2 + 2 * n * Λ + 2 * Λ * R + K ≤ α * (lam * R ^ 2)) :
    -1 * (-α * E₀) - 4 * (α ^ 2 * E₀) * azz - 2 * (-α * E₀) * tra - 2 * (-α * E₀) * bz +
      K * E₀ ≤ -E₀ := by
  set P := α * E₀ with hP
  have hP0 : 0 ≤ P := by positivity
  have e1 : P * (α * (lam * R ^ 2)) ≤ 4 * (α ^ 2 * E₀) * azz := by
    have : 4 * (α ^ 2 * E₀) * (lam * (R / 2) ^ 2) ≤ 4 * (α ^ 2 * E₀) * azz :=
      mul_le_mul_of_nonneg_left hazz (by positivity)
    have e : P * (α * (lam * R ^ 2)) = 4 * (α ^ 2 * E₀) * (lam * (R / 2) ^ 2) := by
      rw [hP]; ring
    linarith
  have e2 : 2 * P * tra ≤ 2 * P * (n * Λ) := mul_le_mul_of_nonneg_left htr (by positivity)
  have e3 : 2 * P * bz ≤ 2 * P * (Λ * R) := mul_le_mul_of_nonneg_left hbz (by positivity)
  have e4 : P * (2 + 2 * n * Λ + 2 * Λ * R + K) ≤ P * (α * (lam * R ^ 2)) :=
    mul_le_mul_of_nonneg_left hbig hP0
  have e5 : K * E₀ ≤ K * P := by
    rw [hP]; exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hE₀.le hα) hK
  have e6 : E₀ ≤ P := by rw [hP]; exact le_mul_of_one_le_left hE₀.le hα
  have q1 : -1 * (-α * E₀) = P := by rw [hP]; ring
  have q2 : 2 * (-α * E₀) * tra = -(2 * P * tra) := by rw [hP]; ring
  have q3 : 2 * (-α * E₀) * bz = -(2 * P * bz) := by rw [hP]; ring
  rw [q1, q2, q3]
  nlinarith

/-- The closed shell `{R/2 ≤ |x − y|, |x − y|² + s − t ≤ R², t ≤ c}` is closed. -/
theorem isClosed_shell {n : ℕ} (y : EuclideanSpace ℝ (Fin n)) (R s c : ℝ) :
    IsClosed {X : EuclideanSpace ℝ (Fin n) × ℝ |
      R / 2 ≤ ‖X.1 - y‖ ∧ ‖X.1 - y‖ ^ 2 + (s - X.2) ≤ R ^ 2 ∧ X.2 ≤ c} := by
  have e : {X : EuclideanSpace ℝ (Fin n) × ℝ |
      R / 2 ≤ ‖X.1 - y‖ ∧ ‖X.1 - y‖ ^ 2 + (s - X.2) ≤ R ^ 2 ∧ X.2 ≤ c} =
      {X : EuclideanSpace ℝ (Fin n) × ℝ | R / 2 ≤ ‖X.1 - y‖} ∩
        ({X : EuclideanSpace ℝ (Fin n) × ℝ | ‖X.1 - y‖ ^ 2 + (s - X.2) ≤ R ^ 2} ∩
          {X : EuclideanSpace ℝ (Fin n) × ℝ | X.2 ≤ c}) := rfl
  rw [e]
  exact (isClosed_le continuous_const (by fun_prop)).inter
    ((isClosed_le (by fun_prop) continuous_const).inter
      (isClosed_le continuous_snd continuous_const))

/-- The open shell `{R/2 < |x − y|, |x − y|² + s − t < R², t < c}` is open. -/
theorem isOpen_shell {n : ℕ} (y : EuclideanSpace ℝ (Fin n)) (R s c : ℝ) :
    IsOpen {X : EuclideanSpace ℝ (Fin n) × ℝ |
      R / 2 < ‖X.1 - y‖ ∧ ‖X.1 - y‖ ^ 2 + (s - X.2) < R ^ 2 ∧ X.2 < c} := by
  have e : {X : EuclideanSpace ℝ (Fin n) × ℝ |
      R / 2 < ‖X.1 - y‖ ∧ ‖X.1 - y‖ ^ 2 + (s - X.2) < R ^ 2 ∧ X.2 < c} =
      {X : EuclideanSpace ℝ (Fin n) × ℝ | R / 2 < ‖X.1 - y‖} ∩
        ({X : EuclideanSpace ℝ (Fin n) × ℝ | ‖X.1 - y‖ ^ 2 + (s - X.2) < R ^ 2} ∩
          {X : EuclideanSpace ℝ (Fin n) × ℝ | X.2 < c}) := rfl
  rw [e]
  exact (isOpen_lt continuous_const (by fun_prop)).inter
    ((isOpen_lt (by fun_prop) continuous_const).inter
      (isOpen_lt continuous_snd continuous_const))

/-- Points under the paraboloid lie in the cylinder `B̄_R(y) × [s − R², s]`. -/
theorem mem_cyl_of_para {n : ℕ} {y : EuclideanSpace ℝ (Fin n)} {R s : ℝ} (hR : 0 < R)
    {X : EuclideanSpace ℝ (Fin n) × ℝ} (h1 : ‖X.1 - y‖ ^ 2 + (s - X.2) ≤ R ^ 2) (h2 : X.2 ≤ s) :
    X ∈ closedBall y R ×ˢ Icc (s - R ^ 2) s := by
  refine ⟨mem_closedBall.mpr ?_, ?_, h2⟩
  · rw [dist_eq_norm]
    have : ‖X.1 - y‖ ^ 2 ≤ R ^ 2 := by linarith
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) hR.le two_ne_zero).1 this
  · nlinarith [sq_nonneg ‖X.1 - y‖]

/-- Points strictly under the paraboloid below time `c < s` lie in `B_R(y) × (s − R², c]`. -/
theorem mem_ball_of_para {n : ℕ} {y : EuclideanSpace ℝ (Fin n)} {R s c : ℝ} (hR : 0 < R)
    (hc : c < s) {X : EuclideanSpace ℝ (Fin n) × ℝ} (h0 : R / 2 ≤ ‖X.1 - y‖)
    (h1 : ‖X.1 - y‖ ^ 2 + (s - X.2) ≤ R ^ 2)
    (h2 : X.2 ≤ c) : X.1 ∈ ball y R ∧ s - R ^ 2 < X.2 := by
  refine ⟨mem_ball.mpr ?_, ?_⟩
  · rw [dist_eq_norm]
    have : ‖X.1 - y‖ ^ 2 < R ^ 2 := by linarith
    exact (pow_lt_pow_iff_left₀ (norm_nonneg _) hR.le two_ne_zero).1 this
  · have := pow_le_pow_left₀ (by positivity) h0 2
    nlinarith

/-- The Gaussian profile, as used in the comparison. -/
@[expose] def gaussP (α s R r : ℝ) : ℝ := Real.exp (-α * (r + s)) - Real.exp (-α * R ^ 2)

theorem continuous_gaussP_rho {n : ℕ} (y : EuclideanSpace ℝ (Fin n)) (α s R : ℝ) :
    Continuous fun X : EuclideanSpace ℝ (Fin n) × ℝ => gaussP α s R (rho y (-1) X) := by
  unfold gaussP; have := continuous_rho y (-1); fun_prop

theorem gaussP_rho_eq {n : ℕ} (y : EuclideanSpace ℝ (Fin n)) (α s R : ℝ)
    (X : EuclideanSpace ℝ (Fin n) × ℝ) :
    gaussP α s R (rho y (-1) X) =
      Real.exp (-α * (‖X.1 - y‖ ^ 2 + (s - X.2))) - Real.exp (-α * R ^ 2) := by
  unfold gaussP rho; ring_nf

/-- The operator inequality for `v` against the barrier at points where `v < ε h`. -/
theorem barrier_ineq_pt {n : ℕ} {lam Λ K α ε R s : ℝ} {y : EuclideanSpace ℝ (Fin n)}
    (hlam : 0 < lam) (hΛ : 0 ≤ Λ) (hK : 0 ≤ K) (hα : 1 ≤ α) (hε : 0 < ε)
    (hbig : 2 + 2 * n * Λ + 2 * Λ * R + K ≤ α * (lam * R ^ 2)) (hR : 0 < R)
    {A : Matrix (Fin n) (Fin n) ℝ} {B : EuclideanSpace ℝ (Fin n)}
    {X : EuclideanSpace ℝ (Fin n) × ℝ} {vX vtX : ℝ} {vxX : Fin n → ℝ}
    {vxxX : Fin n → Fin n → ℝ}
    (hell : ∀ ξ : EuclideanSpace ℝ (Fin n), lam * ‖ξ‖ ^ 2 ≤ ∑ i, ∑ k, A i k * ξ i * ξ k)
    (hab : (∀ i k, |A i k| ≤ Λ) ∧ ‖B‖ ≤ Λ) (hzn : R / 2 < ‖X.1 - y‖) (hzR : ‖X.1 - y‖ < R)
    (hpara : ‖X.1 - y‖ ^ 2 + (s - X.2) < R ^ 2)
    (hv : 0 ≤ vtX - ∑ i, ∑ l, A i l * vxxX i l - ∑ i, B i * vxX i + K * vX)
    (hvlt : vX < ε * gaussP α s R (rho y (-1) X)) :
    (ε * (-1 * (-α * Real.exp (-α * (rho y (-1) X + s)))) - vtX) -
      ∑ i, ∑ l, A i l * (ε * (4 * (α ^ 2 * Real.exp (-α * (rho y (-1) X + s))) *
        (X.1 - y) i * (X.1 - y) l + 2 * (-α * Real.exp (-α * (rho y (-1) X + s))) *
          (if i = l then 1 else 0)) - vxxX i l) -
      ∑ i, B i * (ε * (2 * (-α * Real.exp (-α * (rho y (-1) X + s))) * (X.1 - y) i) - vxX i)
      ≤ -(ε * Real.exp (-α * R ^ 2)) := by
  set E₀ := Real.exp (-α * (rho y (-1) X + s)) with hE₀
  have hE₀pos : 0 < E₀ := Real.exp_pos _
  have hρ : rho y (-1) X + s = ‖X.1 - y‖ ^ 2 + (s - X.2) := by simp only [rho]; ring
  have hE₀ge : Real.exp (-α * R ^ 2) ≤ E₀ := by
    rw [hE₀, Real.exp_le_exp, hρ]; nlinarith
  have hsplit : (ε * (-1 * (-α * E₀)) - vtX) -
      ∑ i, ∑ l, A i l * (ε * (4 * (α ^ 2 * E₀) * (X.1 - y) i * (X.1 - y) l +
        2 * (-α * E₀) * (if i = l then 1 else 0)) - vxxX i l) -
      ∑ i, B i * (ε * (2 * (-α * E₀) * (X.1 - y) i) - vxX i) =
      ε * (-1 * (-α * E₀) - ∑ i, ∑ l, A i l * (4 * (α ^ 2 * E₀) * (X.1 - y) i * (X.1 - y) l +
        2 * (-α * E₀) * (if i = l then 1 else 0)) - ∑ i, B i * (2 * (-α * E₀) * (X.1 - y) i)) -
      (vtX - ∑ i, ∑ l, A i l * vxxX i l - ∑ i, B i * vxX i) := by
    simp only [mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]; ring_nf
  rw [hsplit, op_phi_rho A B (X.1 - y) (-1) (-α * E₀) (α ^ 2 * E₀)]
  have hazz : lam * (R / 2) ^ 2 ≤ ∑ i, ∑ l, A i l * (X.1 - y) i * (X.1 - y) l :=
    le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hzn.le 2) hlam.le)
      (hell (X.1 - y))
  have hbr := gauss_bracket_le hE₀pos hα hK hazz (trace_le hab.1)
    ((sum_mul_le_norm_mul _ _).trans (mul_le_mul hab.2 hzR.le (norm_nonneg _) hΛ)) hbig
  have hφE : gaussP α s R (rho y (-1) X) ≤ E₀ := by
    unfold gaussP; rw [← hE₀]; have := Real.exp_pos (-α * R ^ 2); linarith
  have hKv : K * vX ≤ ε * (K * E₀) := by
    have h1 := mul_le_mul_of_nonneg_left hvlt.le hK
    have h2 := mul_le_mul_of_nonneg_left hφE (mul_nonneg hK hε.le)
    nlinarith
  set W := -1 * (-α * E₀) - 4 * (α ^ 2 * E₀) * ∑ i, ∑ l, A i l * (X.1 - y) i * (X.1 - y) l -
    2 * (-α * E₀) * ∑ i, A i i - 2 * (-α * E₀) * ∑ i, B i * (X.1 - y) i with hW
  have h3 : ε * (W + K * E₀) ≤ ε * (-E₀) := mul_le_mul_of_nonneg_left hbr hε.le
  have h4 : ε * Real.exp (-α * R ^ 2) ≤ ε * E₀ := mul_le_mul_of_nonneg_left hE₀ge hε.le
  nlinarith

/-- **Comparison on the shell.** With the constants `α, ε` given, `ε h ≤ v` on the open shell
`O = {R/2 < |x − y|, |x − y|² + s − t < R², t < s}`. -/
theorem hopf_compare {n : ℕ} (hn : 0 < n) {lam Λ K : ℝ} (hlam : 0 < lam) (hΛ : 0 ≤ Λ)
    (hK : 0 ≤ K) {Ω : Set (EuclideanSpace ℝ (Fin n))} {s R α ε m : ℝ}
    {y : EuclideanSpace ℝ (Fin n)} (hR : 0 < R) (hball : ball y R ⊆ Ω) (hRs : R ^ 2 < s)
    (hα : 1 ≤ α) (hε : 0 < ε) (hεm : ε < m)
    (hbig : 2 + 2 * n * Λ + 2 * Λ * R + K ≤ α * (lam * R ^ 2))
    {a : EuclideanSpace ℝ (Fin n) × ℝ → Matrix (Fin n) (Fin n) ℝ}
    {b : EuclideanSpace ℝ (Fin n) × ℝ → EuclideanSpace ℝ (Fin n)}
    (hell : ∀ X ∈ Ω ×ˢ Ioo 0 s, ∀ ξ : EuclideanSpace ℝ (Fin n),
      lam * ‖ξ‖ ^ 2 ≤ ∑ i, ∑ k, a X i k * ξ i * ξ k)
    (hbd : ∀ X ∈ Ω ×ˢ Ioo 0 s, (∀ i k, |a X i k| ≤ Λ) ∧ ‖b X‖ ≤ Λ)
    (ham : ∀ i k, AEStronglyMeasurable (fun X => a X i k) (volume.restrict (Ω ×ˢ Ioo 0 s)))
    (hbm : ∀ i, AEStronglyMeasurable (fun X => b X i) (volume.restrict (Ω ×ˢ Ioo 0 s)))
    {v : EuclideanSpace ℝ (Fin n) × ℝ → ℝ}
    (hvc : ContinuousOn v (closedBall y R ×ˢ Icc (s - R ^ 2) s))
    (hvnn : ∀ X ∈ closedBall y R ×ˢ Icc (s - R ^ 2) s, 0 ≤ v X)
    (hvm : ∀ X ∈ sphere y (R / 2) ×ˢ Icc (s - R ^ 2) s,
      ‖X.1 - y‖ ^ 2 + (s - X.2) ≤ R ^ 2 → m ≤ v X)
    (hsup : ∀ Q' : Set (EuclideanSpace ℝ (Fin n) × ℝ), IsOpen Q' → IsCompact (closure Q') →
      closure Q' ⊆ Ω ×ˢ Ioo 0 s →
      ∃ (vt : EuclideanSpace ℝ (Fin n) × ℝ → ℝ) (vx : Fin n → EuclideanSpace ℝ (Fin n) × ℝ → ℝ)
        (vxx : Fin n → Fin n → EuclideanSpace ℝ (Fin n) × ℝ → ℝ),
        IsW21pSobolev ((n : ℝ) + 1) Q' (fun X => (v X : ℂ)) (fun X => (vt X : ℂ))
          (fun i X => (vx i X : ℂ)) (fun i j X => (vxx i j X : ℂ)) ∧
        ∀ᵐ X ∂(volume.restrict Q'),
          0 ≤ vt X - ∑ i, ∑ l, a X i l * vxx i l X - ∑ i, b X i * vx i X + K * v X)
    (X₁ : EuclideanSpace ℝ (Fin n) × ℝ) (h1 : R / 2 < ‖X₁.1 - y‖)
    (h2 : ‖X₁.1 - y‖ ^ 2 + (s - X₁.2) < R ^ 2) (h3 : X₁.2 < s) :
    ε * gaussP α s R (rho y (-1) X₁) ≤ v X₁ := by
  by_contra hcon
  rw [not_le] at hcon
  set C₀ := closedBall y R ×ˢ Icc (s - R ^ 2) s with hC₀
  set η : ℝ := (s - X₁.2) / 2 with hη
  have hη0 : 0 < η := by rw [hη]; linarith
  set Kη : Set (EuclideanSpace ℝ (Fin n) × ℝ) :=
    {X | R / 2 ≤ ‖X.1 - y‖ ∧ ‖X.1 - y‖ ^ 2 + (s - X.2) ≤ R ^ 2 ∧ X.2 ≤ s - 2 * η} with hKη
  have hKηC : Kη ⊆ C₀ := fun X hX => mem_cyl_of_para hR hX.2.1 (by linarith [hX.2.2])
  have hKηc : IsCompact Kη :=
    ((isCompact_closedBall y R).prod isCompact_Icc).of_isClosed_subset
      (isClosed_shell y R s (s - 2 * η)) hKηC
  have hX₁K : X₁ ∈ Kη := ⟨h1.le, h2.le, by rw [hη]; linarith⟩
  set z' : EuclideanSpace ℝ (Fin n) × ℝ → ℝ := fun X => ε * gaussP α s R (rho y (-1) X) - v X
    with hz'
  have hz'c : ContinuousOn z' C₀ :=
    (continuous_const.mul (continuous_gaussP_rho y α s R)).continuousOn.sub hvc
  obtain ⟨X', hX'K, hmax⟩ := hKηc.exists_isMaxOn ⟨X₁, hX₁K⟩ (hz'c.mono hKηC)
  have hmax' : ∀ Y ∈ Kη, z' Y ≤ z' X' := fun Y hY => hmax hY
  have hz'X' : 0 < z' X' := by
    have := hmax' X₁ hX₁K; simp only [hz'] at this ⊢; linarith
  have hX'C := hKηC hX'K
  have hg1 : gaussP α s R (rho y (-1) X') ≤ 1 := by
    rw [gaussP_rho_eq]
    have h1 : Real.exp (-α * (‖X'.1 - y‖ ^ 2 + (s - X'.2))) ≤ 1 := by
      rw [Real.exp_le_one_iff]
      have : 0 ≤ ‖X'.1 - y‖ ^ 2 + (s - X'.2) := by
        nlinarith [sq_nonneg ‖X'.1 - y‖, hX'K.2.2]
      nlinarith
    have := Real.exp_pos (-α * R ^ 2); linarith
  have hin : R / 2 < ‖X'.1 - y‖ := by
    rcases hX'K.1.lt_or_eq with h | h
    · exact h
    · exfalso
      have hS : X' ∈ sphere y (R / 2) ×ˢ Icc (s - R ^ 2) s :=
        ⟨mem_sphere.mpr (by rw [dist_eq_norm]; exact h.symm), hX'C.2⟩
      have hm := hvm X' hS hX'K.2.1
      have : z' X' ≤ ε * 1 - m := by
        simp only [hz']
        have := mul_le_mul_of_nonneg_left hg1 hε.le
        linarith
      linarith
  have hout : ‖X'.1 - y‖ ^ 2 + (s - X'.2) < R ^ 2 := by
    rcases hX'K.2.1.lt_or_eq with h | h
    · exact h
    · exfalso
      have h0 : gaussP α s R (rho y (-1) X') = 0 := by rw [gaussP_rho_eq, h]; ring
      have := hvnn X' hX'C
      have : z' X' ≤ 0 := by simp only [hz', h0]; linarith
      linarith
  set O' : Set (EuclideanSpace ℝ (Fin n) × ℝ) :=
    {X | R / 2 < ‖X.1 - y‖ ∧ ‖X.1 - y‖ ^ 2 + (s - X.2) < R ^ 2 ∧ X.2 < s - η} with hO'
  have hO'o : IsOpen O' := isOpen_shell y R s (s - η)
  have hO'cl : closure O' ⊆ {X | R / 2 ≤ ‖X.1 - y‖ ∧ ‖X.1 - y‖ ^ 2 + (s - X.2) ≤ R ^ 2 ∧
      X.2 ≤ s - η} :=
    closure_minimal (fun X hX => ⟨hX.1.le, hX.2.1.le, hX.2.2.le⟩) (isClosed_shell y R s _)
  have hO'sub : closure O' ⊆ Ω ×ˢ Ioo 0 s := by
    intro X hX
    obtain ⟨h1, h2, h3⟩ := hO'cl hX
    obtain ⟨hb, ht⟩ := mem_ball_of_para hR (show s - η < s by linarith) h1 h2 h3
    exact ⟨hball hb, by linarith, by linarith⟩
  have hO'C : O' ⊆ C₀ := fun X hX => mem_cyl_of_para hR hX.2.1.le (by linarith [hX.2.2])
  have hO'cc : IsCompact (closure O') :=
    ((isCompact_closedBall y R).prod isCompact_Icc).of_isClosed_subset isClosed_closure
      (hO'cl.trans fun X hX => mem_cyl_of_para hR hX.2.1 (by linarith [hX.2.2]))
  have hX'O' : X' ∈ O' := ⟨hin, hout, by linarith [hX'K.2.2]⟩
  set Q := O' ∩ z' ⁻¹' Ioi 0 with hQ
  have hQo : IsOpen Q := (hz'c.mono hO'C).isOpen_inter_preimage hO'o isOpen_Ioi
  have hQO' : Q ⊆ O' := inter_subset_left
  have hQΩ : Q ⊆ Ω ×ˢ Ioo 0 s := hQO'.trans (subset_closure.trans hO'sub)
  obtain ⟨vt, vx, vxx, hvW, hvineq⟩ := hsup O' hO'o hO'cc hO'sub
  have hQb : Bornology.IsBounded Q :=
    ((isCompact_closedBall y R).prod isCompact_Icc).isBounded.subset (hQO'.trans hO'C)
  have hhW := isW21pSobolev_phi_rho (p := (n : ℝ) + 1) hQo hQb y (-1)
    (φ := gaussP α s R) (φ' := fun r => -α * Real.exp (-α * (r + s)))
    (φ'' := fun r => α ^ 2 * Real.exp (-α * (r + s))) (fun r => hasDerivAt_gauss α s R r)
    (fun r => hasDerivAt_gauss' α s r) (by fun_prop)
  have hz'W := isW21pSobolev_comb ε hhW (isW21pSobolev_mono hQO' hvW)
  have hrs : volume.restrict Q ≤ volume.restrict (Ω ×ˢ Ioo 0 s) :=
    Measure.restrict_mono hQΩ le_rfl
  refine no_backward_max hn hlam hΛ (δ := ε * Real.exp (-α * R ^ 2)) (by positivity) hQo
    (fun X hX => hell X (hQΩ hX)) (fun X hX => hbd X (hQΩ hX))
    (fun i k => (ham i k).mono_measure hrs) (fun i => (hbm i).mono_measure hrs) hz'W ?_
    (hz'c.mono (hQO'.trans hO'C)) (X₀ := X') ⟨hX'O', hz'X'⟩
    (fun Y hYQ hYt => hmax' Y ⟨hYQ.1.1.le, hYQ.1.2.1.le, hYt.trans hX'K.2.2⟩)
  have hae := ae_restrict_of_ae_restrict_of_subset hQO' hvineq
  filter_upwards [hae, ae_restrict_mem hQo.measurableSet] with X hX hXQ
  have hzR : ‖X.1 - y‖ < R := by
    have := (mem_ball_of_para hR (show s - η < s by linarith) hXQ.1.1.le hXQ.1.2.1.le
      hXQ.1.2.2.le).1
    rwa [mem_ball, dist_eq_norm] at this
  have hvlt : v X < ε * gaussP α s R (rho y (-1) X) := by
    have := hXQ.2; simp only [hz', mem_preimage, mem_Ioi] at this; linarith
  exact barrier_ineq_pt hlam hΛ hK hα hε hbig hR (hell X (hQΩ hXQ)) (hbd X (hQΩ hXQ))
    hXQ.1.1 hzR hXQ.1.2.1 hX hvlt

/-- **Barrier comparison of the boundary point lemma** (strong form). Let `0 < n`,
`ball y R ⊆ Ω`, `R² < s`, coefficients `λ`-elliptic and `Λ`-bounded measurable on `Ω × (0, s)`,
`v` continuous and `≥ 0` on `B̄_R(y) × [s − R², s]`, `> 0` on `B_R(y) × (s − R², s]`, and a
strong solution of `v_t − aⁱʲ D_{ij} v − bⁱ D_i v + K v ≥ 0` on every `Q' ⋐ Ω × (0, s)`. Then
`v(x, s) ≥ ε (e^{−α|x − y|²} − e^{−α R²})` for `R/2 < |x − y| < R`, for some `ε, α > 0`. -/
theorem hopf_barrier_le {n : ℕ} (hn : 0 < n) {lam Λ K : ℝ} (hlam : 0 < lam) (hΛ : 0 ≤ Λ)
    (hK : 0 ≤ K) {Ω : Set (EuclideanSpace ℝ (Fin n))} {s R : ℝ} {y : EuclideanSpace ℝ (Fin n)}
    (hR : 0 < R) (hball : ball y R ⊆ Ω) (hRs : R ^ 2 < s)
    {a : EuclideanSpace ℝ (Fin n) × ℝ → Matrix (Fin n) (Fin n) ℝ}
    {b : EuclideanSpace ℝ (Fin n) × ℝ → EuclideanSpace ℝ (Fin n)}
    (hell : ∀ X ∈ Ω ×ˢ Ioo 0 s, ∀ ξ : EuclideanSpace ℝ (Fin n),
      lam * ‖ξ‖ ^ 2 ≤ ∑ i, ∑ k, a X i k * ξ i * ξ k)
    (hbd : ∀ X ∈ Ω ×ˢ Ioo 0 s, (∀ i k, |a X i k| ≤ Λ) ∧ ‖b X‖ ≤ Λ)
    (ham : ∀ i k, AEStronglyMeasurable (fun X => a X i k) (volume.restrict (Ω ×ˢ Ioo 0 s)))
    (hbm : ∀ i, AEStronglyMeasurable (fun X => b X i) (volume.restrict (Ω ×ˢ Ioo 0 s)))
    {v : EuclideanSpace ℝ (Fin n) × ℝ → ℝ}
    (hvc : ContinuousOn v (closedBall y R ×ˢ Icc (s - R ^ 2) s))
    (hvnn : ∀ X ∈ closedBall y R ×ˢ Icc (s - R ^ 2) s, 0 ≤ v X)
    (hvpos : ∀ X ∈ ball y R ×ˢ Ioc (s - R ^ 2) s, 0 < v X)
    (hsup : ∀ Q' : Set (EuclideanSpace ℝ (Fin n) × ℝ), IsOpen Q' → IsCompact (closure Q') →
      closure Q' ⊆ Ω ×ˢ Ioo 0 s →
      ∃ (vt : EuclideanSpace ℝ (Fin n) × ℝ → ℝ) (vx : Fin n → EuclideanSpace ℝ (Fin n) × ℝ → ℝ)
        (vxx : Fin n → Fin n → EuclideanSpace ℝ (Fin n) × ℝ → ℝ),
        IsW21pSobolev ((n : ℝ) + 1) Q' (fun X => (v X : ℂ)) (fun X => (vt X : ℂ))
          (fun i X => (vx i X : ℂ)) (fun i j X => (vxx i j X : ℂ)) ∧
        ∀ᵐ X ∂(volume.restrict Q'),
          0 ≤ vt X - ∑ i, ∑ l, a X i l * vxx i l X - ∑ i, b X i * vx i X + K * v X) :
    ∃ ε α : ℝ, 0 < ε ∧ 0 < α ∧ ∀ x : EuclideanSpace ℝ (Fin n), R / 2 < ‖x - y‖ →
      ‖x - y‖ < R → ε * (Real.exp (-α * ‖x - y‖ ^ 2) - Real.exp (-α * R ^ 2)) ≤ v (x, s) := by
  set C₀ : Set (EuclideanSpace ℝ (Fin n) × ℝ) := closedBall y R ×ˢ Icc (s - R ^ 2) s with hC₀
  -- a lower bound of `v` on the part of the inner cylinder under the paraboloid
  set Sin : Set (EuclideanSpace ℝ (Fin n) × ℝ) := sphere y (R / 2) ×ˢ Icc (s - R ^ 2 * 3 / 4) s
  have hR2 : 0 < R ^ 2 := by positivity
  have hSinc : IsCompact Sin := (isCompact_sphere _ _).prod isCompact_Icc
  have hSinC : Sin ⊆ C₀ := prod_mono (sphere_subset_closedBall.trans
    (closedBall_subset_closedBall (by linarith))) (Icc_subset_Icc (by linarith) le_rfl)
  obtain ⟨m, hm, hmle⟩ := exists_pos_lb hSinc (hvc.mono hSinC) fun X hX => hvpos X
    ⟨mem_ball.mpr (by rw [mem_sphere.mp hX.1]; linarith), by linarith [hX.2.1], hX.2.2⟩
  set α : ℝ := 1 + (2 + 2 * n * Λ + 2 * Λ * R + K) / (lam * R ^ 2) with hαdef
  have hq : 0 ≤ (2 + 2 * n * Λ + 2 * Λ * R + K) / (lam * R ^ 2) := by positivity
  have hα1 : 1 ≤ α := by linarith
  have hbig : 2 + 2 * n * Λ + 2 * Λ * R + K ≤ α * (lam * R ^ 2) := by
    have h1 : (2 + 2 * n * Λ + 2 * Λ * R + K) / (lam * R ^ 2) * (lam * R ^ 2) =
        2 + 2 * n * Λ + 2 * Λ * R + K := by field_simp
    have h2 : 0 ≤ lam * R ^ 2 := by positivity
    rw [hαdef, add_mul, one_mul, h1]; linarith
  have hε0 : 0 < m / 2 := by positivity
  -- `v ≥ m` on the inner sphere where it meets the shell
  have hvm : ∀ X ∈ sphere y (R / 2) ×ˢ Icc (s - R ^ 2) s,
      ‖X.1 - y‖ ^ 2 + (s - X.2) ≤ R ^ 2 → m ≤ v X := by
    intro X hX hpara
    have hn : ‖X.1 - y‖ = R / 2 := by rw [← dist_eq_norm]; exact mem_sphere.mp hX.1
    refine hmle X ⟨hX.1, ?_, hX.2.2⟩
    rw [hn] at hpara; nlinarith
  refine ⟨m / 2, α, hε0, by linarith, fun x hx1 hx2 => ?_⟩
  have hxR2 : ‖x - y‖ ^ 2 < R ^ 2 := pow_lt_pow_left₀ hx2 (norm_nonneg _) two_ne_zero
  set τ : ℝ := R ^ 2 - ‖x - y‖ ^ 2 with hτ
  have hτ0 : 0 < τ := by rw [hτ]; linarith
  set S : Set (EuclideanSpace ℝ (Fin n) × ℝ) := {x} ×ˢ Ioo (s - τ) s with hS
  have hcl : (x, s) ∈ closure S := by
    rw [hS, closure_prod_eq, closure_singleton, closure_Ioo (by linarith)]
    exact ⟨rfl, by linarith, le_rfl⟩
  have hSC : S ⊆ C₀ := by
    rintro ⟨z, t⟩ ⟨hz, ht⟩
    obtain rfl : z = x := hz
    exact mem_cyl_of_para hR (by simp only; linarith [ht.1]) ht.2.le
  have hxsC : (x, s) ∈ C₀ := mem_cyl_of_para hR (by simp only; linarith) le_rfl
  have hgc : Continuous fun X : EuclideanSpace ℝ (Fin n) × ℝ =>
      m / 2 * gaussP α s R (rho y (-1) X) := continuous_const.mul (continuous_gaussP_rho y α s R)
  have key := ContinuousWithinAt.closure_le hcl hgc.continuousWithinAt
    ((hvc _ hxsC).mono hSC) (fun X hX => by
      obtain ⟨z, t⟩ := X
      obtain ⟨hz, ht⟩ := hX
      rw [show z = x from hz]
      exact hopf_compare hn hlam hΛ hK hR hball hRs hα1 hε0 (by linarith) hbig hell hbd ham
        hbm hvc hvnn hvm hsup (x, t) hx1 (by simp only; linarith [ht.1]) ht.2)
  rw [gaussP_rho_eq] at key
  simpa using key

/-- **Sign of the derivative from a barrier.** If `f(x₁, s) + ε (e^{−α|x − y|²} − e^{−α R²}) ≤
f(x, s)` for `R/2 < |x − y| < R`, where `|x₁ − y| = R`, `ball y R ⊆ Ω`, `⟪p, x₁ − y⟫ > 0`, and
`D f` is the spatial derivative of `f` in `Ω × I`, continuous within `Ω̄ × I` at `(x₁, s)`,
then `D f(x₁, s) p < 0`. -/
theorem fderiv_neg_of_barrier {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))} {I : Set ℝ}
    {f : EuclideanSpace ℝ (Fin n) × ℝ → ℝ}
    {Df : EuclideanSpace ℝ (Fin n) × ℝ → EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ}
    {x₁ y p : EuclideanSpace ℝ (Fin n)} {s R ε α : ℝ} (hR : 0 < R) (hε : 0 < ε) (hα : 0 < α)
    (hx₁ : ‖x₁ - y‖ = R) (hp : 0 < ⟪p, x₁ - y⟫) (hball : ball y R ⊆ Ω) (hs : s ∈ I)
    (hDc : ContinuousWithinAt Df (closure Ω ×ˢ I) (x₁, s))
    (hfc : ContinuousWithinAt f (closure Ω ×ˢ I) (x₁, s))
    (hD : ∀ X ∈ Ω ×ˢ I, HasFDerivAt (fun z => f (z, X.2)) (Df X) X.1)
    (hbar : ∀ x : EuclideanSpace ℝ (Fin n), R / 2 < ‖x - y‖ → ‖x - y‖ < R →
      f (x₁, s) + ε * (Real.exp (-α * ‖x - y‖ ^ 2) - Real.exp (-α * R ^ 2)) ≤ f (x, s)) :
    Df (x₁, s) p < 0 := by
  set g : ℝ → ℝ := fun h => f (x₁ - h • p, s) with hg
  set H : ℝ → ℝ := fun h => Real.exp (-α * ‖x₁ - h • p - y‖ ^ 2) - Real.exp (-α * R ^ 2)
    with hH
  -- eventually the segment lies in the shell
  have hp' : 0 < ⟪p, x₁ - y⟫ := hp
  have hev1 : ∀ᶠ h in 𝓝[>] (0 : ℝ), x₁ - h • p ∈ ball y R :=
    Ch01Hopf.eventually_sub_smul_mem_ball hR hx₁ hp'
  have hcont_seg : Continuous fun h : ℝ => ‖x₁ - h • p - y‖ := by fun_prop
  have hev2 : ∀ᶠ h in 𝓝[>] (0 : ℝ), R / 2 < ‖x₁ - h • p - y‖ := by
    have : Tendsto (fun h : ℝ => ‖x₁ - h • p - y‖) (𝓝 0) (𝓝 R) := by
      have := hcont_seg.tendsto 0; simpa [hx₁] using this
    exact (this.eventually (lt_mem_nhds (by linarith))).filter_mono nhdsWithin_le_nhds
  obtain ⟨h₀, hh₀, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 (hev1.and hev2)
  have hseg : ∀ h ∈ Ioo 0 h₀, x₁ - h • p ∈ Ω ∧ x₁ - h • p ∈ ball y R ∧
      R / 2 < ‖x₁ - h • p - y‖ := fun h hh => ⟨hball (hsub hh).1, (hsub hh).1, (hsub hh).2⟩
  have hgd : ∀ h ∈ Ioo 0 h₀, HasDerivAt g (Df (x₁ - h • p, s) (-p)) h := by
    intro h hh
    have hl : HasDerivAt (fun h : ℝ => x₁ - h • p) (-p) h := by
      simpa using ((hasDerivAt_id h).smul_const p).const_sub x₁
    have hf := hD (x₁ - h • p, s) ⟨(hseg h hh).1, hs⟩
    exact hf.comp_hasDerivAt h hl
  -- limit of the derivative
  have hmapto : Tendsto (fun h : ℝ => ((x₁ - h • p, s) : EuclideanSpace ℝ (Fin n) × ℝ))
      (𝓝[>] 0) (𝓝[closure Ω ×ˢ I] (x₁, s)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have : Continuous fun h : ℝ => ((x₁ - h • p, s) : EuclideanSpace ℝ (Fin n) × ℝ) := by
        fun_prop
      have := this.tendsto 0
      simp only [zero_smul, sub_zero] at this
      exact this.mono_left nhdsWithin_le_nhds
    · filter_upwards [Ioo_mem_nhdsGT hh₀] with h hh
      exact ⟨subset_closure (hseg h hh).1, hs⟩
  have hdlim : Tendsto (fun h => deriv g h) (𝓝[>] 0) (𝓝 (Df (x₁, s) (-p))) := by
    have h1 : Tendsto (fun h : ℝ => Df (x₁ - h • p, s) (-p)) (𝓝[>] 0)
        (𝓝 (Df (x₁, s) (-p))) := by
      have := (hDc.tendsto.comp hmapto)
      exact ((ContinuousLinearMap.apply ℝ ℝ (-p)).continuous.tendsto _).comp this
    refine h1.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT hh₀] with h hh
    exact (hgd h hh).deriv.symm
  have hgc0 : ContinuousWithinAt g (Ioo 0 h₀) 0 := by
    have := hfc.tendsto.comp hmapto
    have h2 : g 0 = f (x₁, s) := by simp [hg]
    refine (tendsto_nhdsWithin_mono_left Ioo_subset_Ioi_self ?_)
    rw [h2]; exact this
  have hgdiff : DifferentiableOn ℝ g (Ioo 0 h₀) := fun h hh =>
    (hgd h hh).differentiableAt.differentiableWithinAt
  have hgright := hasDerivWithinAt_Ici_of_tendsto_deriv hgdiff hgc0 (Ioo_mem_nhdsGT hh₀) hdlim
  -- the derivative of `H` at `0`
  have hHd : HasDerivAt H (2 * α * Real.exp (-α * R ^ 2) * ⟪x₁ - y, p⟫) 0 := by
    have hl : HasDerivAt (fun h : ℝ => x₁ - h • p - y) (-p) 0 := by
      simpa using (((hasDerivAt_id (0 : ℝ)).smul_const p).const_sub x₁).sub_const y
    have h2 := ((hl.norm_sq).const_mul (-α)).exp.sub_const (Real.exp (-α * R ^ 2))
    convert h2 using 1
    simp only [zero_smul, sub_zero, hx₁, inner_neg_right]
    ring
  -- compare slopes
  have hsg := (hasDerivWithinAt_iff_tendsto_slope' (s := Ioi (0 : ℝ)) (lt_irrefl (0 : ℝ))).1
    (hgright.mono Ioi_subset_Ici_self)
  have hsH := (hasDerivWithinAt_iff_tendsto_slope' (s := Ioi (0 : ℝ)) (lt_irrefl (0 : ℝ))).1
    hHd.hasDerivWithinAt
  have hlim := le_of_tendsto_of_tendsto (hsH.const_mul ε) hsg (by
    filter_upwards [Ioo_mem_nhdsGT hh₀] with h hh
    have hb := hbar (x₁ - h • p) (hseg h hh).2.2 (by
      have := (hseg h hh).2.1; rwa [mem_ball, dist_eq_norm] at this)
    have hH0 : H 0 = 0 := by simp [hH, hx₁]
    have hg0 : g 0 = f (x₁, s) := by simp [hg]
    rw [slope_def_field, slope_def_field, hH0, hg0, sub_zero, sub_zero, mul_div_assoc']
    have hpos : (0 : ℝ) < h := hh.1
    exact div_le_div_of_nonneg_right (by simp only [hg, hH] at hb ⊢; linarith) hpos.le)
  have hpi : 0 < ⟪x₁ - y, p⟫ := by rw [real_inner_comm]; exact hp
  have he : 0 < ε * (2 * α * Real.exp (-α * R ^ 2) * ⟪x₁ - y, p⟫) := by positivity
  rw [map_neg] at hlim
  linarith

end ReactionDiffusionLib.LamLou.Internal.Ch01Huska
