/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.LamLou.Internal.Ch01KS.StrongABP
public import ReactionDiffusionLib.LamLou.Internal.Ch01KS.ClassicalW21

/-!
# No backward maximum for strict strong subsolutions (internal)

For `z ∈ W^{2,1}_{n+1}(Q)` continuous with `z_t − aⁱʲ D_{ij} z − bⁱ D_i z ≤ −δ < 0` a.e. in an
open `Q`, no point `X₀ ∈ Q` satisfies `z ≤ z(X₀)` on `{Y ∈ Q : Y.2 ≤ X₀.2}`
(`no_backward_max`). Proof: on a small cylinder `B̄_r(x₀) × [t₀ − r², t₀]`, the function
`ζ = z − z(X₀) + θ (1 − (|x − x₀|² + t₀ − t)/r²)` is `≤ 0` on the parabolic boundary and
`ζ_t − aⁱʲ D_{ij} ζ − bⁱ D_i ζ ≤ 0` for small `θ`, so the parabolic ABP estimate
(`Ch01KS.strong_abp`) gives `ζ(X₀) = θ ≤ 0`. This replaces the pointwise argument at a maximum
of the classical maximum principle for strong solutions (bounded measurable coefficients).

The file also provides the classical fields of functions `φ(|x − y|² + β t)`
(`isW21pSobolev_phi_rho`, `op_phi_rho`), used for the barriers of the boundary point lemma.

## Main statements

* `ReactionDiffusionLib.LamLou.Internal.Ch01Huska.isW21pSobolev_phi_rho`
* `ReactionDiffusionLib.LamLou.Internal.Ch01Huska.no_backward_max`
-/

public section

noncomputable section

namespace ReactionDiffusionLib.LamLou.Internal.Ch01Huska

open MeasureTheory Set Filter TauCeti Metric ReactionDiffusionLib.ParabolicEmbedding
open ReactionDiffusionLib.LamLou.Internal.Ch01KS
open scoped ENNReal Topology RealInnerProductSpace

/-- `ρ(X) = ‖X.1 − y‖² + β X.2`. -/
@[expose] def rho {n : ℕ} (y : EuclideanSpace ℝ (Fin n)) (β : ℝ)
    (X : EuclideanSpace ℝ (Fin n) × ℝ) : ℝ :=
  ‖X.1 - y‖ ^ 2 + β * X.2

theorem continuous_rho {n : ℕ} (y : EuclideanSpace ℝ (Fin n)) (β : ℝ) :
    Continuous (rho y β) := by
  unfold rho; fun_prop

theorem hasFDerivAt_rho {n : ℕ} (y : EuclideanSpace ℝ (Fin n)) (β : ℝ)
    (X : EuclideanSpace ℝ (Fin n) × ℝ) :
    HasFDerivAt (rho y β)
      (2 • (innerSL ℝ (X.1 - y)).comp (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin n)) ℝ) +
        β • ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin n)) ℝ) X := by
  have h1 : HasFDerivAt (fun X : EuclideanSpace ℝ (Fin n) × ℝ => X.1 - y)
      (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin n)) ℝ) X := hasFDerivAt_fst.sub_const y
  have h3 : HasFDerivAt (fun X : EuclideanSpace ℝ (Fin n) × ℝ => β * X.2)
      (β • ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin n)) ℝ) X :=
    hasFDerivAt_snd.const_mul β
  exact h1.norm_sq.add h3

theorem hasLineDerivAt_rho_t {n : ℕ} (y : EuclideanSpace ℝ (Fin n)) (β : ℝ)
    (X : EuclideanSpace ℝ (Fin n) × ℝ) :
    HasLineDerivAt ℝ (rho y β) β X ((0 : EuclideanSpace ℝ (Fin n)), (1 : ℝ)) := by
  have h := (hasFDerivAt_rho y β X).hasLineDerivAt ((0 : EuclideanSpace ℝ (Fin n)), (1 : ℝ))
  simpa using h

theorem hasLineDerivAt_rho_x {n : ℕ} (y : EuclideanSpace ℝ (Fin n)) (β : ℝ)
    (X : EuclideanSpace ℝ (Fin n) × ℝ) (i : Fin n) :
    HasLineDerivAt ℝ (rho y β) (2 * (X.1 - y) i) X (EuclideanSpace.single i (1 : ℝ), 0) := by
  have h := (hasFDerivAt_rho y β X).hasLineDerivAt (EuclideanSpace.single i (1 : ℝ), (0 : ℝ))
  simpa [EuclideanSpace.inner_single_right] using h

/-- The coordinate `(X.1 − y)ᵢ` has line derivative `δᵢₗ` along `(eₗ, 0)`. -/
theorem hasLineDerivAt_coord {n : ℕ} (y : EuclideanSpace ℝ (Fin n))
    (X : EuclideanSpace ℝ (Fin n) × ℝ) (i l : Fin n) :
    HasLineDerivAt ℝ (fun X : EuclideanSpace ℝ (Fin n) × ℝ => (X.1 - y) i)
      (if i = l then 1 else 0) X (EuclideanSpace.single l (1 : ℝ), 0) := by
  unfold HasLineDerivAt
  have he : (fun t : ℝ => ((X + t • (EuclideanSpace.single l (1 : ℝ), (0 : ℝ))).1 - y) i) =
      fun t => (X.1 - y) i + t * (if i = l then 1 else 0) := by
    funext t
    simp only [Prod.fst_add, Prod.smul_fst, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply,
      smul_eq_mul, PiLp.single_apply]
    split_ifs <;> ring
  rw [he]
  simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (if i = l then (1 : ℝ) else 0)).const_add
    ((X.1 - y) i)

theorem hasLineDerivAt_comp_of {n : ℕ} {f : EuclideanSpace ℝ (Fin n) × ℝ → ℝ} {g g' : ℝ → ℝ}
    {X v : EuclideanSpace ℝ (Fin n) × ℝ} {f' : ℝ} (hg : HasDerivAt g (g' (f X)) (f X))
    (hf : HasLineDerivAt ℝ f f' X v) :
    HasLineDerivAt ℝ (fun X => g (f X)) (g' (f X) * f') X v := by
  unfold HasLineDerivAt at *
  exact HasDerivAt.comp_of_eq (0 : ℝ) hg hf (by simp)

/-- **Classical fields of `φ(ρ)`**, `ρ = |x − y|² + β t`: `∂_t = β φ'(ρ)`,
`D_i = 2 φ'(ρ) (x − y)_i`, `D_l D_i = 4 φ''(ρ) (x − y)_i (x − y)_l + 2 φ'(ρ) δ_{il}`, in
`W^{2,1}_p(Q)` for `Q` open and bounded. -/
theorem isW21pSobolev_phi_rho {n : ℕ} {p : ℝ} {Q : Set (EuclideanSpace ℝ (Fin n) × ℝ)}
    (hQ : IsOpen Q) (hQb : Bornology.IsBounded Q) (y : EuclideanSpace ℝ (Fin n)) (β : ℝ)
    {φ φ' φ'' : ℝ → ℝ} (hφ : ∀ r, HasDerivAt φ (φ' r) r) (hφ' : ∀ r, HasDerivAt φ' (φ'' r) r)
    (hc'' : Continuous φ'') :
    IsW21pSobolev p Q (fun X => ((φ (rho y β X) : ℝ) : ℂ))
      (fun X => ((β * φ' (rho y β X) : ℝ) : ℂ))
      (fun i X => ((2 * φ' (rho y β X) * (X.1 - y) i : ℝ) : ℂ))
      (fun i l X => ((4 * φ'' (rho y β X) * (X.1 - y) i * (X.1 - y) l +
        2 * φ' (rho y β X) * (if i = l then 1 else 0) : ℝ) : ℂ)) := by
  have hc : Continuous φ := continuous_iff_continuousAt.2 fun r => (hφ r).continuousAt
  have hc' : Continuous φ' := continuous_iff_continuousAt.2 fun r => (hφ' r).continuousAt
  have hρ := continuous_rho y β
  have hco (i : Fin n) : Continuous fun X : EuclideanSpace ℝ (Fin n) × ℝ => (X.1 - y) i := by
    fun_prop
  refine isW21pSobolev_of_classical hQ hQb.isCompact_closure subset_closure
    (hc.comp hρ).continuousOn ((continuous_const.mul (hc'.comp hρ))).continuousOn
    (fun i => ((continuous_const.mul (hc'.comp hρ)).mul (hco i)).continuousOn)
    (fun i l => (((continuous_const.mul (hc''.comp hρ)).mul (hco i)).mul (hco l) |>.add
      ((continuous_const.mul (hc'.comp hρ)).mul continuous_const)).continuousOn)
    (fun X _ => ?_) (fun X _ i => ?_) (fun X _ i l => ?_)
  · exact (hasLineDerivAt_comp_of (hφ _) (hasLineDerivAt_rho_t y β X)).congr_deriv (by ring)
  · exact (hasLineDerivAt_comp_of (hφ _) (hasLineDerivAt_rho_x y β X i)).congr_deriv (by ring)
  · have h1 := hasLineDerivAt_comp_of (hφ' _) (hasLineDerivAt_rho_x y β X l)
    have h3 := hasLineDerivAt_coord y X i l
    unfold HasLineDerivAt at h1 h3 ⊢
    have h2 := (h1.const_mul 2).mul h3
    convert h2 using 1
    simp only [zero_smul, add_zero]
    ring

/-- The operator applied to the fields of `φ(ρ)`. -/
theorem op_phi_rho {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (B z : EuclideanSpace ℝ (Fin n))
    (β f1 f2 : ℝ) :
    β * f1 - ∑ i, ∑ l, A i l * (4 * f2 * z i * z l + 2 * f1 * (if i = l then 1 else 0)) -
      ∑ i, B i * (2 * f1 * z i) =
    β * f1 - 4 * f2 * ∑ i, ∑ l, A i l * z i * z l - 2 * f1 * ∑ i, A i i -
      2 * f1 * ∑ i, B i * z i := by
  have h1 : ∀ i, ∑ l, A i l * (4 * f2 * z i * z l + 2 * f1 * (if i = l then 1 else 0)) =
      4 * f2 * ∑ l, A i l * z i * z l + 2 * f1 * A i i := by
    intro i
    simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
    congr 1
    · exact Finset.sum_congr rfl fun l _ => by ring
    · simp [mul_ite, mul_comm]
  simp only [h1, Finset.sum_add_distrib, ← Finset.mul_sum]
  have h2 : ∑ i, B i * (2 * f1 * z i) = 2 * f1 * ∑ i, B i * z i := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
  rw [h2]; ring

/-- `∑ᵢ vᵢ wᵢ ≤ ‖v‖ ‖w‖`. -/
theorem sum_mul_le_norm_mul {n : ℕ} (v w : EuclideanSpace ℝ (Fin n)) :
    ∑ i, v i * w i ≤ ‖v‖ * ‖w‖ := by
  have : ∑ i, v i * w i = ⟪v, w⟫ := by simp [PiLp.inner_apply, mul_comm]
  rw [this]; exact real_inner_le_norm v w

/-- `∑ᵢ Aᵢᵢ ≤ n Λ` for `|Aᵢₖ| ≤ Λ`. -/
theorem trace_le {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} {Λ : ℝ} (h : ∀ i k, |A i k| ≤ Λ) :
    ∑ i, A i i ≤ n * Λ := by
  calc ∑ i, A i i ≤ ∑ _i : Fin n, Λ :=
        Finset.sum_le_sum fun i _ => (le_abs_self _).trans (h i i)
    _ = n * Λ := by simp

/-- `u + F ∈ W^{2,1}_p(Q)` for `u, F ∈ W^{2,1}_p(Q)` (real fields, complex coercions). -/
theorem isW21pSobolev_add {n : ℕ} {p : ℝ} {Q : Set (EuclideanSpace ℝ (Fin n) × ℝ)}
    {F Ft u ut : EuclideanSpace ℝ (Fin n) × ℝ → ℝ}
    {Fx ux : Fin n → EuclideanSpace ℝ (Fin n) × ℝ → ℝ}
    {Fxx uxx : Fin n → Fin n → EuclideanSpace ℝ (Fin n) × ℝ → ℝ}
    (hu : IsW21pSobolev p Q (fun X => (u X : ℂ)) (fun X => (ut X : ℂ)) (fun i X => (ux i X : ℂ))
      (fun i j X => (uxx i j X : ℂ)))
    (hF : IsW21pSobolev p Q (fun X => (F X : ℂ)) (fun X => (Ft X : ℂ)) (fun i X => (Fx i X : ℂ))
      (fun i j X => (Fxx i j X : ℂ))) :
    IsW21pSobolev p Q (fun X => ((u X + F X : ℝ) : ℂ)) (fun X => ((ut X + Ft X : ℝ) : ℂ))
      (fun i X => ((ux i X + Fx i X : ℝ) : ℂ))
      (fun i j X => ((uxx i j X + Fxx i j X : ℝ) : ℂ)) := by
  obtain ⟨f1, f2, f3, f4, f5, f6, f7⟩ := hF
  obtain ⟨u1, u2, u3, u4, u5, u6, u7⟩ := hu
  have hfun (G H : EuclideanSpace ℝ (Fin n) × ℝ → ℝ) :
      (fun X => ((G X + H X : ℝ) : ℂ)) = (fun X => (G X : ℂ)) + fun X => (H X : ℂ) := by
    funext X; simp
  refine ⟨?_, fun i => ?_, fun i j => ?_, ?_, fun i => ?_, fun i j => ?_, ?_⟩
  · rw [hfun]; exact u1.add f1
  · beta_reduce; rw [hfun]; exact (u2 i).add (f2 i)
  · beta_reduce; rw [hfun]; exact (u3 i j).add (f3 i j)
  · rw [hfun]; exact u4.add f4
  · beta_reduce; rw [hfun, hfun]; exact (u5 i).add (f5 i)
  · beta_reduce; rw [hfun, hfun]; exact (u6 i j).add (f6 i j)
  · rw [hfun, hfun]; exact u7.add f7

/-- **No backward maximum for strict strong subsolutions.** If `z ∈ W^{2,1}_{n+1}(Q)` is
continuous on the open set `Q` and `z_t − aⁱʲ D_{ij} z − bⁱ D_i z ≤ −δ < 0` a.e. in `Q` (with
`λ`-elliptic, `Λ`-bounded, measurable `a, b`), then no `X₀ ∈ Q` has `z ≤ z(X₀)` at all points
of `Q` not later than `X₀`. -/
theorem no_backward_max {n : ℕ} (hn : 0 < n) {lam Λ δ : ℝ} (hlam : 0 < lam) (hΛ : 0 ≤ Λ)
    (hδ : 0 < δ) {Q : Set (EuclideanSpace ℝ (Fin n) × ℝ)} (hQ : IsOpen Q)
    {a : EuclideanSpace ℝ (Fin n) × ℝ → Matrix (Fin n) (Fin n) ℝ}
    {b : EuclideanSpace ℝ (Fin n) × ℝ → EuclideanSpace ℝ (Fin n)}
    {z zt : EuclideanSpace ℝ (Fin n) × ℝ → ℝ} {zx : Fin n → EuclideanSpace ℝ (Fin n) × ℝ → ℝ}
    {zxx : Fin n → Fin n → EuclideanSpace ℝ (Fin n) × ℝ → ℝ}
    (hell : ∀ X ∈ Q, ∀ ξ : EuclideanSpace ℝ (Fin n),
      lam * ‖ξ‖ ^ 2 ≤ ∑ i, ∑ k, a X i k * ξ i * ξ k)
    (hbd : ∀ X ∈ Q, (∀ i k, |a X i k| ≤ Λ) ∧ ‖b X‖ ≤ Λ)
    (ham : ∀ i k, AEStronglyMeasurable (fun X => a X i k) (volume.restrict Q))
    (hbm : ∀ i, AEStronglyMeasurable (fun X => b X i) (volume.restrict Q))
    (hW : IsW21pSobolev ((n : ℝ) + 1) Q (fun X => (z X : ℂ)) (fun X => (zt X : ℂ))
      (fun i X => (zx i X : ℂ)) (fun i j X => (zxx i j X : ℂ)))
    (hineq : ∀ᵐ X ∂(volume.restrict Q),
      zt X - ∑ i, ∑ l, a X i l * zxx i l X - ∑ i, b X i * zx i X ≤ -δ)
    (hzc : ContinuousOn z Q) {X₀ : EuclideanSpace ℝ (Fin n) × ℝ} (hX₀ : X₀ ∈ Q)
    (hmax : ∀ Y ∈ Q, Y.2 ≤ X₀.2 → z Y ≤ z X₀) : False := by
  obtain ⟨x₀, t₀⟩ := X₀
  obtain ⟨ε, hε, hballQ⟩ := Metric.isOpen_iff.mp hQ _ hX₀
  set D : ℝ := (2 : ℝ) ^ n / (((n + 1 : ℕ) : ℝ) ^ (n + 1) * lam ^ n) * Λ ^ (n + 1) with hD
  have hD0 : 0 ≤ D := by positivity
  set r : ℝ := min (min (ε / 4) 1) (1 / (D + 1)) with hrdef
  have hr : 0 < r := lt_min (lt_min (by positivity) one_pos) (by positivity)
  have hr1 : r ≤ 1 := (min_le_left _ _).trans (min_le_right _ _)
  have hrε : r ≤ ε / 4 := (min_le_left _ _).trans (min_le_left _ _)
  have hrD : r * (D + 1) ≤ 1 := by
    have := min_le_right (min (ε / 4) 1) (1 / (D + 1))
    rw [← hrdef, le_div_iff₀ (by positivity)] at this; exact this
  have hr2 : r ^ 2 ≤ r := by nlinarith
  set Q' : Set (EuclideanSpace ℝ (Fin n) × ℝ) :=
    ball x₀ (2 * r) ×ˢ Ioo (t₀ - 2 * r ^ 2) (t₀ + r ^ 2) with hQ'def
  have hQ'o : IsOpen Q' := isOpen_ball.prod isOpen_Ioo
  have hQ'Q : Q' ⊆ Q := by
    rintro ⟨x, t⟩ ⟨hx, ht⟩
    apply hballQ
    rw [mem_ball, Prod.dist_eq, max_lt_iff]
    refine ⟨(mem_ball.mp hx).trans (by linarith), ?_⟩
    rw [Real.dist_eq, abs_lt]
    constructor <;> nlinarith [ht.1, ht.2]
  have hCyl : closedBall x₀ r ×ˢ Icc (t₀ - r ^ 2) t₀ ⊆ Q' := by
    rintro ⟨x, t⟩ ⟨hx, ht⟩
    refine ⟨mem_ball.mpr ((mem_closedBall.mp hx).trans_lt (by linarith)), ?_, ?_⟩
    · have := ht.1; nlinarith
    · have := ht.2; nlinarith
  -- the barrier `F = θ (1 − (|x − x₀|² + t₀ − t)/r²) − m`
  set m : ℝ := z (x₀, t₀) with hm
  set K : ℝ := 1 + 6 * n * Λ with hK
  have hK0 : 0 < K := by positivity
  set θ : ℝ := δ * r ^ 2 / K with hθ
  have hθ0 : 0 < θ := by positivity
  set A : ℝ := θ - θ * t₀ / r ^ 2 - m with hA
  set B : ℝ := -θ / r ^ 2 with hB
  have hφ : ∀ s, HasDerivAt (fun s : ℝ => A + B * s) ((fun _ => B) s) s := fun s => by
    simpa using ((hasDerivAt_id s).const_mul B).const_add A
  have hφ' : ∀ s, HasDerivAt (fun _ : ℝ => B) ((fun _ => (0 : ℝ)) s) s :=
    fun s => hasDerivAt_const s B
  have hQ'b : Bornology.IsBounded Q' := isBounded_ball.prod (isBounded_Ioo _ _)
  have hFW := isW21pSobolev_phi_rho (p := (n : ℝ) + 1) hQ'o hQ'b x₀ (-1) hφ hφ'
    continuous_const
  have hζW := isW21pSobolev_add (isW21pSobolev_mono hQ'Q hW) hFW
  have hFval : ∀ X : EuclideanSpace ℝ (Fin n) × ℝ, A + B * rho x₀ (-1) X =
      θ * (1 - (‖X.1 - x₀‖ ^ 2 + t₀ - X.2) / r ^ 2) - m := by
    intro X; simp only [rho, hA, hB]; field_simp; ring
  have hr2pos : 0 < r ^ 2 := by positivity
  have habp := strong_abp hn hlam hΛ hr (show t₀ - r ^ 2 < t₀ by linarith) ?drift hQ'o hCyl
    (fun X hX => hell X (hQ'Q hX)) (fun X hX => hbd X (hQ'Q hX))
    (fun i k => (ham i k).mono_measure (Measure.restrict_mono hQ'Q le_rfl))
    (fun i => (hbm i).mono_measure (Measure.restrict_mono hQ'Q le_rfl)) hζW
    (g := fun _ => 0) ?ineq ?cont ?bot ?lat (x₀, t₀) ⟨mem_ball_self hr, by linarith, le_rfl⟩
  · simp only [max_self] at habp
    have h0 : eLpNorm (fun _ : EuclideanSpace ℝ (Fin n) × ℝ => (0 : ℝ))
        (ENNReal.ofReal ((n : ℝ) + 1))
        (volume.restrict (ball x₀ r ×ˢ Ioc (t₀ - r ^ 2) t₀)) = 0 := eLpNorm_fun_zero
    rw [h0, mul_zero, nonpos_iff_eq_zero, ENNReal.ofReal_eq_zero] at habp
    have := hFval (x₀, t₀)
    simp only [sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, zero_add, zero_div, sub_zero, mul_one] at this
    rw [this] at habp
    linarith
  case drift =>
    have hpow : r ^ (n - 1) * (t₀ - (t₀ - r ^ 2)) = r ^ (n + 1) := by
      rw [show t₀ - (t₀ - r ^ 2) = r ^ 2 by ring, ← pow_add]
      congr 1; omega
    rw [mul_assoc, hpow]
    have h1 : r ^ (n + 1) ≤ r := pow_le_of_le_one hr.le hr1 (by omega)
    calc D * r ^ (n + 1) ≤ D * r := mul_le_mul_of_nonneg_left h1 hD0
      _ ≤ 1 := by nlinarith
  case ineq =>
    have hae : ∀ᵐ X ∂(volume.restrict Q'),
        zt X - ∑ i, ∑ l, a X i l * zxx i l X - ∑ i, b X i * zx i X ≤ -δ :=
      ae_restrict_of_ae_restrict_of_subset hQ'Q hineq
    filter_upwards [hae, ae_restrict_mem hQ'o.measurableSet] with X hX hXQ
    have hab := hbd X (hQ'Q hXQ)
    have hop := op_phi_rho (a X) (b X) (X.1 - x₀) (-1) B 0
    have htr := trace_le hab.1
    have hbz : ∑ i, b X i * (X.1 - x₀) i ≤ Λ * (2 * r) := by
      refine (sum_mul_le_norm_mul _ _).trans (mul_le_mul hab.2 ?_ (norm_nonneg _) hΛ)
      have := mem_ball.mp hXQ.1; rw [dist_eq_norm] at this; exact this.le
    have hsplit : (zt X + -1 * B) - ∑ i, ∑ l, a X i l * (zxx i l X +
        (4 * 0 * (X.1 - x₀) i * (X.1 - x₀) l + 2 * B * (if i = l then 1 else 0))) -
        ∑ i, b X i * (zx i X + 2 * B * (X.1 - x₀) i) =
        (zt X - ∑ i, ∑ l, a X i l * zxx i l X - ∑ i, b X i * zx i X) +
        (-1 * B - ∑ i, ∑ l, a X i l * (4 * 0 * (X.1 - x₀) i * (X.1 - x₀) l +
          2 * B * (if i = l then 1 else 0)) - ∑ i, b X i * (2 * B * (X.1 - x₀) i)) := by
      simp only [mul_add, Finset.sum_add_distrib]; ring
    simp only [hsplit, hop]
    have hBθ : -B = θ / r ^ 2 := by rw [hB]; ring
    have hθr : θ / r ^ 2 * K = δ := by rw [hθ]; field_simp
    have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have key : -1 * B - 4 * 0 * ∑ i, ∑ l, a X i l * (X.1 - x₀) i * (X.1 - x₀) l -
        2 * B * ∑ i, a X i i - 2 * B * ∑ i, b X i * (X.1 - x₀) i ≤ δ := by
      have e : -1 * B - 4 * 0 * ∑ i, ∑ l, a X i l * (X.1 - x₀) i * (X.1 - x₀) l -
          2 * B * ∑ i, a X i i - 2 * B * ∑ i, b X i * (X.1 - x₀) i =
          θ / r ^ 2 * (1 + 2 * ∑ i, a X i i + 2 * ∑ i, b X i * (X.1 - x₀) i) := by
        rw [← hBθ]; ring
      rw [e, ← hθr]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      have hn1 : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn
      have h5 : Λ * (2 * r) ≤ 2 * n * Λ := by nlinarith
      rw [hK]; linarith
    linarith
  case cont =>
    refine (hzc.mono hQ'Q).add ?_
    exact (continuous_const.add (continuous_const.mul (continuous_rho x₀ (-1)))).continuousOn
  case bot =>
    intro x hx
    have hmem : (x, t₀ - r ^ 2) ∈ Q := hQ'Q (hCyl ⟨hx, le_rfl, by linarith⟩)
    have hz := hmax _ hmem (show t₀ - r ^ 2 ≤ t₀ by linarith)
    change z (x, t₀ - r ^ 2) + (A + B * rho x₀ (-1) (x, t₀ - r ^ 2)) ≤ 0
    rw [hFval]
    have : θ * (1 - (‖(x, t₀ - r ^ 2).1 - x₀‖ ^ 2 + t₀ - (x, t₀ - r ^ 2).2) / r ^ 2) ≤ 0 := by
      have e : (1 - (‖(x, t₀ - r ^ 2).1 - x₀‖ ^ 2 + t₀ - (x, t₀ - r ^ 2).2) / r ^ 2) =
          -(‖x - x₀‖ ^ 2 / r ^ 2) := by
        simp only; field_simp; ring
      rw [e]
      have : 0 ≤ ‖x - x₀‖ ^ 2 / r ^ 2 := by positivity
      nlinarith
    linarith
  case lat =>
    intro x hx t ht
    have hmem : (x, t) ∈ Q := hQ'Q (hCyl ⟨sphere_subset_closedBall hx, ht⟩)
    have hz := hmax _ hmem ht.2
    change z (x, t) + (A + B * rho x₀ (-1) (x, t)) ≤ 0
    rw [hFval]
    have hxr : ‖x - x₀‖ = r := by rw [← dist_eq_norm]; exact mem_sphere.mp hx
    have : θ * (1 - (‖(x, t).1 - x₀‖ ^ 2 + t₀ - (x, t).2) / r ^ 2) ≤ 0 := by
      have e : (1 - (‖(x, t).1 - x₀‖ ^ 2 + t₀ - (x, t).2) / r ^ 2) = -((t₀ - t) / r ^ 2) := by
        simp only [hxr]; field_simp; ring
      rw [e]
      have : 0 ≤ (t₀ - t) / r ^ 2 := div_nonneg (by linarith [ht.2]) hr2pos.le
      nlinarith
    linarith

end ReactionDiffusionLib.LamLou.Internal.Ch01Huska
