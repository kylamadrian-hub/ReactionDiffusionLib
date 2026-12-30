/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.LamLou.Ch01.IsObliqueEllipticSetting
public import PaperLib.Analysis.EllipticPDE.RegularDomains
public import PaperLib.Analysis.EllipticPDE.C11BoundaryGeometry
public import PaperLib.Analysis.EllipticPDE.TubularProjection
import PaperLib.Analysis.FreeBoundary.SmoothDomain
import ReactionDiffusionLib.ObliqueProblem.Internal.DomainBridge.Normal
import ReactionDiffusionLib.LamLou.Internal.StrongMax.InteriorPositivity

/-!
# Consequences of the standing setting of Lam–Lou, Chapter 1

From `IsObliqueEllipticSetting Ω a b c p p0` (Lam–Lou §1.1: smooth bounded domain, continuous
coefficients, uniform ellipticity (1.3), `pⁱnᵢ > 0` and `p₀ ≥ 0` on `∂Ω`) this file derives the
data in the form required by the sealed oblique `W^{2,p}` solver
`EllipticOblique.elliptic_obliqueRobin_W2p_of_frontier`, for `N ≥ 1`:
* `Ω` is a bounded `C^{2,α}` domain (hence `C^{1,1}` and `C²`); for `N ≥ 2` by PaperLib's
  `IsSmoothBoundedDomain.toIsC2AlphaDomain`, for `N = 1` because `Ω` is then a ball;
* the outward normal `c1OutwardNormal` is `−inwardUnitNormal`, and `|p·ν| ≥ δ > 0` on `∂Ω`;
* bounds `|aⁱʲ|, ‖b‖, |c| ≤ K` on `Ω̄`; two-sided ellipticity of the symmetric part of `a`;
* the components of a Lipschitz `p` are Lipschitz.

## Main statements

* `setting_isC2AlphaDomain`, `setting_isC11Domain`, `setting_isC2Domain`
* `setting_exists_oblique_lower`
* `setting_exists_coeff_bound`, `setting_exists_symmPart_elliptic`
-/

public section

open Set Metric TauCeti.PDE
open scoped NNReal RealInnerProductSpace

namespace ReactionDiffusionLib.LamLou.Internal.PrincipalEigen

/-- In dimension one, a bounded connected open set is a ball. -/
theorem exists_eq_ball_of_dim_one {Ω : Set (EuclideanSpace ℝ (Fin 1))} (ho : IsOpen Ω)
    (hb : Bornology.IsBounded Ω) (hc : IsConnected Ω) :
    ∃ (x : EuclideanSpace ℝ (Fin 1)) (r : ℝ), 0 < r ∧ Ω = ball x r := by
  set e : EuclideanSpace ℝ (Fin 1) → ℝ := fun x => x 0 with he
  have hdist : ∀ x y : EuclideanSpace ℝ (Fin 1), dist x y = |e x - e y| := fun x y => by
    rw [EuclideanSpace.dist_eq, Fin.sum_univ_one, Real.dist_eq, Real.sqrt_sq_eq_abs, abs_abs]
  have hinj : ∀ x y : EuclideanSpace ℝ (Fin 1), e x = e y → x = y := fun x y h => by
    rw [← dist_eq_zero, hdist, h, sub_self, abs_zero]
  have he_cont : Continuous e := (EuclideanSpace.proj (0 : Fin 1)).continuous
  set T := e '' Ω with hT
  have hTc : IsConnected T := hc.image e he_cont.continuousOn
  have hTne : T.Nonempty := hc.nonempty.image e
  have hTb : Bornology.IsBounded T := by
    obtain ⟨C, hC⟩ := hb.exists_norm_le
    refine (Metric.isBounded_Icc (-C) C).subset ?_
    rintro _ ⟨x, hx, rfl⟩
    have h1 := hC x hx
    have h2 : |e x| ≤ ‖x‖ := by
      have := hdist x 0
      rw [dist_zero_right] at this
      simp [this, he]
    exact abs_le.mp (h2.trans h1)
  have hbdd_below : BddBelow T := hTb.bddBelow
  have hbdd_above : BddAbove T := hTb.bddAbove
  set α := sInf T
  set β := sSup T
  -- a shift of a point of `Ω` along the coordinate stays in `Ω` for small shifts
  have hshift : ∀ x ∈ Ω, ∃ δ > 0, ∀ s : ℝ, |s| < δ →
      x + s • EuclideanSpace.single (0 : Fin 1) (1 : ℝ) ∈ Ω := fun x hx => by
    obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp ho x hx
    refine ⟨δ, hδ, fun s hs => hball ?_⟩
    rw [mem_ball, hdist]
    simpa [he] using hs
  have hnotα : α ∉ T := by
    rintro ⟨x, hx, hxα⟩
    obtain ⟨δ, hδ, h⟩ := hshift x hx
    have hmem := h (-(δ / 2)) (by rw [abs_neg, abs_of_pos (half_pos hδ)]; linarith)
    have h1 : α ≤ e (x + -(δ / 2) • EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) :=
      csInf_le hbdd_below ⟨_, hmem, rfl⟩
    have h2 : e (x + -(δ / 2) • EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) = e x - δ / 2 := by
      simp [he]; ring
    linarith
  have hnotβ : β ∉ T := by
    rintro ⟨x, hx, hxβ⟩
    obtain ⟨δ, hδ, h⟩ := hshift x hx
    have hmem := h (δ / 2) (by rw [abs_of_pos (half_pos hδ)]; linarith)
    have h1 : e (x + (δ / 2) • EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) ≤ β :=
      le_csSup hbdd_above ⟨_, hmem, rfl⟩
    have h2 : e (x + (δ / 2) • EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) = e x + δ / 2 := by
      simp [he]
    linarith
  have hTeq : T = Ioo α β := by
    refine subset_antisymm (fun t ht => ⟨?_, ?_⟩) (hTc.Ioo_csInf_csSup_subset hbdd_below
      hbdd_above)
    · exact lt_of_le_of_ne (csInf_le hbdd_below ht) fun h => hnotα (h ▸ ht)
    · exact lt_of_le_of_ne (le_csSup hbdd_above ht) fun h => hnotβ (h.symm ▸ ht)
  have hαβ : α < β := by
    obtain ⟨t, ht⟩ := hTne
    rw [hTeq] at ht
    exact ht.1.trans ht.2
  refine ⟨EuclideanSpace.single 0 ((α + β) / 2), (β - α) / 2, by linarith, ?_⟩
  ext y
  rw [mem_ball, hdist]
  have hey : e (EuclideanSpace.single 0 ((α + β) / 2)) = (α + β) / 2 := by simp [he]
  rw [hey, abs_lt]
  constructor
  · intro hy
    have : e y ∈ Ioo α β := hTeq ▸ ⟨y, hy, rfl⟩
    constructor <;> linarith [this.1, this.2]
  · rintro ⟨h1, h2⟩
    have : e y ∈ T := hTeq ▸ ⟨by linarith, by linarith⟩
    obtain ⟨x, hx, hxy⟩ := this
    exact hinj x y hxy ▸ hx

variable {N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin N))}
  {a : EuclideanSpace ℝ (Fin N) → Matrix (Fin N) (Fin N) ℝ}
  {b p : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
  {c p0 : EuclideanSpace ℝ (Fin N) → ℝ}

theorem setting_isSmoothBoundedDomain
    (h : IsObliqueEllipticSetting Ω a b c p p0) : IsSmoothBoundedDomain Ω :=
  (isSmoothConnectedDomain_iff.mp h.1).1

theorem setting_isOpen (h : IsObliqueEllipticSetting Ω a b c p p0) :
    IsOpen Ω :=
  (isSmoothConnectedDomain_iff.mp h.1).1.isOpen

theorem setting_isBounded (h : IsObliqueEllipticSetting Ω a b c p p0) :
    Bornology.IsBounded Ω :=
  (isSmoothConnectedDomain_iff.mp h.1).1.isBounded

theorem setting_isConnected (h : IsObliqueEllipticSetting Ω a b c p p0) :
    IsConnected Ω :=
  (isSmoothConnectedDomain_iff.mp h.1).2

theorem setting_isCompact_closure
    (h : IsObliqueEllipticSetting Ω a b c p p0) : IsCompact (closure Ω) :=
  (setting_isBounded h).isCompact_closure

/-- **The domain is `C^{2,α}`** for every `α ≤ 1` (`N ≥ 1`). -/
theorem setting_isC2AlphaDomain (h : IsObliqueEllipticSetting Ω a b c p p0)
    (hN : 0 < N) {α : ℝ≥0} (hα : α ≤ 1) : IsC2AlphaDomain hN Ω α := by
  rcases Nat.lt_or_ge N 2 with hN2 | hN2
  · obtain rfl : N = 1 := by omega
    obtain ⟨x, r, hr, rfl⟩ := exists_eq_ball_of_dim_one (setting_isOpen h)
      (setting_isBounded h) (setting_isConnected h)
    exact isC2AlphaDomain_ball hN x hr hα
  · exact IsSmoothBoundedDomain.toIsC2AlphaDomain hN2 (setting_isSmoothBoundedDomain h)
      (setting_isConnected h).nonempty hα

theorem setting_isC11Domain (h : IsObliqueEllipticSetting Ω a b c p p0)
    (hN : 0 < N) : IsC11Domain hN Ω :=
  (setting_isC2AlphaDomain h hN (α := 1) le_rfl).isC11Domain

/-- The domain is `C²` in the sense used by the sealed parabolic Sobolev embedding. -/
theorem setting_isC2Domain (h : IsObliqueEllipticSetting Ω a b c p p0)
    (hN : 0 < N) : EllipticPDE.IsC2Domain hN Ω := by
  obtain ⟨ho, hb, hne, hch⟩ :=
    (isC2AlphaDomain_iff hN Ω 1).1 (setting_isC2AlphaDomain h hN (α := 1) le_rfl)
  refine (EllipticPDE.isC2Domain_iff hN Ω).2 ⟨ho, hb, hne, fun x₀ hx₀ => ?_⟩
  obtain ⟨U, V, Φ, Ψ, -, hU, hV, hx, h1, h2, h3, h4, h5, h6, -, -, h7⟩ := hch x₀ hx₀
  exact ⟨U, V, Φ, Ψ, hU, hV, hx, h1, h2, h3, h4, h5, h6, h7⟩

/-- The `C¹` outward normal is minus the intrinsic inward unit normal. -/
theorem setting_c1OutwardNormal_eq (h : IsObliqueEllipticSetting Ω a b c p p0)
    (hN : 0 < N) (x : EuclideanSpace ℝ (Fin N)) :
    c1OutwardNormal hN Ω x = -inwardUnitNormal Ω x :=
  ObliqueProblem.c1OutwardNormal_eq_neg_inwardUnitNormal
    (setting_isC2AlphaDomain h hN (α := 1) le_rfl) x

/-- The Euclidean inner product written as a coordinate sum. -/
theorem sum_mul_eq_inner (v w : EuclideanSpace ℝ (Fin N)) :
    ∑ i, v i * w i = ⟪v, w⟫ := by
  simp [PiLp.inner_apply, mul_comm]

/-- **Uniform obliqueness**: if `p` is continuous on `∂Ω`, then `δ ≤ |pⁱνᵢ|` on `∂Ω` for some
`δ > 0` (`ν` the outward unit normal), from `pⁱνᵢ > 0` on the compact set `∂Ω`. -/
theorem setting_exists_oblique_lower
    (h : IsObliqueEllipticSetting Ω a b c p p0) (hN : 0 < N)
    (hp : ContinuousOn p (frontier Ω)) :
    ∃ δ > 0, ∀ x ∈ frontier Ω, δ ≤ |∑ i, p x i * c1OutwardNormal hN Ω x i| := by
  set f : EuclideanSpace ℝ (Fin N) → ℝ := fun x => ⟪p x, c1OutwardNormal hN Ω x⟫ with hf
  have hfpos : ∀ x ∈ frontier Ω, 0 < f x := fun x hx => by
    simp only [hf, setting_c1OutwardNormal_eq h hN]
    exact h.2.2.2.2.2.1 x hx
  have hfc : ContinuousOn f (frontier Ω) :=
    hp.inner (continuousOn_c1OutwardNormal (setting_isC11Domain h hN).isC1Domain)
  have hK : IsCompact (frontier Ω) :=
    (setting_isCompact_closure h).of_isClosed_subset isClosed_frontier frontier_subset_closure
  rcases (frontier Ω).eq_empty_or_nonempty with he | hne
  · exact ⟨1, one_pos, fun x hx => by simp [he] at hx⟩
  obtain ⟨x₀, hx₀, hmin⟩ := hK.exists_isMinOn hne hfc
  refine ⟨f x₀, hfpos x₀ hx₀, fun x hx => ?_⟩
  rw [sum_mul_eq_inner]
  exact (hmin hx).trans (le_abs_self _)

/-- The coordinates of a map Lipschitz on a set are Lipschitz there. -/
theorem lipschitz_apply_of_lipschitzOnWith {s : Set (EuclideanSpace ℝ (Fin N))}
    {q : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)} {K : ℝ≥0}
    (hq : LipschitzOnWith K q s) (i : Fin N) :
    ∀ x ∈ s, ∀ y ∈ s, |q x i - q y i| ≤ K * dist x y := fun x hx y hy => by
  calc |q x i - q y i| = ‖(q x - q y) i‖ := by simp [Real.norm_eq_abs]
    _ ≤ ‖q x - q y‖ := PiLp.norm_apply_le _ i
    _ = dist (q x) (q y) := (dist_eq_norm _ _).symm
    _ ≤ K * dist x y := hq.dist_le_mul x hx y hy

/-- A real map Lipschitz on a set, in the form `|f x − f y| ≤ L dist x y`. -/
theorem lipschitz_of_lipschitzOnWith {s : Set (EuclideanSpace ℝ (Fin N))}
    {f : EuclideanSpace ℝ (Fin N) → ℝ} {K : ℝ≥0} (hf : LipschitzOnWith K f s) :
    ∀ x ∈ s, ∀ y ∈ s, |f x - f y| ≤ K * dist x y := fun x hx y hy => by
  rw [← Real.dist_eq]; exact hf.dist_le_mul x hx y hy

/-- The entries of `a` are continuous on `Ω̄`. -/
theorem continuousOn_entry {s : Set (EuclideanSpace ℝ (Fin N))}
    {A : EuclideanSpace ℝ (Fin N) → Matrix (Fin N) (Fin N) ℝ} (hA : ContinuousOn A s)
    (i j : Fin N) : ContinuousOn (fun x => A x i j) s :=
  (continuous_apply j).comp_continuousOn ((continuous_apply i).comp_continuousOn hA)

/-- **Bounded coefficients**: `|aⁱʲ|, ‖b‖, |c| ≤ K` on `Ω̄`. -/
theorem setting_exists_coeff_bound (h : IsObliqueEllipticSetting Ω a b c p p0) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ x ∈ closure Ω, (∀ i j, |a x i j| ≤ K) ∧ ‖b x‖ ≤ K ∧ |c x| ≤ K := by
  have hcpt := setting_isCompact_closure h
  have ha : ∀ i j, ∃ C, ∀ x ∈ closure Ω, ‖a x i j‖ ≤ C := fun i j =>
    hcpt.exists_bound_of_continuousOn (continuousOn_entry h.2.1 i j)
  choose Ca hCa using ha
  obtain ⟨Cb, hCb⟩ := hcpt.exists_bound_of_continuousOn h.2.2.1
  obtain ⟨Cc, hCc⟩ := hcpt.exists_bound_of_continuousOn h.2.2.2.1
  set K := ∑ i, ∑ j, |Ca i j| + |Cb| + |Cc| with hK
  have hsum : ∀ i j, |Ca i j| ≤ ∑ i, ∑ j, |Ca i j| := fun i j =>
    (Finset.single_le_sum (f := fun j => |Ca i j|) (fun _ _ => abs_nonneg _)
      (Finset.mem_univ j)).trans (Finset.single_le_sum (f := fun i => ∑ j, |Ca i j|)
        (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ i))
  have hs0 : 0 ≤ ∑ i, ∑ j, |Ca i j| := Finset.sum_nonneg fun _ _ =>
    Finset.sum_nonneg fun _ _ => abs_nonneg _
  refine ⟨K, by positivity, fun x hx => ⟨fun i j => ?_, ?_, ?_⟩⟩
  · have := hCa i j x hx
    rw [Real.norm_eq_abs] at this
    linarith [le_abs_self (Ca i j), hsum i j, abs_nonneg Cb, abs_nonneg Cc]
  · linarith [hCb x hx, le_abs_self Cb, abs_nonneg Cc]
  · have := hCc x hx
    rw [Real.norm_eq_abs] at this
    linarith [le_abs_self Cc, abs_nonneg Cb]

/-- The symmetric part `(a + aᵀ)/2` of the coefficient matrix. -/
@[expose] noncomputable def symmPart (a : EuclideanSpace ℝ (Fin N) → Matrix (Fin N) (Fin N) ℝ) :
    EuclideanSpace ℝ (Fin N) → Matrix (Fin N) (Fin N) ℝ :=
  fun x => Matrix.of fun i j => (a x i j + a x j i) / 2

theorem symmPart_apply (x : EuclideanSpace ℝ (Fin N)) (i j : Fin N) :
    symmPart a x i j = (a x i j + a x j i) / 2 := rfl

theorem symmPart_symm (x : EuclideanSpace ℝ (Fin N)) (i j : Fin N) :
    symmPart a x i j = symmPart a x j i := by
  simp only [symmPart_apply]; ring

/-- Contracting the symmetric part with a symmetric array gives the same value. -/
theorem sum_symmPart_mul_of_symm (x : EuclideanSpace ℝ (Fin N)) {M : Fin N → Fin N → ℝ}
    (hM : ∀ i j, M i j = M j i) :
    ∑ i, ∑ j, symmPart a x i j * M i j = ∑ i, ∑ j, a x i j * M i j := by
  simp only [symmPart_apply, add_div, add_mul, Finset.sum_add_distrib]
  rw [Finset.sum_comm (f := fun i j => a x j i / 2 * M i j)]
  simp only [hM]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

theorem continuousOn_symmPart {s : Set (EuclideanSpace ℝ (Fin N))} (ha : ContinuousOn a s) :
    ContinuousOn (symmPart a) s :=
  continuousOn_pi.2 fun i => continuousOn_pi.2 fun j =>
    ((continuousOn_entry ha i j).add (continuousOn_entry ha j i)).div_const 2

/-- **Two-sided ellipticity of the symmetric part** in the form of the sealed solver:
`κ|ξ|² ≤ a_s^{ij}ξᵢξⱼ ≤ κ⁻¹|ξ|²` on `Ω`, `0 < κ < 1`. -/
theorem setting_exists_symmPart_elliptic
    (h : IsObliqueEllipticSetting Ω a b c p p0) :
    ∃ κ : ℝ, (0 < κ ∧ κ < 1) ∧ ∀ x ∈ Ω, ∀ ξ : Fin N → ℝ,
      κ * ∑ i, ξ i ^ 2 ≤ ∑ i, ∑ j, symmPart a x i j * ξ i * ξ j ∧
        ∑ i, ∑ j, symmPart a x i j * ξ i * ξ j ≤ κ⁻¹ * ∑ i, ξ i ^ 2 := by
  obtain ⟨lam0, hlam0, hell⟩ := h.2.2.2.2.1
  obtain ⟨K, hK0, hK⟩ := setting_exists_coeff_bound h
  set κ := min (min lam0 (1 / (N * K + 1))) (1 / 2) with hκ
  have hNK : 0 ≤ (N : ℝ) * K := by positivity
  have hκpos : 0 < κ := lt_min (lt_min hlam0 (by positivity)) (by norm_num)
  have hκ1 : κ < 1 := (min_le_right _ _).trans_lt (by norm_num)
  have hκl : κ ≤ lam0 := (min_le_left _ _).trans (min_le_left _ _)
  have hκinv : (N : ℝ) * K ≤ κ⁻¹ := by
    have : κ ≤ 1 / (N * K + 1) := (min_le_left _ _).trans (min_le_right _ _)
    have h2 : N * K + 1 ≤ κ⁻¹ := by
      rw [le_inv_comm₀ (by positivity) hκpos]; simpa using this
    linarith
  refine ⟨κ, ⟨hκpos, hκ1⟩, fun x hx ξ => ?_⟩
  set η : EuclideanSpace ℝ (Fin N) := WithLp.toLp 2 ξ with hη
  have hnorm : ‖η‖ ^ 2 = ∑ i, ξ i ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
  have hsym : ∑ i, ∑ j, symmPart a x i j * ξ i * ξ j = ∑ i, ∑ j, a x i j * η i * η j := by
    have := sum_symmPart_mul_of_symm (a := a) x (M := fun i j => ξ i * ξ j)
      (fun i j => mul_comm _ _)
    simp only [mul_assoc] at this ⊢
    simpa [hη] using this
  have hlow := hell x hx η
  have hup := ReactionDiffusionLib.LamLou.StrongMax.sum_mul_le_card_mul_norm_sq
    (A := a x) (K := K) (fun i j => (hK x (subset_closure hx)).1 i j) η
  rw [hsym, ← hnorm]
  have hn0 : 0 ≤ ‖η‖ ^ 2 := sq_nonneg _
  constructor
  · nlinarith
  · nlinarith

end ReactionDiffusionLib.LamLou.Internal.PrincipalEigen

end
