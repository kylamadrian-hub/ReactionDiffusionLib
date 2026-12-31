/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.LamLou.Internal.Ch01Hopf.StrongMax
import ReactionDiffusionLib.LamLou.Internal.GenMaxPrinciple.SmoothBall
import Mathlib.Topology.MetricSpace.ProperSpace

/-!
# Zeros of nonpositive subsolutions

Lam–Lou, Theorem 1.1.9, part 2, for generalized subsolutions with `u ≤ 0`:

* `neg_of_neg_below`: a negative value at `(y₁, s₁)` forces `u(·, s) < 0` on `B̄_r(y₁)` for
  every later `s` (growth lemma for `−u` on `B_{2r}(y₁) × (s₁, s)`; G. M. Lieberman, *Second
  Order Parabolic Differential Equations*, 1996, proof of Theorem 2.7);
* `eq_zero_of_eq_zero_interior`: an interior zero at `(xb, tb)` forces `u ≡ 0` on
  `Ω × (0, tb]` (vertical, then horizontal propagation; `Ω` connected);
* `eq_zero_of_isParabolicObliqueSetting`: the theorem, including zeros on `∂Ω × (0, T]`
  (boundary point lemma with `β = p`).
-/

public section

namespace ReactionDiffusionLib.LamLou.Internal.Ch01Hopf

open Filter Set Topology Metric ReactionDiffusionLib.LamLou TauCeti.PDE
open ReactionDiffusionLib.LamLou.Internal.Ch01Gen
open scoped RealInnerProductSpace

variable {N : ℕ}

set_option hygiene false in
local notation "E" => EuclideanSpace ℝ (Fin N)

variable {a : E × ℝ → Matrix (Fin N) (Fin N) ℝ} {b : E × ℝ → E} {c : E × ℝ → ℝ}
  {Ω : Set E} {T : ℝ} {u : E × ℝ → ℝ} {lam0 Λ Λ₁ Λ₂ : ℝ}

/-- Small radii at interior points: `B̄_{3r}(x) ⊆ Ω` and `r² < τ`. -/
theorem exists_radius {x : E} (hΩo : IsOpen Ω) (hx : x ∈ Ω) {τ : ℝ} (hτ : 0 < τ) :
    ∃ r : ℝ, 0 < r ∧ r ^ 2 < τ ∧ closedBall x (3 * r) ⊆ Ω := by
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hΩo x hx
  refine ⟨min (ε / 4) (min 1 (τ / 2)), by positivity, ?_, ?_⟩
  · have h1 : min (ε / 4) (min 1 (τ / 2)) ≤ 1 := (min_le_right _ _).trans (min_le_left _ _)
    have h2 : min (ε / 4) (min 1 (τ / 2)) ≤ τ / 2 := (min_le_right _ _).trans (min_le_right _ _)
    have h0 : 0 < min (ε / 4) (min 1 (τ / 2)) := by positivity
    nlinarith
  · refine (closedBall_subset_ball ?_).trans hball
    have := min_le_left (ε / 4) (min 1 (τ / 2))
    linarith

/-- Interior standing hypotheses of this file, packaged. -/
structure SMPData (Ω : Set E) (T : ℝ) (a : E × ℝ → Matrix (Fin N) (Fin N) ℝ) (b : E × ℝ → E)
    (c : E × ℝ → ℝ) (u : E × ℝ → ℝ) (lam0 Λ Λ₁ Λ₂ : ℝ) : Prop where
  open' : IsOpen Ω
  lam_pos : 0 < lam0
  Λ₂_nonneg : 0 ≤ Λ₂
  ell : ∀ X ∈ Ω ×ˢ Ioc 0 T, ∀ ξ : E, lam0 * ‖ξ‖ ^ 2 ≤ ∑ i, ∑ j, a X i j * ξ i * ξ j
  bd : ∀ X ∈ closure Ω ×ˢ Icc 0 T, ∑ i, a X i i ≤ Λ ∧ ‖b X‖ ≤ Λ₁ ∧ |c X| ≤ Λ₂
  cont : ContinuousOn u (closure Ω ×ˢ Icc 0 T)
  sub : IsParabolicGenSubsolution (Ω ×ˢ Ioc 0 T) a b c (fun _ _ _ => 0) u
  nonpos : ∀ X ∈ closure Ω ×ˢ Icc 0 T, u X ≤ 0

/-- **Propagation of negativity** (growth lemma for `−u`). -/
theorem neg_of_neg_below (hd : SMPData Ω T a b c u lam0 Λ Λ₁ Λ₂) {y₁ : E} {s₁ s r : ℝ}
    (hr : 0 < r) (hs₁ : 0 < s₁) (hss : s₁ < s) (hsT : s ≤ T)
    (hball : closedBall y₁ (2 * r) ⊆ Ω) (hneg : u (y₁, s₁) < 0) :
    ∀ x : E, ‖x - y₁‖ ≤ r → u (x, s) < 0 := by
  set α := (s - s₁) / (2 * r) ^ 2 with hα
  have hα0 : 0 < α := by rw [hα]; apply div_pos <;> [linarith; positivity]
  have hbot : s - α * (2 * r) ^ 2 = s₁ := by rw [hα]; field_simp; ring
  have hcyl : ∀ X ∈ {X : E × ℝ | ‖X.1 - y₁‖ < 2 * r ∧ s₁ < X.2 ∧ X.2 < s},
      X ∈ Ω ×ˢ Ioc 0 T := by
    intro X hX
    refine ⟨hball ?_, hs₁.trans hX.2.1, hX.2.2.le.trans hsT⟩
    rw [mem_closedBall, dist_eq_norm]; exact hX.1.le
  have hcylc : ∀ X ∈ {X : E × ℝ | ‖X.1 - y₁‖ ≤ 2 * r ∧ s₁ ≤ X.2 ∧ X.2 ≤ s},
      X ∈ closure Ω ×ˢ Icc 0 T := by
    intro X hX
    refine ⟨subset_closure (hball ?_), hs₁.le.trans hX.2.1, hX.2.2.trans hsT⟩
    rw [mem_closedBall, dist_eq_norm]; exact hX.1
  obtain ⟨k, hk⟩ := growth_lemma (a := a) (b := b) (c := c) (x₀ := y₁) (t₀ := s) (R := 2 * r)
    (α := α) (lam := lam0) (Λ := Λ) (Λ₁ := Λ₁) (Λ₂ := Λ₂) (by positivity) hα0 hd.lam_pos
    hd.Λ₂_nonneg
    (by rw [hbot]; exact fun X hX => hd.ell X (hcyl X hX))
    (by rw [hbot]; exact fun X hX => (hd.bd X (prod_mono subset_closure Ioc_subset_Icc_self
      (hcyl X hX))).1)
    (by rw [hbot]; exact fun X hX => (hd.bd X (prod_mono subset_closure Ioc_subset_Icc_self
      (hcyl X hX))).2.1)
    (by rw [hbot]; exact fun X hX => (hd.bd X (prod_mono subset_closure Ioc_subset_Icc_self
      (hcyl X hX))).2.2)
  rw [hbot] at hk
  -- the lower bound on the bottom disc from continuity at `(y₁, s₁)`
  set h := -u (y₁, s₁) / 2 with hh
  have hh0 : 0 < h := by rw [hh]; linarith
  have hy₁ : (y₁, s₁) ∈ closure Ω ×ˢ Icc 0 T :=
    ⟨subset_closure (hball (mem_closedBall_self (by positivity))), hs₁.le, hss.le.trans hsT⟩
  obtain ⟨δ, hδ, hδu⟩ := Metric.continuousWithinAt_iff.1 (hd.cont _ hy₁) h hh0
  set ε := min (1 / 2) (δ / (4 * r)) with hε
  have hε0 : 0 < ε := by positivity
  have hε2 : ε ≤ 1 / 2 := min_le_left _ _
  have hεr : ε * (2 * r) ≤ δ / 2 := by
    have : ε ≤ δ / (4 * r) := min_le_right _ _
    calc ε * (2 * r) ≤ δ / (4 * r) * (2 * r) := mul_le_mul_of_nonneg_right this (by positivity)
      _ = δ / 2 := by field_simp; ring
  have hεr' : ε * (2 * r) ≤ r := by nlinarith
  have hW : ∀ x : E, ‖x - y₁‖ < ε * (2 * r) → h ≤ -u (x, s₁) := by
    intro x hx
    have hmem : (x, s₁) ∈ closure Ω ×ˢ Icc 0 T := hcylc _ ⟨by simp only; linarith, le_rfl, hss.le⟩
    have hdist : dist (x, s₁) (y₁, s₁) < δ := by
      rw [Prod.dist_eq, dist_self, dist_eq_norm, max_eq_left (norm_nonneg _)]; linarith
    have := hδu hmem hdist
    rw [Real.dist_eq] at this
    have := (abs_lt.1 this).2
    rw [hh] at this ⊢
    linarith
  intro x hx
  have hconc := hk (fun X => -u X)
    ((hd.cont.mono fun X hX => hcylc X hX).neg)
    (fun X hX => by
      linarith [hd.nonpos X (prod_mono subset_closure Ioc_subset_Icc_self (hcyl X hX))])
    (by
      intro X hX
      obtain ⟨V, hXV, θ, hθ, hle, heq, hop⟩ := hd.sub X (hcyl X hX)
      refine ⟨V, hXV, fun Y => -θ Y, IsC21On.neg hθ, fun Y hY => ?_, by simp [heq], ?_⟩
      · have := hle Y ⟨hY.1, hcyl Y hY.2⟩
        change -u Y ≤ -θ Y
        linarith
      · have hop' : parabolicOp a b c θ X ≤ 0 := hop
        change 0 ≤ parabolicOp a b c (fun Y => -θ Y) X
        rw [parabolicOp_neg]; linarith)
    h ε hh0 hε0 hε2 hW x (by linarith)
  have : 0 < ε ^ (2 * k + 2) * h / 2 := by positivity
  have hconc' : ε ^ (2 * k + 2) * h / 2 ≤ -u (x, s) := hconc
  linarith

/-- **Zeros spread backwards locally.** -/
theorem eq_zero_near (hd : SMPData Ω T a b c u lam0 Λ Λ₁ Λ₂) {y : E} {s r : ℝ} (hr : 0 < r)
    (hrs : r ^ 2 < s) (hsT : s ≤ T) (hball : closedBall y (3 * r) ⊆ Ω) (hy : u (y, s) = 0) :
    ∀ x ∈ ball y r, ∀ t ∈ Ioc (s - r ^ 2) s, u (x, t) = 0 := by
  intro x hx t ht
  have hxy : ‖x - y‖ < r := by rw [mem_ball, dist_eq_norm] at hx; exact hx
  have hxΩ : ∀ {ρ : ℝ}, ρ ≤ 2 * r → closedBall x ρ ⊆ Ω := fun hρ => by
    refine (closedBall_subset_closedBall' ?_).trans hball
    rw [dist_eq_norm]; linarith
  have hmem : ∀ t' ∈ Icc 0 T, (x, t') ∈ closure Ω ×ˢ Icc 0 T := fun t' ht' =>
    ⟨subset_closure (hxΩ (by linarith : (0 : ℝ) ≤ 2 * r) (mem_closedBall_self le_rfl)), ht'⟩
  have hlt : ∀ t' ∈ Ioo (s - r ^ 2) s, u (x, t') = 0 := by
    intro t' ht'
    refine le_antisymm (hd.nonpos _ (hmem t' ⟨by linarith [ht'.1], by linarith [ht'.2]⟩)) ?_
    by_contra hneg
    push Not at hneg
    have := neg_of_neg_below hd hr (by linarith [ht'.1]) ht'.2 hsT (hxΩ le_rfl) hneg y
      (by rw [norm_sub_rev]; exact hxy.le)
    linarith
  rcases lt_or_eq_of_le ht.2 with hts | hts
  · exact hlt t ⟨ht.1, hts⟩
  · rw [hts]
    have hr2 : 0 < r ^ 2 := by positivity
    have hcont : ContinuousOn (fun t' => u (x, t')) (Icc (s - r ^ 2 / 2) s) :=
      hd.cont.comp (continuous_const.prodMk continuous_id).continuousOn fun t' ht' =>
        hmem t' ⟨by linarith [ht'.1], ht'.2.trans hsT⟩
    have hlim := le_of_continuousWithinAt_lt (f := fun _ => (0 : ℝ))
      (g := fun t' => u (x, t')) (t₁ := s - r ^ 2 / 2) (by linarith) continuousWithinAt_const
      (hcont s ⟨by linarith, le_rfl⟩)
      (fun t' ht' => (hlt t' ⟨by linarith [ht'.1], ht'.2⟩).ge)
    exact le_antisymm (hd.nonpos _ (hmem s ⟨by linarith, hsT⟩)) hlim

/-- **Interior zeros.** If `u(xb, tb) = 0` with `xb ∈ Ω`, `0 < tb ≤ T` and `Ω` is connected, then
`u ≡ 0` on `Ω × (0, tb]`. -/
theorem eq_zero_of_eq_zero_interior (hd : SMPData Ω T a b c u lam0 Λ Λ₁ Λ₂)
    (hΩc : IsPreconnected Ω) {xb : E} {tb : ℝ} (hxb : xb ∈ Ω) (_htb : 0 < tb) (htbT : tb ≤ T)
    (hzero : u (xb, tb) = 0) : ∀ x ∈ Ω, ∀ t ∈ Ioc 0 tb, u (x, t) = 0 := by
  -- vertical propagation
  have hvert : ∀ x ∈ Ω, ∀ τ, 0 < τ → τ ≤ tb → u (x, tb) = 0 → ∀ t ∈ Icc τ tb, u (x, t) = 0 := by
    intro x hx τ hτ hτt hx0
    obtain ⟨r, hr, hrτ, hball⟩ := exists_radius hd.open' hx hτ
    have hind : ∀ n : ℕ, ∀ t ∈ Icc τ tb, tb - n * (r ^ 2 / 2) ≤ t → u (x, t) = 0 := by
      intro n
      induction n with
      | zero =>
        intro t ht h1
        have : t = tb := le_antisymm ht.2 (by simpa using h1)
        rw [this]; exact hx0
      | succ n ih =>
        intro t ht h1
        set t' := min tb (t + r ^ 2 / 2) with ht'
        have ht'1 : t ≤ t' := le_min ht.2 (by nlinarith)
        have ht'2 : t' ≤ tb := min_le_left _ _
        have ht'3 : tb - n * (r ^ 2 / 2) ≤ t' := by
          rcases le_total tb (t + r ^ 2 / 2) with h | h
          · rw [ht', min_eq_left h]; have : (0 : ℝ) ≤ n * (r ^ 2 / 2) := by positivity
            linarith
          · rw [ht', min_eq_right h]; push_cast at h1; linarith
        have hu' := ih t' ⟨ht.1.trans ht'1, ht'2⟩ ht'3
        refine eq_zero_near hd hr (lt_of_lt_of_le hrτ (ht.1.trans ht'1)) (ht'2.trans htbT)
          hball hu' x (mem_ball_self hr) t ⟨?_, ht'1⟩
        have : t' ≤ t + r ^ 2 / 2 := min_le_right _ _
        nlinarith
    obtain ⟨n, hn⟩ := exists_nat_gt ((tb - τ) / (r ^ 2 / 2))
    intro t ht
    refine hind n t ht ?_
    rw [div_lt_iff₀ (by positivity)] at hn
    linarith [ht.1]
  intro x hx t ht
  -- horizontal propagation at the level `τ = t`
  set τ := t with hτ
  set A := {x ∈ Ω | ∀ t' ∈ Icc τ tb, u (x, t') = 0} with hA
  have hAo : IsOpen A := by
    rw [Metric.isOpen_iff]
    intro x hxA
    obtain ⟨r, hr, hrτ, hball⟩ := exists_radius hd.open' hxA.1 ht.1
    refine ⟨r, hr, fun x' hx' => ⟨hball (ball_subset_closedBall.trans
      (closedBall_subset_closedBall (by linarith)) hx'), fun t' ht' => ?_⟩⟩
    refine eq_zero_near hd hr (lt_of_lt_of_le hrτ ht'.1) (ht'.2.trans htbT) hball
      (hxA.2 t' ht') x' hx' t' ⟨by nlinarith, le_rfl⟩
  have hBo : IsOpen (Ω \ A) := by
    rw [Metric.isOpen_iff]
    intro x hxB
    have hxΩ := hxB.1
    have : ∃ t' ∈ Icc τ tb, u (x, t') ≠ 0 := by
      by_contra hcon
      push Not at hcon
      exact hxB.2 ⟨hxΩ, hcon⟩
    obtain ⟨t', ht', hne⟩ := this
    have hmem : (x, t') ∈ closure Ω ×ˢ Icc 0 T :=
      ⟨subset_closure hxΩ, ht.1.le.trans ht'.1, ht'.2.trans htbT⟩
    obtain ⟨δ, hδ, hδu⟩ := Metric.continuousWithinAt_iff.1 (hd.cont _ hmem) |u (x, t')|
      (abs_pos.2 hne)
    obtain ⟨ε, hε, hεΩ⟩ := Metric.isOpen_iff.1 hd.open' x hxΩ
    refine ⟨min δ ε, by positivity, fun x' hx' => ⟨hεΩ (ball_subset_ball (min_le_right _ _) hx'),
      fun hx'A => ?_⟩⟩
    have hx'Ω := hx'A.1
    have h1 := hx'A.2 t' ht'
    have hdist : dist (x', t') (x, t') < δ := by
      rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg]
      exact lt_of_lt_of_le (mem_ball.1 hx') (min_le_left _ _)
    have := hδu (show (x', t') ∈ closure Ω ×ˢ Icc 0 T from ⟨subset_closure hx'Ω, hmem.2⟩) hdist
    rw [h1, Real.dist_eq, zero_sub, abs_neg] at this
    exact lt_irrefl _ this
  have hxbA : xb ∈ A := ⟨hxb, hvert xb hxb τ ht.1 ht.2 hzero⟩
  by_contra hxne
  have hxB : x ∈ Ω \ A := ⟨hx, fun hxA => hxne (hxA.2 t ⟨le_rfl, ht.2⟩)⟩
  obtain ⟨z, hzΩ, hzA, hzB⟩ := hΩc A (Ω \ A) hAo hBo
    (fun z hz => by by_cases h : z ∈ A <;> [exact Or.inl h; exact Or.inr ⟨hz, h⟩])
    ⟨xb, hxb, hxbA⟩ ⟨x, hx, hxB⟩
  exact hzB.2 hzA

/-- Zeros on `Ω × (0, tb]` extend to `Ω̄ × (0, tb]`. -/
theorem eq_zero_closure (hd : SMPData Ω T a b c u lam0 Λ Λ₁ Λ₂) {tb : ℝ} (htbT : tb ≤ T)
    (h : ∀ x ∈ Ω, ∀ t ∈ Ioc 0 tb, u (x, t) = 0) :
    ∀ X ∈ closure Ω ×ˢ Ioc 0 tb, u X = 0 := by
  intro X hX
  have hcs : ContinuousOn (fun x => u (x, X.2)) (closure Ω) :=
    hd.cont.comp (continuous_id.prodMk continuous_const).continuousOn
      fun x hx => ⟨hx, hX.2.1.le, hX.2.2.trans htbT⟩
  have := EqOn.of_subset_closure (f := fun x => u (x, X.2)) (g := fun _ => (0 : ℝ))
    (fun x hx => h x hx X.2 hX.2) hcs continuousOn_const subset_closure le_rfl hX.1
  exact this

variable {p : E × ℝ → E} {p0 : E × ℝ → ℝ}

/-- **Lam–Lou, Theorem 1.1.9, part 2** (internal). -/
theorem eq_zero_of_isParabolicObliqueSetting (hset : IsParabolicObliqueSetting Ω T a b c p p0)
    (hu_cont : ContinuousOn u (closure Ω ×ˢ Icc 0 T))
    (hu : IsParabolicGenSubsolution (Ω ×ˢ Ioc 0 T) a b c (fun _ _ _ => 0) u)
    (hB : IsParabolicGenBoundarySubsolution (frontier Ω ×ˢ Ioc 0 T) (closure Ω ×ˢ Icc 0 T) p p0
      (fun _ => 0) u)
    (h0 : ∀ x ∈ Ω, u (x, 0) ≤ 0)
    {X₀ : E × ℝ} (hX₀ : X₀ ∈ closure Ω ×ˢ Ioc 0 T) (hX₀0 : u X₀ = 0) :
    ∀ X ∈ closure Ω ×ˢ Ioc 0 X₀.2, u X = 0 := by
  have hnonpos := nonpos_of_isParabolicObliqueSetting hset hu_cont hu hB h0
  obtain ⟨⟨hΩsc, hT, ha, hbc, hcc, lam0, hlam0, hell⟩, hobl, hp0⟩ := hset
  rw [isSmoothConnectedDomain_def] at hΩsc
  obtain ⟨hΩs, hΩc⟩ := hΩsc
  obtain ⟨hΩo, hΩb, -⟩ := isSmoothBoundedDomain_iff.1 hΩs
  set K := closure Ω ×ˢ Icc 0 T with hK
  have hKc : IsCompact K :=
    (Metric.isCompact_of_isClosed_isBounded isClosed_closure hΩb.closure).prod isCompact_Icc
  obtain ⟨Λ, Λ₁, Λ₂, hΛ₁, hΛ₂, hbd⟩ := exists_coeff_bounds hKc ha hbc hcc
  have hd : SMPData Ω T a b c u lam0 Λ Λ₁ Λ₂ :=
    ⟨hΩo, hlam0, hΛ₂, hell, hbd, hu_cont, hu, hnonpos⟩
  set t₀ := X₀.2 with ht₀
  have ht₀pos : 0 < t₀ := hX₀.2.1
  have ht₀T : t₀ ≤ T := hX₀.2.2
  -- an interior zero at time `t₀`
  have hzero : ∃ x ∈ Ω, u (x, t₀) = 0 := by
    by_cases hx₀ : X₀.1 ∈ Ω
    · exact ⟨X₀.1, hx₀, hX₀0⟩
    by_contra hcon
    push Not at hcon
    have hfr : X₀.1 ∈ frontier Ω := ⟨hX₀.1, by rwa [hΩo.interior_eq]⟩
    have hneg₀ : ∀ x ∈ Ω, u (x, t₀) < 0 := fun x hx =>
      lt_of_le_of_ne (hnonpos _ ⟨subset_closure hx, ht₀pos.le, ht₀T⟩) (hcon x hx)
    -- negativity on a strip below `t₀`
    obtain ⟨tstar, htstar0, htstar, hstrip⟩ : ∃ tstar : ℝ, 0 ≤ tstar ∧ tstar < t₀ ∧
        ∀ x ∈ Ω, ∀ t ∈ Ioc tstar t₀, u (x, t) < 0 := by
      by_contra hcon'
      push Not at hcon'
      obtain ⟨x', hx'⟩ := hΩc.nonempty
      have hall : ∀ t' ∈ Ioo 0 t₀, u (x', t') = 0 := by
        intro t' ht'
        obtain ⟨x, hx, t, ht, hut⟩ := hcon' t' ht'.1.le ht'.2
        have hut0 : u (x, t) = 0 :=
          le_antisymm (hnonpos _ ⟨subset_closure hx, show (0 : ℝ) ≤ t by linarith [ht.1, ht'.1],
            ht.2.trans ht₀T⟩) hut
        exact eq_zero_of_eq_zero_interior hd hΩc.isPreconnected hx (by linarith [ht.1, ht'.1])
          (ht.2.trans ht₀T) hut0 x' hx' t' ⟨ht'.1, ht.1.le⟩
      have hcont : ContinuousOn (fun t' => u (x', t')) (Icc (t₀ / 2) t₀) :=
        hu_cont.comp (continuous_const.prodMk continuous_id).continuousOn fun t' ht' =>
          ⟨subset_closure hx', by linarith [ht'.1], ht'.2.trans ht₀T⟩
      have hlim := le_of_continuousWithinAt_lt (f := fun _ => (0 : ℝ))
        (g := fun t' => u (x', t')) (t₁ := t₀ / 2) (by linarith) continuousWithinAt_const
        (hcont t₀ ⟨by linarith, le_rfl⟩)
        (fun t' ht' => (hall t' ⟨by linarith [ht'.1], ht'.2⟩).ge)
      linarith [hneg₀ x' hx']
    -- the boundary point lemma at `X₀`
    obtain ⟨R, hR, hRle, hball, hν⟩ := exists_small_ball_at_frontier hΩs hfr
      (show (0 : ℝ) < min 1 ((t₀ - tstar) / 2) by
        have : 0 < t₀ - tstar := by linarith
        positivity)
    set ν := inwardUnitNormal Ω X₀.1 with hνdef
    set y := X₀.1 + R • ν with hy
    have hR1 : R ≤ 1 := hRle.trans (min_le_left _ _)
    have hR2 : R ^ 2 < t₀ - tstar := by
      have : R ≤ (t₀ - tstar) / 2 := hRle.trans (min_le_right _ _)
      nlinarith
    obtain ⟨hPsub, hPcl⟩ := paraboloid_subset hR hball hR2 ht₀T htstar0
    set P := {X : E × ℝ | ‖X.1 - y‖ ^ 2 + (t₀ - X.2) < R ^ 2 ∧ X.2 < t₀} with hP
    have hPΩT : P ⊆ Ω ×ˢ Ioc 0 T := fun X hX =>
      ⟨(hPsub hX).1, lt_of_le_of_lt htstar0 (hPsub hX).2.1, (hPsub hX).2.2⟩
    have hPK : P ⊆ K := hPΩT.trans (prod_mono subset_closure Ioc_subset_Icc_self)
    have hx₀y : ‖X₀.1 - y‖ = R := by
      rw [hy, sub_add_cancel_left, norm_neg, norm_smul, hν, Real.norm_eq_abs, abs_of_pos hR,
        mul_one]
    have hβ : 0 < ⟪p X₀, X₀.1 - y⟫ := by
      have h1 := hobl X₀ ⟨hfr, hX₀.2.1.le, hX₀.2.2⟩
      rw [hy, sub_add_cancel_left, ← neg_smul, inner_smul_right]
      have : ⟪p X₀, -ν⟫ = -⟪p X₀, ν⟫ := inner_neg_right _ _
      rw [this] at h1
      nlinarith
    have hX₀eq : (X₀.1, t₀) = X₀ := rfl
    obtain ⟨δ, hδ, hq⟩ := boundary_point_lemma (a := a) (b := b) (c := c) (lam := lam0)
      (Λ := Λ) (Λ₁ := Λ₁) (Λ₂ := Λ₂) hR y t₀ hlam0 hΛ₁ hΛ₂
      (fun X hX => hell X (hPΩT hX)) (fun X hX => (hbd X (hPK hX)).1)
      (fun X hX => (hbd X (hPK hX)).2.1) (fun X hX => (hbd X (hPK hX)).2.2)
      (hu_cont.mono hPcl)
      (fun X hX => by
        obtain ⟨V, hXV, θ, hθ, hle, heq, hop⟩ := hu X (hPΩT hX)
        exact ⟨V, hXV, θ, hθ, fun Y hY => hle Y ⟨hY.1, hPΩT hY.2⟩, heq, hop⟩)
      X₀.1 hx₀y
      (fun X hX => by
        rw [hX₀eq, hX₀0]
        exact hstrip X.1 (hPsub hX).1 X.2 ⟨(hPsub hX).2.1, hX.2.le⟩)
      (fun X hX => by rw [hX₀eq, hX₀0, mul_zero])
      (p X₀) hβ
    obtain ⟨V, hX₀V, θ, hθ, hle, heq, hBθ⟩ := hB X₀ ⟨hfr, hX₀.2⟩
    have hseg : ∀ᶠ h in 𝓝[>] (0 : ℝ), (X₀.1 - h • p X₀, t₀) ∈ V ∩ K := by
      have hcont : Continuous fun h : ℝ => (X₀.1 - h • p X₀, t₀) :=
        (continuous_const.sub (continuous_id.smul continuous_const)).prodMk continuous_const
      have hV : ∀ᶠ h in 𝓝 (0 : ℝ), (X₀.1 - h • p X₀, t₀) ∈ V := by
        refine (hcont.continuousAt (x := 0)).preimage_mem_nhds ?_
        rw [zero_smul, sub_zero]
        exact (IsC21On.isOpen hθ).mem_nhds hX₀V
      filter_upwards [hV.filter_mono nhdsWithin_le_nhds,
        eventually_sub_smul_mem_ball hR hx₀y hβ] with h h1 h2
      exact ⟨h1, subset_closure (hball h2), ht₀pos.le, ht₀T⟩
    have hpos := fderiv_slice_pos_of_touch (w := u) hθ (x₁ := X₀.1) (s := t₀) hX₀V one_pos hδ
      (by filter_upwards [hseg] with h hh; rw [one_mul]; exact hle _ hh)
      (by rw [one_mul]; exact heq.symm)
      hq
    simp only at hBθ
    rw [heq, hX₀0, mul_zero, add_zero] at hBθ
    linarith
  obtain ⟨x, hx, hux⟩ := hzero
  exact eq_zero_closure hd ht₀T
    (eq_zero_of_eq_zero_interior hd hΩc.isPreconnected hx ht₀pos ht₀T hux)

end ReactionDiffusionLib.LamLou.Internal.Ch01Hopf

end
