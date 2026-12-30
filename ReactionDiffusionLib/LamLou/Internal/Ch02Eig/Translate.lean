/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.LamLou.Internal.Ch02Eig.Coeff
public import ReactionDiffusionLib.LamLou.Internal.Ch02Evol.EvolCompact
import ReactionDiffusionLib.LamLou.Internal.Ch02Eig.Periodic
import ReactionDiffusionLib.LamLou.Internal.Ch02Eig.HolderExt
import ReactionDiffusionLib.LamLou.Internal.Comparison.Weight
import ReactionDiffusionLib.LamLou.Internal.Ch01Refl.Chart
import ReactionDiffusionLib.ObliqueProblem.Internal.DomainBridge.Normal
import ReactionDiffusionLib.LamLou.Internal.PrincipalEigen.Setting
import ReactionDiffusionLib.LamLou.Internal.StrongMax.InteriorPositivity
import ReactionDiffusionLib.ParabolicOblique.Internal.Assembly.Solvability

/-!
# From the hypotheses of Lam–Lou, Theorem 2.1.1, to `EvolSetting` (internal)

`exists_evolSetting`: under the hypotheses of the frozen Theorem 2.1.1 with `N ≥ 1`, there are
Krylov-side coefficients and `T`-periodic boundary coefficients `β, γ` such that
`EvolSetting … q T' … (symmT a) b (ptOf β) c (p0Of γ)` holds for every `q > N + 2` and every
`T' > 0` (in particular for `T` and `2T`, as `periodOpX` needs). Here

* `symmT a` is the symmetric part of `a` (same quadratic form, `sum_symmT_quad`);
* `aKOf a`, `bKOf b`, `cKOf c` are `symmT a, b, c` in Krylov's time-first coordinates;
* `β, γ` extend `p, p⁰` from `∂Ω × ℝ` to all points, bounded, Lipschitz in `x`, `θ`-Hölder in
  `t` and `T`-periodic (`exists_holderExt`), and `ptOf β`, `p0Of γ` are the corresponding
  space-first coefficients, equal to `p, p⁰` on `∂Ω × ℝ`.
-/

@[expose] public section

noncomputable section

namespace ReactionDiffusionLib.LamLou.Internal.Ch02Eig

open MeasureTheory Set Filter Topology TauCeti TauCeti.PDE
  ReactionDiffusionLib.LamLou.Internal.Ch02Evol
  ReactionDiffusionLib.ParabolicOblique
open scoped ENNReal NNReal RealInnerProductSpace

variable {N : ℕ}

/-- `(t, x) ↦ (x, t)`: Krylov's time-first coordinates to space-first ones. -/
def toSpaceFirst (z : ℝ × (Fin N → ℝ)) : EuclideanSpace ℝ (Fin N) × ℝ := (WithLp.toLp 2 z.2, z.1)

@[simp] theorem toSpaceFirst_toTimeFirst (X : EuclideanSpace ℝ (Fin N) × ℝ) :
    toSpaceFirst (toTimeFirst X) = X := rfl

theorem continuous_toSpaceFirst : Continuous (toSpaceFirst (N := N)) :=
  ((PiLp.continuous_toLp 2 _).comp continuous_snd).prodMk continuous_fst

theorem uniformContinuous_toSpaceFirst : UniformContinuous (toSpaceFirst (N := N)) :=
  ((PiLp.uniformContinuous_toLp 2 _).comp uniformContinuous_snd).prodMk uniformContinuous_fst

/-- The symmetric part of `a` in time-first coordinates. -/
def aKOf (a : EuclideanSpace ℝ (Fin N) × ℝ → Matrix (Fin N) (Fin N) ℝ)
    (z : ℝ × (Fin N → ℝ)) : Matrix (Fin N) (Fin N) ℝ := symmT a (toSpaceFirst z)

/-- `b` in time-first coordinates. -/
def bKOf (b : EuclideanSpace ℝ (Fin N) × ℝ → EuclideanSpace ℝ (Fin N)) (i : Fin N)
    (z : ℝ × (Fin N → ℝ)) : ℝ := b (toSpaceFirst z) i

/-- `c` in time-first coordinates. -/
def cKOf (c : EuclideanSpace ℝ (Fin N) × ℝ → ℝ) (z : ℝ × (Fin N → ℝ)) : ℝ := c (toSpaceFirst z)

/-- The space-first oblique vector of time-first boundary coefficients `β`. -/
def ptOf (β : Fin N → ℝ × (Fin N → ℝ) → ℝ) (X : EuclideanSpace ℝ (Fin N) × ℝ) :
    EuclideanSpace ℝ (Fin N) := WithLp.toLp 2 fun i => β i (toTimeFirst X)

/-- The space-first Robin coefficient of a time-first `γ`. -/
def p0Of (γ : ℝ × (Fin N → ℝ) → ℝ) (X : EuclideanSpace ℝ (Fin N) × ℝ) : ℝ := γ (toTimeFirst X)

theorem parabolicCyl_bot_mem {Ω : Set (EuclideanSpace ℝ (Fin N))} {z : ℝ × (Fin N → ℝ)}
    (hz : z ∈ parabolicCyl Ω ⊥) : (toSpaceFirst z).1 ∈ Ω := hz.2

variable {Ω : Set (EuclideanSpace ℝ (Fin N))} {T : ℝ}
  {a : EuclideanSpace ℝ (Fin N) × ℝ → Matrix (Fin N) (Fin N) ℝ}
  {b p : EuclideanSpace ℝ (Fin N) × ℝ → EuclideanSpace ℝ (Fin N)}
  {c p0 : EuclideanSpace ℝ (Fin N) × ℝ → ℝ}

/-- **Extension of the boundary coefficients** to `T`-periodic `β, γ` on all points, bounded by
`B`, Lipschitz in `x` and `θ`-Hölder in `t`, equal to `p, p⁰` on `∂Ω × ℝ`. -/
theorem exists_boundaryExt (hN : 0 < N) (hset : IsParabolicObliqueSetting Ω T a b c p p0)
    (hpper : ∀ x ∈ frontier Ω, ∀ t : ℝ, p (x, t + T) = p (x, t) ∧ p0 (x, t + T) = p0 (x, t))
    (hp : ∃ θ L : ℝ, 1 / 2 < θ ∧ θ ≤ 1 ∧ ∀ x ∈ frontier Ω, ∀ y ∈ frontier Ω, ∀ t s : ℝ,
      ‖p (x, t) - p (y, s)‖ ≤ L * (dist x y + |t - s| ^ θ) ∧
        |p0 (x, t) - p0 (y, s)| ≤ L * (dist x y + |t - s| ^ θ)) :
    ∃ (θ L B : ℝ) (β : Fin N → ℝ × (Fin N → ℝ) → ℝ) (γ : ℝ × (Fin N → ℝ) → ℝ),
      1 / 2 < θ ∧ θ ≤ 1 ∧ 0 ≤ L ∧ 0 ≤ B ∧
      (∀ X ∈ frontier Ω ×ˢ (univ : Set ℝ), ptOf β X = p X ∧ p0Of γ X = p0 X) ∧
      (∀ i z, |β i z| ≤ B) ∧ (∀ z, |γ z| ≤ B) ∧
      (∀ i x y t s, |β i (t, x) - β i (s, y)| ≤
        L * (dist (WithLp.toLp 2 x : EuclideanSpace ℝ (Fin N)) (WithLp.toLp 2 y) +
          |t - s| ^ θ)) ∧
      (∀ x y t s, |γ (t, x) - γ (s, y)| ≤
        L * (dist (WithLp.toLp 2 x : EuclideanSpace ℝ (Fin N)) (WithLp.toLp 2 y) +
          |t - s| ^ θ)) ∧
      (∀ i (s : ℝ) (y : Fin N → ℝ), β i (s + T, y) = β i (s, y)) ∧
      ∀ (s : ℝ) (y : Fin N → ℝ), γ (s + T, y) = γ (s, y) := by
  obtain ⟨θ, L, hθ, hθ1, hpL⟩ := hp
  have hθ0 : 0 < θ := by linarith
  obtain ⟨-, -, ⟨B, hB0, hB⟩, -⟩ := boundary_facts hN hset hpper ⟨θ, L, hθ, hθ1, hpL⟩
  -- `L ≥ 0` (or the frontier is trivial, and any `L' ≥ 0` works)
  set L' := max L 0 with hL'
  have hL'0 : 0 ≤ L' := le_max_right _ _
  have hd0 : ∀ x y : EuclideanSpace ℝ (Fin N), ∀ t s : ℝ, 0 ≤ dist x y + |t - s| ^ θ :=
    fun x y t s => add_nonneg dist_nonneg (Real.rpow_nonneg (abs_nonneg _) _)
  have hmono : ∀ x y : EuclideanSpace ℝ (Fin N), ∀ t s : ℝ,
      L * (dist x y + |t - s| ^ θ) ≤ L' * (dist x y + |t - s| ^ θ) := fun x y t s =>
    mul_le_mul_of_nonneg_right (le_max_left _ _) (hd0 x y t s)
  have hcomp : ∀ i, ∃ G : EuclideanSpace ℝ (Fin N) × ℝ → ℝ,
      (∀ x ∈ frontier Ω, ∀ t, G (x, t) = p (x, t) i) ∧ (∀ X, |G X| ≤ |B|) ∧
      (∀ x y t s, |G (x, t) - G (y, s)| ≤ L' * (dist x y + |t - s| ^ θ)) ∧
      ∀ x t, G (x, t + T) = G (x, t) := fun i =>
    exists_holderExt (g := fun X => p X i) hθ0 hθ1 hL'0
      (fun x hx t => (PiLp.norm_apply_le (p (x, t)) i).trans (hB x hx t).1)
      (fun x hx y hy t s => by
        calc |p (x, t) i - p (y, s) i| = ‖(p (x, t) - p (y, s)) i‖ := by
              simp [Real.norm_eq_abs]
          _ ≤ ‖p (x, t) - p (y, s)‖ := PiLp.norm_apply_le _ i
          _ ≤ _ := (hpL x hx y hy t s).1.trans (hmono x y t s))
      fun x hx t => by simp only [(hpper x hx t).1]
  choose G hGeq hGB hGL hGper using hcomp
  obtain ⟨H, hHeq, hHB, hHL, hHper⟩ := exists_holderExt (g := p0) hθ0 hθ1 hL'0
    (fun x hx t => (hB x hx t).2) (fun x hx y hy t s => (hpL x hx y hy t s).2.trans
      (hmono x y t s)) fun x hx t => (hpper x hx t).2
  refine ⟨θ, L', |B|, fun i z => G i (toSpaceFirst z), fun z => H (toSpaceFirst z), hθ, hθ1,
    hL'0, abs_nonneg _, fun X hX => ⟨?_, hHeq X.1 hX.1 X.2⟩, fun i z => hGB i _,
    fun z => hHB _, fun i x y t s => hGL i _ _ t s, fun x y t s => hHL _ _ t s,
    fun i s y => hGper i _ s, fun s y => hHper _ s⟩
  ext i
  exact hGeq i X.1 hX.1 X.2

/-- **Two-sided ellipticity of the symmetric part** on `Ω × ℝ`, `0 < κ < 1`. -/
theorem exists_symmT_elliptic {Λ0 lam0 : ℝ} (hlam0 : 0 < lam0)
    (hbd : ∀ x ∈ closure Ω, ∀ t : ℝ, (∀ i j, |a (x, t) i j| ≤ Λ0) ∧ ‖b (x, t)‖ ≤ Λ0 ∧
      |c (x, t)| ≤ Λ0) (hΛ0 : 0 ≤ Λ0)
    (hell : ∀ x ∈ Ω, ∀ t : ℝ, ∀ ξ : EuclideanSpace ℝ (Fin N),
      lam0 * ‖ξ‖ ^ 2 ≤ ∑ i, ∑ j, a (x, t) i j * ξ i * ξ j) :
    ∃ κ : ℝ, (0 < κ ∧ κ < 1) ∧ ∀ X : EuclideanSpace ℝ (Fin N) × ℝ, X.1 ∈ Ω →
      ∀ ξ : Fin N → ℝ, κ * ∑ i, ξ i ^ 2 ≤ ∑ i, ∑ j, symmT a X i j * ξ i * ξ j ∧
        ∑ i, ∑ j, symmT a X i j * ξ i * ξ j ≤ κ⁻¹ * ∑ i, ξ i ^ 2 := by
  set κ := min (min lam0 (1 / (N * Λ0 + 1))) (1 / 2) with hκ
  have hNK : 0 ≤ (N : ℝ) * Λ0 := by positivity
  have hκpos : 0 < κ := lt_min (lt_min hlam0 (by positivity)) (by norm_num)
  have hκ1 : κ < 1 := (min_le_right _ _).trans_lt (by norm_num)
  have hκl : κ ≤ lam0 := (min_le_left _ _).trans (min_le_left _ _)
  have hκinv : (N : ℝ) * Λ0 ≤ κ⁻¹ := by
    have : κ ≤ 1 / (N * Λ0 + 1) := (min_le_left _ _).trans (min_le_right _ _)
    have h2 : N * Λ0 + 1 ≤ κ⁻¹ := by
      rw [le_inv_comm₀ (by positivity) hκpos]; simpa using this
    linarith
  refine ⟨κ, ⟨hκpos, hκ1⟩, fun X hX ξ => ?_⟩
  set η : EuclideanSpace ℝ (Fin N) := WithLp.toLp 2 ξ with hη
  have hnorm : ‖η‖ ^ 2 = ∑ i, ξ i ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
  have hsym : ∑ i, ∑ j, symmT a X i j * ξ i * ξ j = ∑ i, ∑ j, a X i j * η i * η j :=
    sum_symmT_quad a X ξ
  have hlow := hell X.1 hX X.2 η
  have hup := ReactionDiffusionLib.LamLou.StrongMax.sum_mul_le_card_mul_norm_sq
    (A := a X) (K := Λ0) (fun i j => (hbd X.1 (subset_closure hX) X.2).1 i j) η
  rw [hsym, ← hnorm]
  have hn0 : 0 ≤ ‖η‖ ^ 2 := sq_nonneg _
  constructor
  · nlinarith
  · nlinarith

/-- **The hypotheses of Lam–Lou, Theorem 2.1.1 (`N ≥ 1`) give `EvolSetting`** on every
interval `(0, T')`, for every `q > N + 2`, with `T`-periodic `β, γ`. -/
theorem exists_evolSetting (hN : 0 < N) (hset : IsParabolicObliqueSetting Ω T a b c p p0)
    (hper : ∀ x ∈ closure Ω, ∀ t : ℝ,
      a (x, t + T) = a (x, t) ∧ b (x, t + T) = b (x, t) ∧ c (x, t + T) = c (x, t))
    (hpper : ∀ x ∈ frontier Ω, ∀ t : ℝ, p (x, t + T) = p (x, t) ∧ p0 (x, t + T) = p0 (x, t))
    (hp : ∃ θ L : ℝ, 1 / 2 < θ ∧ θ ≤ 1 ∧ ∀ x ∈ frontier Ω, ∀ y ∈ frontier Ω, ∀ t s : ℝ,
      ‖p (x, t) - p (y, s)‖ ≤ L * (dist x y + |t - s| ^ θ) ∧
        |p0 (x, t) - p0 (y, s)| ≤ L * (dist x y + |t - s| ^ θ)) :
    ∃ (κ K δ θ lam Λ k : ℝ) (β : Fin N → ℝ × (Fin N → ℝ) → ℝ) (γ : ℝ × (Fin N → ℝ) → ℝ),
      (∀ i (s : ℝ) (y : Fin N → ℝ), β i (s + T, y) = β i (s, y)) ∧
      (∀ (s : ℝ) (y : Fin N → ℝ), γ (s + T, y) = γ (s, y)) ∧
      (∀ X ∈ frontier Ω ×ˢ (univ : Set ℝ), ptOf β X = p X ∧ p0Of γ X = p0 X) ∧
      ∀ q T' : ℝ, (N : ℝ) + 2 < q → 0 < T' →
        EvolSetting hN Ω 1 κ K δ θ (aKOf a) (bKOf b) (cKOf c) β γ q T' lam Λ k (symmT a) b
          (ptOf β) c (p0Of γ) := by
  obtain ⟨hac, hbc, hcc, ⟨Λ0, hΛ0, hbd⟩, lam0, hlam0, hell⟩ := coeff_facts hset hper
  obtain ⟨-, -, -, δ, hδ, hobl⟩ := boundary_facts hN hset hpper hp
  obtain ⟨θ, L, B, β, γ, hθ, hθ1, hL, hB, heq, hβB, hγB, hβL, hγL, hβper, hγper⟩ :=
    exists_boundaryExt hN hset hpper hp
  obtain ⟨κ, hκ, hell2⟩ := exists_symmT_elliptic hlam0 hbd hΛ0 hell
  have hθ0 : 0 < θ := by linarith
  have hΩs := hset.1.1
  have hΩb := (isSmoothConnectedDomain_iff.mp hΩs).1
  have hα := Comparison.isC2AlphaDomain_of_smooth hΩs hN
  have hΩo : IsOpen Ω := hΩb.isOpen
  have hT := hset.1.2.1
  have hcl : IsCompact (closure Ω) := setting_isCompact_closure hset
  have hmeas := Assembly.measurableSet_parabolicCyl_bot_of_isOpen hΩo
  have hmaps : MapsTo (toSpaceFirst (N := N)) (parabolicCyl Ω ⊥) (closure Ω ×ˢ univ) :=
    fun z hz => ⟨subset_closure hz.2, trivial⟩
  have hsub : Ω ×ˢ (univ : Set ℝ) ⊆ closure Ω ×ˢ univ := prod_mono subset_closure subset_rfl
  have hentry : ∀ i j, ContinuousOn (fun X => symmT a X i j) (closure Ω ×ˢ univ) := fun i j =>
    continuousOn_entry (continuousOn_symmT hac) i j
  have hbi : ∀ i, ContinuousOn (fun X => b X i) (closure Ω ×ˢ univ) := fun i =>
    (PiLp.continuous_apply 2 (fun _ : Fin N => ℝ) i).comp_continuousOn hbc
  have hβc : ∀ i, Continuous fun X : EuclideanSpace ℝ (Fin N) × ℝ => β i (toTimeFirst X) :=
    fun i => continuousOn_univ.1 <| continuousOn_of_hdist (L := L) hθ0
      fun X _ Y _ => by rw [Real.norm_eq_abs]; exact hβL i _ _ _ _
  have hγc : Continuous fun X : EuclideanSpace ℝ (Fin N) × ℝ => γ (toTimeFirst X) :=
    continuousOn_univ.1 <| continuousOn_of_hdist (L := L) hθ0
      fun X _ Y _ => by rw [Real.norm_eq_abs]; exact hγL _ _ _ _
  have hlip : ∀ (f : ℝ × (Fin N → ℝ) → ℝ), (∀ x y t s, |f (t, x) - f (s, y)| ≤
      L * (dist (WithLp.toLp 2 x : EuclideanSpace ℝ (Fin N)) (WithLp.toLp 2 y) +
        |t - s| ^ θ)) → (∃ L' : ℝ≥0, ∀ t : ℝ, ∀ x ∈ closure Ω, ∀ y ∈ closure Ω,
        |f (t, WithLp.ofLp x) - f (t, WithLp.ofLp y)| ≤ L' * dist x y) ∧
      ∃ L' : ℝ≥0, ∀ t s : ℝ, ∀ x ∈ closure Ω,
        |f (t, WithLp.ofLp x) - f (s, WithLp.ofLp x)| ≤ L' * |t - s| ^ θ := by
    intro f hf
    refine ⟨⟨L.toNNReal, fun t x _ y _ => ?_⟩, ⟨L.toNNReal, fun t s x _ => ?_⟩⟩
    · have := hf (WithLp.ofLp x) (WithLp.ofLp y) t t
      rw [Real.coe_toNNReal _ hL]
      simpa [Real.zero_rpow hθ0.ne'] using this
    · have := hf (WithLp.ofLp x) (WithLp.ofLp x) t s
      rw [Real.coe_toNNReal _ hL]
      simpa using this
  refine ⟨κ, Λ0 + B, δ, θ, lam0, Λ0, Λ0, β, γ, hβper, hγper, heq, fun q T' hq hT' => ?_⟩
  refine
    { ivp := ?_
      hΩ2 := Ch01Refl.isC2Domain_of_isSmoothConnectedDomain hN hΩs
      hΩα := hα
      hΩ := hΩo
      hΩb := hΩb.isBounded
      hq := hq
      hT := hT'
      ha := fun _ _ _ _ => rfl
      hb := fun _ _ _ => rfl
      hc := fun _ _ => rfl
      hβ := fun _ _ _ => rfl
      hγ := fun _ _ => rfl
      hpc := (((PiLp.continuous_toLp 2 _).comp (continuous_pi hβc)).continuousOn)
      hp0c := hγc.continuousOn
      evol := ?_ }
  · refine
      { hΩ := hα.isC11Domain
        hκ := hκ
        hK := by positivity
        hδ := hδ
        hθ := ⟨hθ, hθ1⟩
        ha_symm := fun z _ i j => symmT_symm a _ i j
        ha_ell := fun z hz ξ => hell2 (toSpaceFirst z) hz.2 ξ
        ha_uc := fun i j => ?_
        hb_meas := fun i => ((hbi i).comp continuous_toSpaceFirst.continuousOn
          hmaps).aemeasurable hmeas
        hb_bdd := fun i z hz => ?_
        hc_meas := (hcc.comp continuous_toSpaceFirst.continuousOn hmaps).aemeasurable hmeas
        hc_bdd := fun z hz => ?_
        hβ_lipx := fun i => (hlip (β i) (hβL i)).1
        hβ_holt := fun i => (hlip (β i) (hβL i)).2
        hβ_bdd := fun i z _ => (hβB i z).trans (by linarith)
        hγ_lipx := (hlip γ hγL).1
        hγ_holt := (hlip γ hγL).2
        hγ_bdd := fun z _ => (hγB z).trans (by linarith)
        hobl := fun t x hx => ?_ }
    · have h1 : UniformContinuousOn (fun X => symmT a X i j) (closure Ω ×ˢ univ) :=
        uniformContinuousOn_of_periodic hcl hT (hentry i j) fun x hx t => by
          simp only [symmT_apply, (hper x hx t).1]
      exact h1.comp uniformContinuous_toSpaceFirst.uniformContinuousOn hmaps
    · have := (hbd _ (subset_closure hz.2) z.1).2.1
      exact ((PiLp.norm_apply_le _ i).trans this).trans (by linarith)
    · exact (hbd _ (subset_closure hz.2) z.1).2.2.trans (by linarith)
    · have e : ∀ i, β i (t, WithLp.ofLp x) = p (x, t) i := fun i => by
        have := congrArg (fun v : EuclideanSpace ℝ (Fin N) => v i) (heq (x, t) ⟨hx, trivial⟩).1
        simpa [ptOf, toTimeFirst] using this
      simp only [e]
      rw [PrincipalEigen.sum_mul_eq_inner,
        ObliqueProblem.c1OutwardNormal_eq_neg_inwardUnitNormal hα]
      exact (hobl x hx t).trans (le_abs_self _)
  · refine
      { hN := hN
        hΩ := hΩb
        hlam := hlam0
        hco := ?_
        hk := hΛ0
        hck := fun X hX => (le_abs_self _).trans (hbd X.1 (subset_closure hX.1) X.2).2.2
        hobl := fun X hX => ?_ }
    · refine
        { hell := fun X hX ξ => ?_
          hbd := fun X hX => ⟨fun i j => ?_, (hbd X.1 (subset_closure hX.1) X.2).2.1,
            (hbd X.1 (subset_closure hX.1) X.2).2.2⟩
          ham := fun i j => ((hentry i j).mono hsub).aestronglyMeasurable
            (hΩo.measurableSet.prod MeasurableSet.univ)
          hbm := fun i => ((hbi i).mono hsub).aestronglyMeasurable
            (hΩo.measurableSet.prod MeasurableSet.univ) }
      · exact (hell X.1 hX.1 X.2 ξ).trans_eq (sum_symmT_quad a X (fun i => ξ i)).symm
      · have h1 := (hbd X.1 (subset_closure hX.1) X.2).1 i j
        have h2 := (hbd X.1 (subset_closure hX.1) X.2).1 j i
        rw [symmT_apply, abs_div, abs_two]
        have := abs_add_le (a X i j) (a X j i)
        linarith
    · obtain ⟨hp1, hp2⟩ := heq X hX
      rw [hp1, hp2]
      refine ⟨hδ.trans_le (hobl X.1 hX.1 X.2), ?_⟩
      exact forall_of_periodic_Icc (S := frontier Ω) (f := p0) hT
        (fun x hx t => (hpper x hx t).2) (P := fun _ v => 0 ≤ v)
        (fun x hx s hs => hset.2.2 (x, s) ⟨hx, hs⟩) X.1 hX.1 X.2

end ReactionDiffusionLib.LamLou.Internal.Ch02Eig

end
