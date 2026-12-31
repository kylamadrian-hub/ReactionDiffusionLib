/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.LamLou.Internal.Ch02Param.ConstResBd
public import ReactionDiffusionLib.LamLou.Internal.Ch02Param.ConstRes
import ReactionDiffusionLib.LamLou.Internal.Ch02Eig.Bridge
import ReactionDiffusionLib.LamLou.Internal.Ch01KS.KSUnit
import ReactionDiffusionLib.LamLou.Internal.Ch01Huska.NoMax
import ReactionDiffusionLib.ParabolicEmbedding.Internal.Bounded.Cylinder

/-!
# The periodic resolvent operators `R₀`, `B = ΔR₀`, `R_Y` (internal)

Compactness of `R₀` is in `ResCompact`. For
the constant coefficients `a = d₀ I`, `b = 0`, `c = −k` with Neumann boundary condition,
`d₀, k > 0`, `q > N + 2`, on `X = L_q(Ω × (0, 1])` (`exists_resolvent_ops`):

* `R₀ : X →L[ℝ] X`, `R₀ g` the periodic solution `u` of `u_t − d₀Δu + k u = g`
  (`IsPerNeumannSol`), well defined and linear by uniqueness (`IsPerNeumannSol.eqOn`), bounded by
  the sup bound;
* `R_Y : X →L[ℝ] (Ω̄ × [0, 1] →ᵇ ℝ)`, the continuous representative of `R₀ g`;
* `B : X →L[ℝ] X`, `B g = Δ(R₀ g) = ∑ᵢ D_{ii} u`, well defined by uniqueness of weak derivatives
  (`isW21pSobolev_ae_eq`), bounded by `exists_periodic_resolvent_const_bd`.

## Main statements

* `ReactionDiffusionLib.LamLou.Internal.Ch02Param.IsPerNeumannSol`
* `ReactionDiffusionLib.LamLou.Internal.Ch02Param.exists_resolvent_ops`
-/

public section

noncomputable section

namespace ReactionDiffusionLib.LamLou.Internal.Ch02Param

open MeasureTheory Set Filter Topology TauCeti TauCeti.PDE ReactionDiffusionLib.ParabolicEmbedding
  ReactionDiffusionLib.LamLou.Internal.Ch02Evol ReactionDiffusionLib.LamLou.Internal.Ch02Eig
open scoped ENNReal NNReal BoundedContinuousFunction

variable {N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin N))}

/-- The class of periodic Neumann solutions of `u_t − d₀Δu + k u = f` on `Ω × (0, 1]` (exponent
`q`): continuous on `Ω̄ × [0, 1]`, `u(·, 0) = u(·, 1)`, strong solution, spatial gradient
continuous up to the boundary with `∂u/∂n = 0` on `∂Ω × [0, 1]`. -/
@[expose] def IsPerNeumannSol (Ω : Set (EuclideanSpace ℝ (Fin N))) (d₀ k q : ℝ)
    (f u : EuclideanSpace ℝ (Fin N) × ℝ → ℝ) : Prop :=
  ContinuousOn u (closure Ω ×ˢ Icc 0 1) ∧ (∀ x ∈ closure Ω, u (x, 0) = u (x, 1)) ∧
    LamLou.IsParabolicStrongSolution q (Ω ×ˢ Ioc 0 1) (constA N d₀) 0 (fun _ => -k) f u ∧
    ∃ Du : EuclideanSpace ℝ (Fin N) × ℝ → EuclideanSpace ℝ (Fin N) →L[ℝ] ℝ,
      ContinuousOn Du (closure Ω ×ˢ Icc 0 1) ∧
      (∀ X ∈ Ω ×ˢ Icc 0 1, HasFDerivAt (fun y => u (y, X.2)) (Du X) X.1) ∧
      ∀ X ∈ frontier Ω ×ˢ Icc 0 1, Du X (-inwardUnitNormal Ω X.1) = 0

variable {d₀ k q : ℝ}

theorem IsPerNeumannSol.add {f₁ f₂ u₁ u₂ : EuclideanSpace ℝ (Fin N) × ℝ → ℝ}
    (h₁ : IsPerNeumannSol Ω d₀ k q f₁ u₁) (h₂ : IsPerNeumannSol Ω d₀ k q f₂ u₂) :
    IsPerNeumannSol Ω d₀ k q (fun X => f₁ X + f₂ X) (fun X => u₁ X + u₂ X) := by
  obtain ⟨c₁, p₁, s₁, D₁, hD₁, d₁, b₁⟩ := h₁
  obtain ⟨c₂, p₂, s₂, D₂, hD₂, d₂, b₂⟩ := h₂
  refine ⟨c₁.add c₂, fun x hx => by simp only [p₁ x hx, p₂ x hx], strongSol_add s₁ s₂,
    fun X => D₁ X + D₂ X, hD₁.add hD₂, fun X hX => (d₁ X hX).add (d₂ X hX), fun X hX => ?_⟩
  rw [add_apply, b₁ X hX, b₂ X hX, add_zero]

theorem IsPerNeumannSol.const_mul (t : ℝ) {f u : EuclideanSpace ℝ (Fin N) × ℝ → ℝ}
    (h : IsPerNeumannSol Ω d₀ k q f u) :
    IsPerNeumannSol Ω d₀ k q (fun X => t * f X) (fun X => t * u X) := by
  obtain ⟨hc, hp, ⟨ut, ux, uxx, hW, heq⟩, D, hD, hd, hb⟩ := h
  refine ⟨continuousOn_const.mul hc, fun x hx => by simp only [hp x hx],
    ⟨fun X => t * ut X, fun i X => t * ux i X, fun i j X => t * uxx i j X,
      Ch01KS.isW21pSobolev_const_mul t hW, ?_⟩, fun X => t • D X,
    (continuousOn_const (c := t)).smul hD,
    fun X hX => (hd X hX).const_mul t, fun X hX => ?_⟩
  · filter_upwards [heq] with X hX
    rw [← hX]
    simp only [mul_sub, Finset.mul_sum]
    ring_nf
  · rw [smul_apply, hb X hX, smul_zero]

theorem IsPerNeumannSol.congr_src {f f' u : EuclideanSpace ℝ (Fin N) × ℝ → ℝ}
    (h : IsPerNeumannSol Ω d₀ k q f u) (hff : f =ᵐ[volume.restrict (Ω ×ˢ Ioc 0 1)] f') :
    IsPerNeumannSol Ω d₀ k q f' u := by
  obtain ⟨hc, hp, ⟨ut, ux, uxx, hW, heq⟩, hg⟩ := h
  refine ⟨hc, hp, ⟨ut, ux, uxx, hW, ?_⟩, hg⟩
  filter_upwards [heq, hff] with X h1 h2
  rw [h1, h2]

/-- **Uniqueness in the periodic class** (`eqOn_periodic_const`). -/
theorem IsPerNeumannSol.eqOn (hN : 0 < N) (hΩ : IsSmoothConnectedDomain Ω) (hd₀ : 0 < d₀)
    (hk : 0 < k) {q' : ℝ} (hq : (N : ℝ) + 1 ≤ q) (hq' : (N : ℝ) + 1 ≤ q')
    {f f' u v : EuclideanSpace ℝ (Fin N) × ℝ → ℝ} (h : IsPerNeumannSol Ω d₀ k q f u)
    (h' : IsPerNeumannSol Ω d₀ k q' f' v) (hff : f =ᵐ[volume.restrict (Ω ×ˢ Ioc 0 1)] f') :
    ∀ X ∈ closure Ω ×ˢ Icc 0 1, u X = v X :=
  eqOn_periodic_const hN hΩ hd₀ hk hq hq' hff h.1 h.2.1 h.2.2.1 h.2.2.2 h'.1 h'.2.1 h'.2.2.1
    h'.2.2.2

theorem sum_constA_mul (d₀ : ℝ) (X : EuclideanSpace ℝ (Fin N) × ℝ) (M : Fin N → Fin N → ℝ) :
    ∑ i, ∑ j, constA N d₀ X i j * M i j = d₀ * ∑ i, M i i := by
  simp [constA_apply, Matrix.smul_apply, Matrix.one_apply, Finset.mul_sum]

/-- **The resolvent operators.** For `d₀, k > 0` and `q > N + 2` there are bounded operators
`R₀, B` on `X = L_q(Ω × (0, 1])` and `R_Y : X → (Ω̄ × [0, 1] →ᵇ ℝ)` such that for every `g ∈ X`
there is a periodic Neumann solution `u` of `u_t − d₀Δu + k u = g` (with explicit `W^{2,1}_q`
witnesses) with `R₀ g = u` a.e., `R_Y g = u` on `Ω̄ × [0, 1]` and `B g = ∑ᵢ D_{ii} u` a.e.;
`|u| ≤ C ‖g‖` and `‖u_t‖_q, ‖D_i u‖_q, ‖D_{ij} u‖_q ≤ D ‖g‖`. -/
theorem exists_resolvent_ops (hN : 0 < N) (hΩ : IsSmoothConnectedDomain Ω) (hd₀ : 0 < d₀)
    (hk : 0 < k) (hq : (N : ℝ) + 2 < q) [Fact (1 ≤ ENNReal.ofReal q)] :
    ∃ C D : ℝ, 0 ≤ C ∧ 0 ≤ D ∧
    ∃ (R0 B : Lp ℝ (ENNReal.ofReal q) (volume.restrict (Ω ×ˢ Ioc (0 : ℝ) 1)) →L[ℝ]
        Lp ℝ (ENNReal.ofReal q) (volume.restrict (Ω ×ˢ Ioc (0 : ℝ) 1)))
      (RY : Lp ℝ (ENNReal.ofReal q) (volume.restrict (Ω ×ˢ Ioc (0 : ℝ) 1)) →L[ℝ]
        (↥(closure Ω ×ˢ Icc (0 : ℝ) 1) →ᵇ ℝ)),
      ∀ g : Lp ℝ (ENNReal.ofReal q) (volume.restrict (Ω ×ˢ Ioc (0 : ℝ) 1)),
      ∃ (u ut : EuclideanSpace ℝ (Fin N) × ℝ → ℝ)
        (ux : Fin N → EuclideanSpace ℝ (Fin N) × ℝ → ℝ)
        (uxx : Fin N → Fin N → EuclideanSpace ℝ (Fin N) × ℝ → ℝ),
        IsPerNeumannSol Ω d₀ k q g u ∧
        IsW21pSobolev q (Ω ×ˢ Ioc 0 1) (fun X => (u X : ℂ)) (fun X => (ut X : ℂ))
          (fun i X => (ux i X : ℂ)) (fun i j X => (uxx i j X : ℂ)) ∧
        (∀ᵐ X ∂(volume.restrict (Ω ×ˢ Ioc (0 : ℝ) 1)),
          ut X - d₀ * ∑ i, uxx i i X + k * u X = g X) ∧
        (R0 g : EuclideanSpace ℝ (Fin N) × ℝ → ℝ) =ᵐ[volume.restrict (Ω ×ˢ Ioc (0 : ℝ) 1)] u ∧
        (∀ X : ↥(closure Ω ×ˢ Icc (0 : ℝ) 1), RY g X = u X) ∧
        (B g : EuclideanSpace ℝ (Fin N) × ℝ → ℝ) =ᵐ[volume.restrict (Ω ×ˢ Ioc (0 : ℝ) 1)]
          (fun X => ∑ i, uxx i i X) ∧
        (∀ X ∈ closure Ω ×ˢ Icc (0 : ℝ) 1, |u X| ≤ C * ‖g‖) ∧
        eLpNorm ut (ENNReal.ofReal q) (volume.restrict (Ω ×ˢ Ioc (0 : ℝ) 1)) ≤
          ENNReal.ofReal (D * ‖g‖) ∧
        (∀ i, eLpNorm (ux i) (ENNReal.ofReal q) (volume.restrict (Ω ×ˢ Ioc (0 : ℝ) 1)) ≤
          ENNReal.ofReal (D * ‖g‖)) ∧
        ∀ i j, eLpNorm (uxx i j) (ENNReal.ofReal q) (volume.restrict (Ω ×ˢ Ioc (0 : ℝ) 1)) ≤
          ENNReal.ofReal (D * ‖g‖) := by
  obtain ⟨C, D, hC, hD, hR⟩ := exists_periodic_resolvent_const_bd hN hΩ hd₀ hk hq
  obtain ⟨κ, K, δ, θ, lam, Λ, k', β, γ, -, -, -, hS⟩ := exists_evolSetting_const hN hΩ hd₀ k
  have S := hS q 1 hq one_pos
  have hΩo : IsOpen Ω := S.hΩ
  set μQ := volume.restrict (Ω ×ˢ Ioc (0 : ℝ) 1) with hμQ
  set p := ENNReal.ofReal q with hp
  set KS := closure Ω ×ˢ Icc (0 : ℝ) 1 with hKS
  have hQm : MeasurableSet (Ω ×ˢ Ioc (0 : ℝ) 1) := hΩo.measurableSet.prod measurableSet_Ioc
  have hQK : Ω ×ˢ Ioc (0 : ℝ) 1 ⊆ KS := prod_mono subset_closure Ioc_subset_Icc_self
  have hex : ∀ g : Lp ℝ p μQ, ∃ u, IsPerNeumannSol Ω d₀ k q g u ∧
      (∀ X ∈ KS, |u X| ≤ C * ‖g‖) ∧
      ∀ (q' : ℝ) (ut : EuclideanSpace ℝ (Fin N) × ℝ → ℝ)
        (ux : Fin N → EuclideanSpace ℝ (Fin N) × ℝ → ℝ)
        (uxx : Fin N → Fin N → EuclideanSpace ℝ (Fin N) × ℝ → ℝ),
        IsW21pSobolev q' (Ω ×ˢ Ioc 0 1) (fun X => (u X : ℂ)) (fun X => (ut X : ℂ))
          (fun i X => (ux i X : ℂ)) (fun i j X => (uxx i j X : ℂ)) →
        eLpNorm ut p μQ ≤ ENNReal.ofReal (D * ‖g‖) ∧
        (∀ i, eLpNorm (ux i) p μQ ≤ ENNReal.ofReal (D * ‖g‖)) ∧
        ∀ i j, eLpNorm (uxx i j) p μQ ≤ ENNReal.ofReal (D * ‖g‖) := by
    intro g
    have hm := Lp.aestronglyMeasurable g
    have hfm : Measurable hm.mk := hm.stronglyMeasurable_mk.measurable
    have hfg : (g : EuclideanSpace ℝ (Fin N) × ℝ → ℝ) =ᵐ[μQ] hm.mk := hm.ae_eq_mk
    have hfq : MemLp hm.mk p μQ := (Lp.memLp g).ae_eq hfg
    have hE : (eLpNorm hm.mk p μQ).toReal = ‖g‖ := by
      rw [Lp.norm_def, eLpNorm_congr_ae hfg]
    obtain ⟨u, hc, hper, hs, hDu, hsup, hder⟩ := hR hm.mk hfm hfq
    refine ⟨u, IsPerNeumannSol.congr_src ⟨hc, hper, hs, hDu⟩ hfg.symm,
      fun X hX => (hsup X hX).trans_eq (by rw [hE]), fun q' ut ux uxx hW => ?_⟩
    rw [← hE]
    exact hder q' ut ux uxx hW
  choose sol hsol hsup hder using hex
  have hw : ∀ g : Lp ℝ p μQ, ∃ (ut : EuclideanSpace ℝ (Fin N) × ℝ → ℝ)
      (ux : Fin N → EuclideanSpace ℝ (Fin N) × ℝ → ℝ)
      (uxx : Fin N → Fin N → EuclideanSpace ℝ (Fin N) × ℝ → ℝ),
      IsW21pSobolev q (Ω ×ˢ Ioc 0 1) (fun X => (sol g X : ℂ)) (fun X => (ut X : ℂ))
        (fun i X => (ux i X : ℂ)) (fun i j X => (uxx i j X : ℂ)) ∧
      ∀ᵐ X ∂μQ, ut X - ∑ i, ∑ j, constA N d₀ X i j * uxx i j X -
        ∑ i, (0 : EuclideanSpace ℝ (Fin N) × ℝ → EuclideanSpace ℝ (Fin N)) X i * ux i X -
        (fun _ => -k) X * sol g X = g X := fun g => (hsol g).2.2.1
  choose st sx sxx hW hE using hw
  have hmem : ∀ g, MemLp (sol g) p μQ := fun g => by simpa using (hW g).1.re
  have hmemxx : ∀ g i j, MemLp (sxx g i j) p μQ := fun g i j => by
    simpa using ((hW g).2.2.1 i j).re
  have hmemB : ∀ g, MemLp (fun X => ∑ i, sxx g i i X) p μQ := fun g =>
    memLp_finsetSum _ fun i _ => hmemxx g i i
  have hq1 : (N : ℝ) + 1 ≤ q := by linarith
  have hKQ : ∀ {u v : EuclideanSpace ℝ (Fin N) × ℝ → ℝ}, (∀ X ∈ KS, u X = v X) →
      u =ᵐ[μQ] v := fun h => by
    filter_upwards [ae_restrict_mem hQm] with X hX
    exact h X (hQK hX)
  have hadd : ∀ g₁ g₂ : Lp ℝ p μQ, ∀ X ∈ KS, sol (g₁ + g₂) X = sol g₁ X + sol g₂ X :=
    fun g₁ g₂ => (hsol (g₁ + g₂)).eqOn hN hΩ hd₀ hk hq1 hq1 ((hsol g₁).add (hsol g₂)) (by
      filter_upwards [Lp.coeFn_add g₁ g₂] with X hX
      simpa using hX)
  have hsmul : ∀ (t : ℝ) (g : Lp ℝ p μQ), ∀ X ∈ KS, sol (t • g) X = t * sol g X :=
    fun t g => (hsol (t • g)).eqOn hN hΩ hd₀ hk hq1 hq1 ((hsol g).const_mul t) (by
      filter_upwards [Lp.coeFn_smul t g] with X hX
      simpa using hX)
  have hlap : ∀ (g : Lp ℝ p μQ) {q' : ℝ} {u' ut' : EuclideanSpace ℝ (Fin N) × ℝ → ℝ}
      {ux' : Fin N → EuclideanSpace ℝ (Fin N) × ℝ → ℝ}
      {uxx' : Fin N → Fin N → EuclideanSpace ℝ (Fin N) × ℝ → ℝ},
      IsW21pSobolev q' (Ω ×ˢ Ioc 0 1) (fun X => (u' X : ℂ)) (fun X => (ut' X : ℂ))
        (fun i X => (ux' i X : ℂ)) (fun i j X => (uxx' i j X : ℂ)) →
      (∀ X ∈ KS, sol g X = u' X) → ∀ i j, sxx g i j =ᵐ[μQ] uxx' i j := by
    intro g q' u' ut' ux' uxx' hW' h i j
    have hI : (fun X => (sol g X : ℂ)) =ᵐ[volume.restrict (interior (Ω ×ˢ Ioc (0 : ℝ) 1))]
        fun X => (u' X : ℂ) := by
      rw [Bounded.restrict_interior_prod_Ioc hΩo 1]
      filter_upwards [hKQ h] with X hX
      rw [hX]
    obtain ⟨-, -, hxx⟩ := isW21pSobolev_ae_eq (hW g) hW' hI
    rw [Bounded.restrict_interior_prod_Ioc hΩo 1] at hxx
    filter_upwards [hxx i j] with X hX
    exact_mod_cast hX
  -- the volume factor
  set V : ℝ≥0∞ := μQ univ ^ p.toReal⁻¹ with hV
  have hVf : V ≠ ∞ := by
    have hbd : Bornology.IsBounded (Ω ×ˢ Ioc (0 : ℝ) 1) :=
      S.hΩb.prod (Metric.isBounded_Icc 0 1 |>.subset Ioc_subset_Icc_self)
    refine ENNReal.rpow_ne_top_of_nonneg (by positivity) ?_
    rw [hμQ, Measure.restrict_apply_univ]
    exact hbd.measure_lt_top.ne
  -- `R₀`
  let R0l : Lp ℝ p μQ →ₗ[ℝ] Lp ℝ p μQ :=
    { toFun := fun g => (hmem g).toLp
      map_add' := fun g₁ g₂ => by
        rw [← MemLp.toLp_add]
        exact MemLp.toLp_congr _ _ (hKQ (hadd g₁ g₂))
      map_smul' := fun t g => by
        rw [RingHom.id_apply, ← MemLp.toLp_const_smul]
        exact MemLp.toLp_congr _ _ (hKQ (hsmul t g)) }
  have hR0b : ∀ g, ‖R0l g‖ ≤ V.toReal * C * ‖g‖ := fun g => by
    change ‖(hmem g).toLp‖ ≤ _
    rw [Lp.norm_toLp]
    have h1 := eLpNorm_le_of_ae_bound (C := C * ‖g‖) (p := p) (hmem g).aestronglyMeasurable (by
      filter_upwards [ae_restrict_mem hQm] with X hX
      exact (Real.norm_eq_abs _).trans_le (hsup g X (hQK hX)))
    calc (eLpNorm (sol g) p μQ).toReal ≤ (V * ENNReal.ofReal (C * ‖g‖)).toReal :=
          ENNReal.toReal_mono (ENNReal.mul_ne_top hVf ENNReal.ofReal_ne_top) h1
      _ = V.toReal * C * ‖g‖ := by
        rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]; ring
  -- `B`
  have hBadd : ∀ g₁ g₂ : Lp ℝ p μQ, (fun X => ∑ i, sxx (g₁ + g₂) i i X) =ᵐ[μQ]
      (fun X => ∑ i, sxx g₁ i i X) + fun X => ∑ i, sxx g₂ i i X := fun g₁ g₂ => by
    have h := hlap (g₁ + g₂) (Ch01Huska.isW21pSobolev_add (hW g₁) (hW g₂)) (hadd g₁ g₂)
    filter_upwards [eventually_all.2 fun i => h i i] with X hX
    simp only [Pi.add_apply, hX, Finset.sum_add_distrib]
  have hBsmul : ∀ (t : ℝ) (g : Lp ℝ p μQ), (fun X => ∑ i, sxx (t • g) i i X) =ᵐ[μQ]
      t • fun X => ∑ i, sxx g i i X := fun t g => by
    have h := hlap (t • g) (Ch01KS.isW21pSobolev_const_mul t (hW g)) (hsmul t g)
    filter_upwards [eventually_all.2 fun i => h i i] with X hX
    simp only [Pi.smul_apply, hX, smul_eq_mul, Finset.mul_sum]
  let Bl : Lp ℝ p μQ →ₗ[ℝ] Lp ℝ p μQ :=
    { toFun := fun g => (hmemB g).toLp
      map_add' := fun g₁ g₂ => by
        rw [← MemLp.toLp_add]
        exact MemLp.toLp_congr _ _ (hBadd g₁ g₂)
      map_smul' := fun t g => by
        rw [RingHom.id_apply, ← MemLp.toLp_const_smul]
        exact MemLp.toLp_congr _ _ (hBsmul t g) }
  have hBb : ∀ g, ‖Bl g‖ ≤ N * D * ‖g‖ := fun g => by
    change ‖(hmemB g).toLp‖ ≤ _
    rw [Lp.norm_toLp]
    have hp1 : 1 ≤ p := Fact.out
    have h1 : eLpNorm (fun X => ∑ i, sxx g i i X) p μQ ≤
        ∑ _i : Fin N, ENNReal.ofReal (D * ‖g‖) := by
      have e : (fun X => ∑ i, sxx g i i X) = ∑ i, sxx g i i := by
        funext X; simp
      rw [e]
      exact (eLpNorm_sum_le hp1).trans (Finset.sum_le_sum fun i _ =>
        (hder g q (st g) (sx g) (sxx g) (hW g)).2.2 i i)
    calc (eLpNorm (fun X => ∑ i, sxx g i i X) p μQ).toReal ≤
          (∑ _i : Fin N, ENNReal.ofReal (D * ‖g‖)).toReal :=
          ENNReal.toReal_mono (ENNReal.sum_ne_top.2 fun _ _ => ENNReal.ofReal_ne_top) h1
      _ = N * D * ‖g‖ := by
        rw [ENNReal.toReal_sum (fun _ _ => ENNReal.ofReal_ne_top)]
        simp only [ENNReal.toReal_ofReal (by positivity : 0 ≤ D * ‖g‖), Finset.sum_const,
          Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring
  -- `R_Y`
  have : CompactSpace KS :=
    isCompact_iff_compactSpace.1 (S.hΩb.isCompact_closure.prod isCompact_Icc)
  let RYl : Lp ℝ p μQ →ₗ[ℝ] (KS →ᵇ ℝ) :=
    { toFun := fun g =>
        BoundedContinuousFunction.mkOfCompact ⟨fun X => sol g X, (hsol g).1.domRestrict⟩
      map_add' := fun g₁ g₂ => by
        ext X
        simp only [BoundedContinuousFunction.mkOfCompact_apply, FunLike.coe_add, Pi.add_apply]
        exact hadd g₁ g₂ X X.prop
      map_smul' := fun t g => by
        ext X
        simp only [BoundedContinuousFunction.mkOfCompact_apply, FunLike.coe_smul,
          RingHom.id_apply]
        exact hsmul t g X X.prop }
  have hRYb : ∀ g, ‖RYl g‖ ≤ C * ‖g‖ := fun g =>
    (BoundedContinuousFunction.norm_le (by positivity)).2 fun X =>
      (Real.norm_eq_abs _).trans_le (hsup g X X.prop)
  refine ⟨C, D, hC, hD, R0l.mkContinuous _ hR0b, Bl.mkContinuous _ hBb, RYl.mkContinuous _ hRYb,
    fun g => ⟨sol g, st g, sx g, sxx g, hsol g, hW g, ?_, MemLp.coeFn_toLp (hmem g), fun X => rfl,
      MemLp.coeFn_toLp (hmemB g), hsup g, hder g q (st g) (sx g) (sxx g) (hW g)⟩⟩
  filter_upwards [hE g] with X hX
  rw [← hX, sum_constA_mul]
  simp

end ReactionDiffusionLib.LamLou.Internal.Ch02Param

end
