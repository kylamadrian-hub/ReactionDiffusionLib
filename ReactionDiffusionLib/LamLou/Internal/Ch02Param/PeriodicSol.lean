/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.LamLou.Internal.Ch02Param.Decay
public import ReactionDiffusionLib.LamLou.Internal.Ch02Param.ZeroInitSource
public import ReactionDiffusionLib.LamLou.Internal.Ch02Param.ShiftLift
public import ReactionDiffusionLib.LamLou.Internal.Ch02Param.PerExt
public import ReactionDiffusionLib.LamLou.Internal.Ch02Eig.EvolShift
public import ReactionDiffusionLib.LamLou.Internal.Ch02Eig.Smoothing
import ReactionDiffusionLib.LamLou.Internal.Ch02Evol.StrongAux

/-!
# The periodic solution with a source (internal)

Setting: `EvolSetting` on `(0, 1)` and `(0, 2)`,
`1`-periodic Krylov boundary coefficients, Lam–Lou coefficients invariant under the time shift
by `1`, and `c ≤ −μ` with `μ > 0` (so the period map is a contraction, `‖Φ‖ ≤ e^{−μ}`).

For a real measurable source `f ∈ L_q(Ω × (0, 1])` let `w` be the zero-initial solution on
`(0, 2)` with the periodic source `perSrc f` (`exists_zeroInitial_source`), `y = Re W(·, 1)`
(liftable, `mem_liftSet_of_shift`), `u₀ = (I − Φ)⁻¹ y` in `closure (liftSet …)`
(`exists_sub_eq_of_norm_lt_one`; `u₀ = Φ u₀ + y` is liftable by `periodOp_mem_liftSet`), and
`v` the lift solution from `u₀` on `(0, 2)`. Then `P = Re (V + W)` is `1`-periodic on
`Ω̄ × [0, 2]` (`exists_periodic_source_sol`): `D = P(· + 1) − P` is a class solution on `[0, 1]`
(`isEvolSol_shift_sub`, the sources cancel by periodicity) with `D(·, 0) = Φ u₀ + y − u₀ = 0`, so
`D = 0` (`IsEvolSol.eqOn`).

## Main statements

* `ReactionDiffusionLib.LamLou.Internal.Ch02Param.isEvolSol_shift_sub`
* `ReactionDiffusionLib.LamLou.Internal.Ch02Param.exists_periodic_source_sol`
-/

public section

noncomputable section

namespace ReactionDiffusionLib.LamLou.Internal.Ch02Param

open MeasureTheory Set Filter Topology TauCeti TauCeti.PDE ReactionDiffusionLib.Krylov
  ReactionDiffusionLib.ParabolicOblique ReactionDiffusionLib.LamLou.Internal.Ch02Evol
open scoped ENNReal NNReal

variable {N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin N))}
  {a : EuclideanSpace ℝ (Fin N) × ℝ → Matrix (Fin N) (Fin N) ℝ}
  {b p : EuclideanSpace ℝ (Fin N) × ℝ → EuclideanSpace ℝ (Fin N)}
  {c p0 : EuclideanSpace ℝ (Fin N) × ℝ → ℝ}

/-- The time shift by `1`. -/
abbrev tshift (N : ℕ) : EuclideanSpace ℝ (Fin N) × ℝ := ((0 : EuclideanSpace ℝ (Fin N)), 1)

/-- **Shift difference of a strong solution with a periodic source.** If `u` is a strong
solution on `Ω × (0, 2]` (exponent `q ≥ N + 1`) with a source `F` satisfying `F(X + (0, 1)) = F X`
on `Ω × (0, 1]`, continuous on `Ω̄ × [0, 2]` with a spatial gradient continuous on
`Ω̄ × [0, 2]` and the classical boundary condition, and the coefficients are invariant under
the shift, then `u(· + (0, 1)) − u` is a class solution on `[0, 1]`. -/
theorem isEvolSol_shift_sub (hΩb : Bornology.IsBounded Ω) (hΩo : IsOpen Ω) {q : ℝ}
    (hq : (N : ℝ) + 1 ≤ q)
    (hco : ∀ X ∈ Ω ×ˢ (univ : Set ℝ), a (X + tshift N) = a X ∧ b (X + tshift N) = b X ∧
      c (X + tshift N) = c X)
    (hpb : ∀ X ∈ frontier Ω ×ˢ (univ : Set ℝ), p (X + tshift N) = p X ∧
      p0 (X + tshift N) = p0 X)
    {F u : EuclideanSpace ℝ (Fin N) × ℝ → ℝ}
    (hF : ∀ X ∈ Ω ×ˢ Ioc 0 1, F (X + tshift N) = F X)
    (hc : ContinuousOn u (closure Ω ×ˢ Icc 0 2))
    (hs : LamLou.IsParabolicStrongSolution q (Ω ×ˢ Ioc 0 2) a b c F u)
    {Du : EuclideanSpace ℝ (Fin N) × ℝ → EuclideanSpace ℝ (Fin N) →L[ℝ] ℝ}
    (hDc : ContinuousOn Du (closure Ω ×ˢ Icc 0 2))
    (hDd : ∀ X ∈ Ω ×ˢ Ioc 0 2, HasFDerivAt (fun y => u (y, X.2)) (Du X) X.1)
    (hB : ∀ X ∈ frontier Ω ×ˢ Ioc 0 2, Du X (p X) + p0 X * u X = 0) :
    IsEvolSol Ω a b p c p0 0 1 (fun X => u (X + tshift N) - u X) := by
  set h := tshift N with hh
  have hQm : MeasurableSet (Ω ×ˢ Ioc (0 : ℝ) 1) := hΩo.measurableSet.prod measurableSet_Ioc
  have hbd2 : Bornology.IsBounded (Ω ×ˢ Icc (0 : ℝ) 2) := hΩb.prod (Metric.isBounded_Icc 0 2)
  have hpre : (· + -h) ⁻¹' (Ω ×ˢ Ioc (0 : ℝ) 1) ⊆ Ω ×ˢ Ioc 0 2 := fun X hX => by
    simp only [hh, mem_preimage, mem_prod, Prod.fst_add, Prod.snd_add, Prod.fst_neg,
      Prod.snd_neg, neg_zero, add_zero, mem_Ioc] at hX
    exact ⟨hX.1, by linarith [hX.2.1], by linarith [hX.2.2]⟩
  have hs1 := strongSol_restrict hpre
    ((measure_mono (hpre.trans (prod_mono subset_rfl Ioc_subset_Icc_self))).trans_lt
      hbd2.measure_lt_top).ne le_rfl hs
  have hsh := Ch02Eig.strongSol_shift hQm h (fun X hX => hco X ⟨hX.1, mem_univ _⟩) hs1
  have hs0 : LamLou.IsParabolicStrongSolution q (Ω ×ˢ Ioc 0 1) a b c F u :=
    strongSol_restrict (prod_mono subset_rfl (Ioc_subset_Ioc_right (by norm_num)))
      ((measure_mono (prod_mono subset_rfl (Ioc_subset_Icc_self.trans
        (Icc_subset_Icc_right (by norm_num))))).trans_lt hbd2.measure_lt_top).ne le_rfl hs
  have hdiff := Ch02Param.strongSol_sub_rhs hsh hs0
  have hmapsI : ∀ {I J : Set ℝ}, (∀ t ∈ I, t + 1 ∈ J) → ∀ {A : Set (EuclideanSpace ℝ (Fin N))},
      MapsTo (· + h) (A ×ˢ I) (A ×ˢ J) := fun hIJ A X hX =>
    ⟨by simpa [hh] using hX.1, by simpa [hh] using hIJ _ hX.2⟩
  have hI1 : ∀ t ∈ Icc (0 : ℝ) 1, t + 1 ∈ Icc (0 : ℝ) 2 := fun t ht =>
    ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hI2 : ∀ t ∈ Ioc (0 : ℝ) 1, t + 1 ∈ Ioc (0 : ℝ) 2 := fun t ht =>
    ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hsub1 : closure Ω ×ˢ Icc (0 : ℝ) 1 ⊆ closure Ω ×ˢ Icc 0 2 :=
    prod_mono subset_rfl (Icc_subset_Icc_right (by norm_num))
  have hsub2 : closure Ω ×ˢ Ioc (0 : ℝ) 1 ⊆ closure Ω ×ˢ Icc 0 2 :=
    prod_mono subset_rfl (Ioc_subset_Icc_self.trans (Icc_subset_Icc_right (by norm_num)))
  refine isEvolSol_of_strong hq ((hc.comp (continuous_id.add continuous_const).continuousOn
    (hmapsI hI1)).sub (hc.mono hsub1)) hdiff ?_ (Du := fun X => Du (X + h) - Du X)
    ((hDc.comp (continuous_id.add continuous_const).continuousOn
      (fun X hX => prod_mono subset_rfl Ioc_subset_Icc_self (hmapsI hI2 hX))).sub
      (hDc.mono hsub2)) (fun X hX => ?_)
    (fun X hX => ?_)
  · filter_upwards [ae_restrict_mem hQm] with X hX
    rw [hF X hX, sub_self]
  · have hXh : X + h ∈ Ω ×ˢ Ioc 0 2 := hmapsI hI2 hX
    have h1 := hDd (X + h) hXh
    have e : (X + h).1 = X.1 := by simp [hh]
    have e2 : (X + h).2 = X.2 + 1 := by simp [hh]
    rw [e, e2] at h1
    have h1' : HasFDerivAt (fun y => u ((y, X.2) + h)) (Du (X + h)) X.1 := by
      refine h1.congr_of_eventuallyEq (Eventually.of_forall fun y => ?_)
      simp [hh]
    have h2 := hDd X ⟨hX.1, hX.2.1, hX.2.2.trans (by norm_num)⟩
    exact h1'.sub h2
  · have hXh : X + h ∈ frontier Ω ×ˢ Ioc 0 2 := hmapsI hI2 hX
    have h1 := hB (X + h) hXh
    have h2 := hB X ⟨hX.1, hX.2.1, hX.2.2.trans (by norm_num)⟩
    obtain ⟨hp1, hp2⟩ := hpb X ⟨hX.1, mem_univ _⟩
    rw [hp1, hp2] at h1
    simp only [sub_apply]
    linear_combination h1 - h2

variable {hN : 0 < N} {α : ℝ≥0} {κ K δ θ : ℝ}
  {aK : ℝ × (Fin N → ℝ) → Matrix (Fin N) (Fin N) ℝ} {bK : Fin N → ℝ × (Fin N → ℝ) → ℝ}
  {cK : ℝ × (Fin N → ℝ) → ℝ} {β : Fin N → ℝ × (Fin N → ℝ) → ℝ} {γ : ℝ × (Fin N → ℝ) → ℝ}
  {q lam Λ k : ℝ} [CompactSpace (closure Ω)]

/-- **The periodic solution with a source** (see the module docstring). For a real measurable
`f ∈ L_q(Ω × (0, 1])`: the lift solution `V` (initial value `u₀ = (I − Φ)⁻¹ Re W(·, 1)`) and the
zero-initial solution `W` with the periodic source `perSrc f`, both on `(0, 2)` in Krylov form
with continuous representatives, the estimate of `W` (constant `Na` independent of `f`), the sup
bound `|Re V| ≤ (1 − e^{−μ})⁻¹ sup |Re W(·, 1)|`, the strong form and the gradient of `Re W`, and
the periodicity of `Re (V + W)`. -/
theorem exists_periodic_source_sol
    (S : EvolSetting hN Ω α κ K δ θ aK bK cK β γ q 1 lam Λ k a b p c p0)
    (S₂ : EvolSetting hN Ω α κ K δ θ aK bK cK β γ q 2 lam Λ k a b p c p0)
    (hβper : ∀ i (s : ℝ) (y : Fin N → ℝ), β i (s + 1, y) = β i (s, y))
    (hγper : ∀ (s : ℝ) (y : Fin N → ℝ), γ (s + 1, y) = γ (s, y))
    (hco : ∀ X ∈ Ω ×ˢ (univ : Set ℝ), a (X + tshift N) = a X ∧ b (X + tshift N) = b X ∧
      c (X + tshift N) = c X)
    (hpb : ∀ X ∈ frontier Ω ×ˢ (univ : Set ℝ), p (X + tshift N) = p X ∧
      p0 (X + tshift N) = p0 X)
    {μ : ℝ} (hμ : 0 < μ) (hcμ : ∀ X ∈ Ω ×ˢ (univ : Set ℝ), c X ≤ -μ) :
    ∃ Na : ℝ≥0, ∀ f : EuclideanSpace ℝ (Fin N) × ℝ → ℝ, Measurable f →
      MemLp f (ENNReal.ofReal q) (volume.restrict (Ω ×ˢ Ioc 0 1)) →
      ∃ (v vt : ℝ × (Fin N → ℝ) → ℂ) (vx : Fin N → ℝ × (Fin N → ℝ) → ℂ)
        (vxx : Fin N → Fin N → ℝ × (Fin N → ℝ) → ℂ) (gV : ℝ × (Fin N → ℝ) → ℂ)
        (UV : EuclideanSpace ℝ (Fin N) × ℝ → ℂ)
        (w wt : ℝ × (Fin N → ℝ) → ℂ) (wx : Fin N → ℝ × (Fin N → ℝ) → ℂ)
        (wxx : Fin N → Fin N → ℝ × (Fin N → ℝ) → ℂ) (W : EuclideanSpace ℝ (Fin N) × ℝ → ℂ),
        IsW12pSobolev (ENNReal.ofReal q) (parabolicCyl Ω (0 : ℝ) ∩ {z | z.1 < 2}) v vt vx vxx ∧
        (∀ᵐ z ∂(volume.restrict (parabolicCyl Ω (0 : ℝ) ∩ {z | z.1 < 2})),
          vt z = ∑ i, ∑ j, (aK z i j : ℂ) * vxx i j z + ∑ i, (bK i z : ℂ) * vx i z +
            (cK z : ℂ) * v z + 0) ∧
        IsW01pZero (ENNReal.ofReal q) (parabolicCyl Ω (0 : ℝ) ∩ {z | z.1 < 2})
          (fun z => ∑ i, (β i z : ℂ) * vx i z + (γ z : ℂ) * v z - gV z) ∧
        (∀ z : ℝ × (Fin N → ℝ), 2 / 4 < z.1 → gV z = 0) ∧
        ContinuousOn UV (closure Ω ×ˢ Icc 0 2) ∧
        UV =ᵐ[volume.restrict (Ω ×ˢ Ioc 0 2)] v ∘ toTimeFirst ∧
        (∀ X ∈ closure Ω ×ˢ Icc 0 2, (UV X).im = 0) ∧
        IsEvolSol Ω a b p c p0 0 2 (fun X => (UV X).re) ∧
        IsW12pZeroInitial (ENNReal.ofReal q) Ω 2 w wt wx wxx ∧
        (∀ᵐ z ∂(volume.restrict (parabolicCyl Ω (0 : ℝ) ∩ {z | z.1 < 2})),
          wt z = ∑ i, ∑ j, (aK z i j : ℂ) * wxx i j z + ∑ i, (bK i z : ℂ) * wx i z +
            (cK z : ℂ) * w z + perSrc f z) ∧
        IsW01pZero (ENNReal.ofReal q) (parabolicCyl Ω (0 : ℝ) ∩ {z | z.1 < 2})
          (fun z => ∑ i, (β i z : ℂ) * wx i z + (γ z : ℂ) * w z - (fun _ => (0 : ℂ)) z) ∧
        ContinuousOn W (closure Ω ×ˢ Icc 0 2) ∧
        W =ᵐ[volume.restrict (Ω ×ˢ Ioc 0 2)] w ∘ toTimeFirst ∧
        (∀ x ∈ closure Ω, W (x, 0) = 0) ∧
        (∀ X ∈ closure Ω ×ˢ Icc 0 2, (W X).im = 0) ∧
        LamLou.IsParabolicStrongSolution q (Ω ×ˢ Ioc 0 2) a b c (perExt f)
          (fun X => (W X).re) ∧
        (∃ Du : EuclideanSpace ℝ (Fin N) × ℝ → EuclideanSpace ℝ (Fin N) →L[ℝ] ℝ,
          ContinuousOn Du (closure Ω ×ˢ Icc 0 2) ∧
          (∀ X ∈ Ω ×ˢ Ioc 0 2, HasFDerivAt (fun y => (W (y, X.2)).re) (Du X) X.1) ∧
          ∀ X ∈ frontier Ω ×ˢ Ioc 0 2, Du X (p X) + p0 X * (W X).re = 0) ∧
        eLpNorm wt (ENNReal.ofReal q)
            (volume.restrict (parabolicCyl Ω (0 : ℝ) ∩ {z | z.1 < 2})) +
          eLpNorm (hessNorm wxx) (ENNReal.ofReal q)
            (volume.restrict (parabolicCyl Ω (0 : ℝ) ∩ {z | z.1 < 2})) +
          eLpNorm (gradNorm wx) (ENNReal.ofReal q)
            (volume.restrict (parabolicCyl Ω (0 : ℝ) ∩ {z | z.1 < 2})) +
          eLpNorm w (ENNReal.ofReal q)
            (volume.restrict (parabolicCyl Ω (0 : ℝ) ∩ {z | z.1 < 2})) ≤
          Na * eLpNorm (perSrc f) (ENNReal.ofReal q)
            (volume.restrict (parabolicCyl Ω (0 : ℝ) ∩ {z | z.1 < 2})) ∧
        (∀ M : ℝ, 0 ≤ M → (∀ x ∈ closure Ω, |(W (x, 1)).re| ≤ M) →
          ∀ X ∈ closure Ω ×ˢ Icc 0 2, |(UV X).re| ≤ (1 - Real.exp (-μ))⁻¹ * M) ∧
        ∀ x ∈ closure Ω, ∀ t ∈ Icc (0 : ℝ) 1,
          (UV (x, t + 1)).re + (W (x, t + 1)).re = (UV (x, t)).re + (W (x, t)).re := by
  have S₂' : EvolSetting hN Ω α κ K δ θ aK bK cK β γ q (2 * 1) lam Λ k a b p c p0 := by
    rw [mul_one]; exact S₂
  have e21 : (2 : ℝ) * 1 = 2 := mul_one 2
  have hq1 : 1 ≤ ENNReal.ofReal q := ENNReal.one_le_ofReal.2 (by
    linarith [S.hq, (Nat.cast_nonneg N : (0 : ℝ) ≤ N)])
  obtain ⟨Na, hZ⟩ := exists_zeroInitial_source S₂
  refine ⟨Na, fun f hf hfq => ?_⟩
  obtain ⟨w, wt, wx, wxx, W, hzi, hpdeW, hbcW, hWc, hWae, hW0, hWim, hstrW,
    ⟨DuW, hDuWc, hDdW, hBW⟩, ⟨G, hGc, hG0, hGae⟩, hest⟩ :=
    hZ (perSrc f) (memLp_perSrc S.hΩ hq1 hf hfq) (perSrc_im f)
  -- the time-1 value of `W`
  have h1mem : ∀ x : closure Ω, ((x : EuclideanSpace ℝ (Fin N)), (1 : ℝ)) ∈
      closure Ω ×ˢ Icc (0 : ℝ) 2 := fun x => ⟨x.2, by norm_num, by norm_num⟩
  set y : C(closure Ω, ℝ) := ⟨fun x => (W ((x : EuclideanSpace ℝ (Fin N)), 1)).re,
    (Complex.continuous_re.comp_continuousOn hWc).comp_continuous
      (continuous_subtype_val.prodMk continuous_const) h1mem⟩ with hy
  have hyW : ∀ x : closure Ω, W ((x : EuclideanSpace ℝ (Fin N)), 1) = y x := fun x =>
    Complex.ext rfl (by rw [hWim _ (h1mem x)]; simp)
  have hy_mem : y ∈ liftSet Ω β γ q 1 :=
    mem_liftSet_of_shift (u := w) (ut := wt) (ux := wx) (uxx := wxx) (U := W) (G := G) S.hΩ
      one_pos hβper hγper (by rw [e21]; exact hzi.1) (by rw [e21]; exact hWc)
      (by rw [e21]; exact hWae) (by rw [e21]; exact hGc) (by rw [e21]; exact hG0)
      (by rw [e21]; exact hGae) hyW
  -- the periodicity equation `u₀ − Φ u₀ = y` in `closure (liftSet …)`
  have : CompleteSpace (absSpace (liftSet Ω β γ q 1)) :=
    (Submodule.isClosed_topologicalClosure _).completeSpace_coe
  have hΦ := norm_periodOpX_le_decay S S₂' hβper hγper hμ.le hcμ
  have hr : Real.exp (-μ * 1) < 1 := Real.exp_lt_one_iff.2 (by linarith)
  obtain ⟨u₀', hsub, hnorm⟩ := exists_sub_eq_of_norm_lt_one hΦ hr
    (absIncl _ ⟨y, hy_mem⟩)
  have h1 := congrArg (fun z : absSpace (liftSet Ω β γ q 1) => (z : C(closure Ω, ℝ))) hsub
  simp only [Submodule.coe_sub] at h1
  have hu₀eq : (u₀' : C(closure Ω, ℝ)) = y + periodOp S u₀' := sub_eq_iff_eq_add.1 h1
  have hu₀mem : (u₀' : C(closure Ω, ℝ)) ∈ liftSet Ω β γ q 1 := by
    rw [hu₀eq]; exact add_mem hy_mem (Ch02Eig.periodOp_mem_liftSet S S₂' hβper hγper u₀')
  have hu₀₂ : (u₀' : C(closure Ω, ℝ)) ∈ liftSet Ω β γ q 2 :=
    liftSet_mono S.hΩ one_pos (by norm_num) hu₀mem
  obtain ⟨v, vt, vx, vxx, gV, UV, hv, hpdeV, hbcV, hgV, hUVc, hUVae, hsolV, h0V, hUVim, -⟩ :=
    S₂.lift_solution hu₀₂
  -- `Φ u₀` is the time-1 value of `V`
  have hu₀abs : u₀' = absIncl _ ⟨(u₀' : C(closure Ω, ℝ)), hu₀mem⟩ := rfl
  have hΦV : ∀ x : closure Ω, periodOp S u₀' x = (UV ((x : EuclideanSpace ℝ (Fin N)), 1)).re :=
    fun x => by
      rw [hu₀abs, periodOp_coe]
      exact liftOp_apply S _ (hsolV.mono_right (by norm_num)) (fun x => h0V x) x
  -- periodicity of `Re (V + W)`
  have hV1 : IsEvolSol Ω a b p c p0 0 1 (fun X => (UV (X + tshift N)).re) :=
    Ch02Eig.IsEvolSol.shift (τ := 1) (T' := 1) hco hpb
      (by rw [one_add_one_eq_two]; exact hsolV.mono_left zero_le_one)
  have hW1 : IsEvolSol Ω a b p c p0 0 1 (fun X => (W (X + tshift N)).re - (W X).re) :=
    isEvolSol_shift_sub S.hΩb S.hΩ (by linarith [S.hq]) hco hpb (F := perExt f)
      (fun X _ => by
        rw [show X + tshift N = (X.1, X.2 + 1) by ext <;> simp, perExt_add_one])
      (Complex.continuous_re.comp_continuousOn hWc) hstrW hDuWc hDdW hBW
  have hD := (hV1.sub (hsolV.mono_right (by norm_num))).add hW1
  have hz := IsEvolSol.eqOn S.evol hD IsEvolSol.zero (fun x hx => by
    have e0 : (x, (0 : ℝ)) + tshift N = (x, 1) := by ext <;> simp
    simp only [e0]
    have := congrArg (fun g : C(closure Ω, ℝ) => g ⟨x, hx⟩) hu₀eq
    simp only [ContinuousMap.add_apply] at this
    have hW0' : (W (x, 0)).re = 0 := by rw [hW0 x hx]; simp
    have hV0' : (UV (x, 0)).re = (u₀' : C(closure Ω, ℝ)) ⟨x, hx⟩ := h0V ⟨x, hx⟩
    have hV1' : (UV (x, 1)).re = periodOp S u₀' ⟨x, hx⟩ := (hΦV ⟨x, hx⟩).symm
    have hy1 : (W (x, 1)).re = y ⟨x, hx⟩ := rfl
    linarith)
  refine ⟨v, vt, vx, vxx, gV, UV, w, wt, wx, wxx, W, hv, hpdeV, hbcV, hgV, hUVc, hUVae, hUVim,
    hsolV, hzi, hpdeW, hbcW, hWc, hWae, hW0, hWim, hstrW, ⟨DuW, hDuWc, hDdW, hBW⟩, hest, ?_, ?_⟩
  · -- the sup bound
    intro M hM hWM X hX
    have hyM : ‖y‖ ≤ M := (ContinuousMap.norm_le _ hM).2 fun x => by
      rw [Real.norm_eq_abs]; exact hWM x x.2
    have hu₀M : ‖(u₀' : C(closure Ω, ℝ))‖ ≤ (1 - Real.exp (-μ))⁻¹ * M := by
      have h2 : ‖u₀'‖ ≤ (1 - Real.exp (-μ * 1))⁻¹ * ‖y‖ := hnorm
      rw [mul_one] at h2
      exact h2.trans (mul_le_mul_of_nonneg_left hyM (inv_nonneg.2 (by
        rw [mul_one] at hr; linarith)))
    have hdec := abs_le_decay S₂.evol hμ.le hcμ hsolV (norm_nonneg _) (fun x hx => by
      rw [h0V ⟨x, hx⟩, ← Real.norm_eq_abs]
      exact (u₀' : C(closure Ω, ℝ)).norm_coe_le_norm ⟨x, hx⟩) X.1 hX.1 X.2 hX.2
    have hexp : Real.exp (-μ * (X.2 - 0)) ≤ 1 :=
      Real.exp_le_one_iff.2 (by nlinarith [hX.2.1])
    calc |(UV X).re| ≤ Real.exp (-μ * (X.2 - 0)) * ‖(u₀' : C(closure Ω, ℝ))‖ := hdec
      _ ≤ 1 * ‖(u₀' : C(closure Ω, ℝ))‖ := mul_le_mul_of_nonneg_right hexp (norm_nonneg _)
      _ ≤ _ := by rw [one_mul]; exact hu₀M
  · intro x hx t ht
    have := hz x hx t ht
    have e : (x, t) + tshift N = (x, t + 1) := by ext <;> simp
    simp only [e] at this
    linarith

end ReactionDiffusionLib.LamLou.Internal.Ch02Param
