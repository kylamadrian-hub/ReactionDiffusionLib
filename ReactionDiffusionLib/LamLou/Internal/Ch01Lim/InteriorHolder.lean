/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.LamLou.Internal.Ch01Lim.InteriorIteration
public import ReactionDiffusionLib.ParabolicEmbedding.SobolevEmbeddingBounded
public import ReactionDiffusionLib.LamLou.Ch01.IsParabolicClassicalSubsolution
public import ReactionDiffusionLib.LamLou.Ch01.IsParabolicClassicalSupersolution
import ReactionDiffusionLib.LamLou.Internal.Ch01Cmp.Sattinger
import ReactionDiffusionLib.ParabolicOblique.Internal.IVP.TimeReversal

/-!
# Uniform interior `C^{1+α}` bounds of the spatial gradient

Let `u ∈ C^{2,1}(Ω × (s₀, ∞))` (Lam–Lou, Definition 1.1.1) with `|u| ≤ M` and
`|u_t + Lu| ≤ M_F` there (Lam–Lou, (1.1), time-independent coefficients, the setting
`IsObliqueEllipticSetting` of Chapter 1). Then for every compact `K ⊆ Ω` there are `C` and
`α ∈ (0, 1]` with `‖Du(·, s)‖ ≤ C` and `‖Du(x, s) − Du(y, s)‖ ≤ C ‖x − y‖^α` on `K`, for all
`s ≥ s₀ + 2` (`exists_interior_gradient_holder`). This is the interior estimate used in the
proof of Lam–Lou, Corollary 1.2.4 (convergence of `Du(·, s)` as `s → ∞`).

Route: cut-offs and the parabolic `W^{1,2}_p` estimate (`InteriorIteration`), then the sealed
parabolic Sobolev embedding `ParabolicEmbedding.parabolic_sobolev_embedding` with `p = N + 3`
(`2 − (N + 2)/p = 1 + 1/(N + 3)`), applied on `Ω × (0, 4]` to the time translate
`w(x, t) = u(x, t + s − 2)`.

## Main statements

* `exists_interior_holder_window`
* `exists_interior_gradient_holder`
* `isC21On_of_forall_classicalSub`, `parabolicOp_eq_of_forall_classical` (from the hypotheses
  of Corollary 1.2.4)

## References

* K.-Y. Lam, Y. Lou, *Introduction to Reaction-Diffusion Equations*, Springer 2022, Definition
  1.1.1, (1.1), Corollary 1.2.4, pp. 3–11.
-/

public section

namespace ReactionDiffusionLib.LamLou.Internal.Ch01Lim

open Filter Set Topology MeasureTheory Metric ReactionDiffusionLib.ParabolicOblique
open ReactionDiffusionLib.ParabolicEmbedding
open ReactionDiffusionLib.LamLou.Internal.Ch01Gen
open ReactionDiffusionLib.LamLou.Internal.PrincipalEigen
open scoped ENNReal NNReal

variable {N : ℕ}

set_option hygiene false in
local notation "E" => EuclideanSpace ℝ (Fin N)

variable {Ω : Set E} {a : E → Matrix (Fin N) (Fin N) ℝ} {b p : E → E} {c p0 : E → ℝ}

section Transfer

theorem support_kL_subset {g : E × ℝ → ℝ} (hg : ∀ X, g X ≠ 0 → X.1 ∈ Ω) :
    Function.support (kL g) ⊆ parabolicCyl Ω ⊥ := fun z hz =>
  IVP.mem_parabolicCyl_bot.2 (hg (WithLp.toLp 2 z.2, -z.1) fun h => hz (by simp [kL, h]))

/-- `L_p` norms on subsets of `ℝ^N × ℝ` are bounded by the norms of the lift. -/
theorem eLpNorm_restrict_le_kL {g : E × ℝ → ℝ} (hgc : Continuous g)
    (hg : ∀ X, g X ≠ 0 → X.1 ∈ Ω) (T : Set (E × ℝ)) (q : ℝ≥0∞) :
    eLpNorm (fun X => (g X : ℂ)) q (volume.restrict T) ≤
      eLpNorm (kL g) q (volume.restrict (parabolicCyl Ω ⊥)) :=
  calc eLpNorm (fun X => (g X : ℂ)) q (volume.restrict T)
      ≤ eLpNorm (fun X => (g X : ℂ)) q volume := eLpNorm_mono_measure _ Measure.restrict_le_self
    _ = eLpNorm (kL g) q volume := (eLpNorm_kL g q).symm
    _ = _ := (eLpNorm_restrict_eq_of_support_subset (continuous_kL hgc).aestronglyMeasurable
      (support_kL_subset hg)).symm

theorem norm_le_hessNorm {X : Type*} (uxx : Fin N → Fin N → X → ℂ) (i j : Fin N) (z : X) :
    ‖uxx i j z‖ ≤ Krylov.hessNorm uxx z := by
  rw [Krylov.hessNorm, ← Real.sqrt_sq (norm_nonneg (uxx i j z))]
  refine Real.sqrt_le_sqrt ((Finset.single_le_sum (f := fun j => ‖uxx i j z‖ ^ 2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ j)).trans ?_)
  exact Finset.single_le_sum (f := fun i => ∑ j, ‖uxx i j z‖ ^ 2)
    (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ i)

/-- A bound of Chen's `W^{2,1}_p` norm by bounds of its components. -/
theorem w21Norm_le {X : Type*} [MeasurableSpace X] (μ : Measure X) {pr : ℝ} (hp : 0 < pr)
    {u ut : X → ℂ} {ux : Fin N → X → ℂ} {uxx : Fin N → Fin N → X → ℂ} {B : ℝ≥0∞}
    (hu : eLpNorm u (ENNReal.ofReal pr) μ ≤ B) (hut : eLpNorm ut (ENNReal.ofReal pr) μ ≤ B)
    (hux : ∀ i, eLpNorm (ux i) (ENNReal.ofReal pr) μ ≤ B)
    (huxx : ∀ i j, eLpNorm (uxx i j) (ENNReal.ofReal pr) μ ≤ B) :
    w21Norm μ pr u ut ux uxx ≤ ((2 + N + N * N : ℝ≥0∞) * B ^ pr) ^ (1 / pr) := by
  unfold w21Norm
  refine ENNReal.rpow_le_rpow ?_ (by positivity)
  have h1 : ∀ x : ℝ≥0∞, x ≤ B → x ^ pr ≤ B ^ pr := fun x hx => ENNReal.rpow_le_rpow hx hp.le
  calc eLpNorm u (ENNReal.ofReal pr) μ ^ pr + ∑ i, eLpNorm (ux i) (ENNReal.ofReal pr) μ ^ pr +
        ∑ i, ∑ j ∈ Finset.univ.filter (fun j => i ≤ j),
          eLpNorm (uxx i j) (ENNReal.ofReal pr) μ ^ pr + eLpNorm ut (ENNReal.ofReal pr) μ ^ pr
      ≤ B ^ pr + ∑ _i : Fin N, B ^ pr + ∑ _i : Fin N, ∑ _j : Fin N, B ^ pr + B ^ pr :=
        add_le_add (add_le_add (add_le_add (h1 _ hu) (Finset.sum_le_sum fun i _ => h1 _ (hux i)))
          (Finset.sum_le_sum fun i _ => (Finset.sum_le_sum fun j _ => h1 _ (huxx i j)).trans
            (Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)))) (h1 _ hut)
    _ = (2 + N + N * N : ℝ≥0∞) * B ^ pr := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring

theorem norm_clm_le_sum (L : E →L[ℝ] ℝ) : ‖L‖ ≤ ∑ i, |L (EuclideanSpace.single i 1)| := by
  refine L.opNorm_le_bound (Finset.sum_nonneg fun i _ => abs_nonneg _) fun v => ?_
  rw [clm_apply_eq_sum L v, Real.norm_eq_abs]
  calc |∑ i, v i * L (EuclideanSpace.single i 1)|
      ≤ ∑ i, |v i * L (EuclideanSpace.single i 1)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, ‖v‖ * |L (EuclideanSpace.single i 1)| := Finset.sum_le_sum fun i _ => by
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_right (abs_apply_le_norm v i) (abs_nonneg _)
    _ = (∑ i, |L (EuclideanSpace.single i 1)|) * ‖v‖ := by rw [← Finset.mul_sum, mul_comm]

end Transfer

section Exponent

theorem embedding_exponent_gt_one : 1 < 2 - ((N : ℝ) + 2) / ((N : ℝ) + 3) := by
  have h : ((N : ℝ) + 2) / ((N : ℝ) + 3) < 1 := (div_lt_one (by positivity)).2 (by linarith)
  linarith

theorem embedding_exponent_ne_int (k : ℤ) : 2 - ((N : ℝ) + 2) / ((N : ℝ) + 3) ≠ k := by
  intro hk
  have h0 : 0 < ((N : ℝ) + 2) / ((N : ℝ) + 3) := by positivity
  have h1 := embedding_exponent_gt_one (N := N)
  rw [hk] at h1
  have h2 : (k : ℝ) < 2 := by rw [← hk]; linarith
  have h3 : (1 : ℤ) < k := by exact_mod_cast h1
  have h4 : k < 2 := by exact_mod_cast h2
  omega

theorem holder_exponent_pos : 0 < 1 - ((N : ℝ) + 2) / ((N : ℝ) + 3) := by
  have := embedding_exponent_gt_one (N := N)
  linarith

theorem holder_exponent_le_one : 1 - ((N : ℝ) + 2) / ((N : ℝ) + 3) ≤ 1 := by
  have : 0 ≤ ((N : ℝ) + 2) / ((N : ℝ) + 3) := by positivity
  linarith

end Exponent

/-- **Interior `C^{1+α}` bound in a fixed time window**, uniform in the solution `w` and in the
centre `x₀` of the ball. -/
theorem exists_interior_holder_window (hset : IsObliqueEllipticSetting Ω a b c p p0)
    (hN : 0 < N) (hp_C1 : ∃ P : E → E, ContDiff ℝ 1 P ∧ EqOn p P (frontier Ω))
    {K : Set E} (hK : IsCompact K) (hKΩ : K ⊆ Ω) {R₀ : ℝ} (hR₀ : 0 < R₀) (hR₀1 : R₀ ≤ 1)
    {M MF : ℝ} (hM0 : 0 ≤ M) (hMF0 : 0 ≤ MF) :
    ∃ C : ℝ, ∀ (w : E × ℝ → ℝ) (x₀ : E), closedBall x₀ R₀ ⊆ K →
      IsC21On (Ω ×ˢ Ioo (0 : ℝ) 4) w → (∀ X ∈ Ω ×ˢ Ioo (0 : ℝ) 4, |w X| ≤ M) →
      (∀ X ∈ Ω ×ˢ Ioo (0 : ℝ) 4,
        |parabolicOp (fun X => a X.1) (fun X => b X.1) (fun X => c X.1) w X| ≤ MF) →
      ∀ x ∈ ball x₀ (R₀ / 4), ∀ y ∈ ball x₀ (R₀ / 4),
        ‖fderiv ℝ (fun z => w (z, 2)) x‖ ≤ C ∧
        ‖fderiv ℝ (fun z => w (z, 2)) x - fderiv ℝ (fun z => w (z, 2)) y‖ ≤
          C * ‖x - y‖ ^ (1 - ((N : ℝ) + 2) / ((N : ℝ) + 3)) := by
  have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have hpr0 : (0 : ℝ) < N + 3 := by linarith
  have hq : 1 < ENNReal.ofReal ((N : ℝ) + 3) := by
    rw [← ENNReal.ofReal_one]
    exact (ENNReal.ofReal_lt_ofReal_iff hpr0).2 (by linarith)
  have hq' : ENNReal.ofReal ((N : ℝ) + 3) < ∞ := ENNReal.ofReal_lt_top
  obtain ⟨CW, hCW⟩ := exists_W12_bound hset hN hp_C1 hK hKΩ hq hq' hR₀ hR₀1 hM0 hMF0
  have hm1 := embedding_exponent_gt_one (N := N)
  obtain ⟨Ce, hCe⟩ := parabolic_sobolev_embedding hN (setting_isC2Domain hset hN)
    (p := (N : ℝ) + 3) (by linarith) (by linarith) embedding_exponent_ne_int
    (T₀ := 4) (by norm_num)
  set q : ℝ≥0∞ := ENNReal.ofReal ((N : ℝ) + 3) with hqdef
  set W : ℝ≥0∞ := ((2 + N + N * N : ℝ≥0∞) * ENNReal.ofReal CW ^ ((N : ℝ) + 3)) ^
    (1 / ((N : ℝ) + 3)) with hW
  have hWt : W ≠ ∞ := ENNReal.rpow_ne_top_of_nonneg (by positivity)
    (ENNReal.mul_ne_top (by simp [ENNReal.mul_eq_top])
      (ENNReal.rpow_ne_top_of_nonneg hpr0.le ENNReal.ofReal_ne_top))
  set Bh : ℝ≥0∞ := (Ce : ℝ≥0∞) * W with hBh
  have hBht : Bh ≠ ∞ := ENNReal.mul_ne_top ENNReal.coe_ne_top hWt
  set α : ℝ := 1 - ((N : ℝ) + 2) / ((N : ℝ) + 3) with hα
  have hα0 : 0 < α := holder_exponent_pos
  refine ⟨N * Bh.toReal, fun w x₀ hball hw hM hMF x hx y hy => ?_⟩
  obtain ⟨h1, h2, h3, h4⟩ := hCW w x₀ hball hw hM hMF
  have hΩo : IsOpen Ω := setting_isOpen hset
  have hρ0 : (0 : ℝ) ≤ R₀ / 4 := by positivity
  have hρR : R₀ / 4 < R₀ / 2 := by linarith
  have hwin : stCyl x₀ (R₀ / 2) ⊆ Ω ×ˢ Ioo (0 : ℝ) 4 :=
    stCyl_subset_window (by linarith) hR₀1 hball hKΩ
  set v := cutV x₀ (R₀ / 4) (R₀ / 2) w with hv
  have hvC := isC21On_cutV (x₀ := x₀) hw hρ0 hρR hwin
  have hvc : HasCompactSupport v := hasCompactSupport_cutV hρ0 hρR
  have hsupp : ∀ X, X ∈ tsupport v → X.1 ∈ Ω := fun X hX =>
    (hwin (tsupport_cutV_subset_stCyl hρ0 hρR hX)).1
  have hsv : ∀ X, v X ≠ 0 → X.1 ∈ Ω := fun X h => hsupp X (subset_tsupport _ h)
  have hsT : ∀ X, cT v X ≠ 0 → X.1 ∈ Ω := fun X h =>
    hsupp X (by by_contra h'; exact h (cT_eq_zero_of_notMem h'))
  have hsX : ∀ i X, cX v i X ≠ 0 → X.1 ∈ Ω := fun i X h =>
    hsupp X (by by_contra h'; exact h (cX_eq_zero_of_notMem h' i))
  have hsXX : ∀ i j X, cXX v i j X ≠ 0 → X.1 ∈ Ω := fun i j X h =>
    hsupp X (by by_contra h'; exact h (cXX_eq_zero_of_notMem h' i j))
  set μQ := volume.restrict (parabolicCyl Ω ⊥) with hμQ
  set Q := Ω ×ˢ Ioc (0 : ℝ) 4 with hQ
  -- the components of Chen's norm
  have hu : eLpNorm (fun X => (v X : ℂ)) q (volume.restrict Q) ≤ ENNReal.ofReal CW :=
    (eLpNorm_restrict_le_kL (IsC21On.contDiff_of_univ hvC).continuous hsv Q q).trans h4
  have hut : eLpNorm (fun X => (c21T v X : ℂ)) q (volume.restrict Q) ≤ ENNReal.ofReal CW := by
    rw [← cT_eq_c21T hvC]
    refine (eLpNorm_restrict_le_kL (continuous_cT hvC) hsT Q q).trans
      (le_trans (le_of_eq ?_) h1)
    have e : kL (fun X => -cT v X) = -kL (cT v) := by funext z; simp [kL]
    rw [e, eLpNorm_neg]
  have hux : ∀ i, eLpNorm (fun X => (c21X v i X : ℂ)) q (volume.restrict Q) ≤
      ENNReal.ofReal CW := fun i => by
    rw [← cX_eq_c21X hvC i]
    refine (eLpNorm_restrict_le_kL (continuous_cX hvC i) (hsX i) Q q).trans (le_trans ?_ h3)
    refine eLpNorm_mono_real (continuous_kL (continuous_cX hvC i)).aestronglyMeasurable
      fun z => ?_
    rw [norm_kL, gradNorm_kL]
    exact abs_cX_le_gN v i _
  have huxx : ∀ i j, eLpNorm (fun X => (c21XX v i j X : ℂ)) q (volume.restrict Q) ≤
      ENNReal.ofReal CW := fun i j => by
    rw [← cXX_eq_c21XX hvC i j]
    refine (eLpNorm_restrict_le_kL (continuous_cXX hvC i j) (hsXX i j) Q q).trans
      (le_trans ?_ h2)
    exact eLpNorm_mono_real (continuous_kL (continuous_cXX hvC i j)).aestronglyMeasurable
      fun z => norm_le_hessNorm (fun i j => kL (cXX v i j)) i j z
  have hw21 := w21Norm_le (volume.restrict Q) hpr0 hu hut hux huxx
  -- the embedding
  have hW21 := isW21pSobolev_of_isC21On hvC hvc (subset_univ _) ((N : ℝ) + 3) Q
  obtain ⟨U, hUc, hUae, -, hG⟩ := hCe 4 le_rfl _ _ _ _ hW21
  obtain ⟨G, hGd, hGb⟩ := hG hm1
  have hhol : holderNormOnePlus α Ω (Ioc 0 4) (Icc 0 4) U G ≤ Bh :=
    hGb.trans (mul_le_mul_right hw21 _)
  have hsup : ∀ i, supNormOn (Ω ×ˢ Ioc (0 : ℝ) 4) (G i) ≤ Bh := fun i =>
    le_trans (le_trans (Finset.single_le_sum (f := fun i => supNormOn (Ω ×ˢ Ioc (0 : ℝ) 4) (G i))
      (fun _ _ => zero_le) (Finset.mem_univ i)) (le_add_self.trans
        (le_self_add.trans le_self_add))) hhol
  have hhs : ∀ i, holderSeminormOn α (Ω ×ˢ Ioc (0 : ℝ) 4) (G i) ≤ Bh := fun i =>
    le_trans (le_trans (Finset.single_le_sum
      (f := fun i => holderSeminormOn α (Ω ×ˢ Ioc (0 : ℝ) 4) (G i))
      (fun _ _ => zero_le) (Finset.mem_univ i)) (le_add_self.trans le_self_add)) hhol
  -- identification of `G` with the classical derivative
  set O := Ω ×ˢ Ioo (0 : ℝ) 4 with hO
  have hOo : IsOpen O := hΩo.prod isOpen_Ioo
  have hOQ : O ⊆ Q := prod_mono subset_rfl Ioo_subset_Ioc_self
  have heq : EqOn U (fun X => (v X : ℂ)) O :=
    Measure.eqOn_open_of_ae_eq (ae_restrict_of_ae_restrict_of_subset hOQ hUae) hOo
      (hUc.mono (hOQ.trans subset_closure))
      (Complex.continuous_ofReal.comp (IsC21On.contDiff_of_univ hvC).continuous).continuousOn
  have hGid : ∀ i, ∀ X ∈ stCyl x₀ (R₀ / 4), G i X = (cX w i X : ℂ) := by
    intro i X hX
    have hXO : X ∈ O := stCyl_subset_window (by linarith) hR₀1 hball hKΩ hX
    have hl : Continuous fun s : ℝ => ((X.1 + s • EuclideanSpace.single i 1, X.2) : E × ℝ) := by
      fun_prop
    have hev : (fun s : ℝ => U (X.1 + s • EuclideanSpace.single i 1, X.2)) =ᶠ[𝓝 0]
        fun s => (v (X.1 + s • EuclideanSpace.single i 1, X.2) : ℂ) := by
      have h0 : ((X.1 + (0 : ℝ) • EuclideanSpace.single i 1, X.2) : E × ℝ) ∈ O := by
        simpa using hXO
      filter_upwards [(hl.tendsto 0).eventually (hOo.mem_nhds h0)] with s hs
      exact heq hs
    have hd := (hasDerivAt_cX hvC i X.1 X.2 0).ofReal_comp
    simp only [zero_smul, add_zero, Prod.mk.eta] at hd
    have hu' := (hd.congr_of_eventuallyEq hev).unique (hGd i X ⟨hXO.1, hXO.2.1, hXO.2.2.le⟩)
    rw [← hu', cX_cutV_eq hw hρ0 hρR hX (hwin (stCyl_mono x₀ hρR.le hX))]
  -- pointwise consequences at time `2`
  have hmem : ∀ z ∈ ball x₀ (R₀ / 4), ((z, 2) : E × ℝ) ∈ stCyl x₀ (R₀ / 4) := fun z hz =>
    ⟨hz, by linarith, by linarith⟩
  have hmemQ : ∀ z ∈ ball x₀ (R₀ / 4), ((z, 2) : E × ℝ) ∈ Ω ×ˢ Ioc (0 : ℝ) 4 := fun z hz =>
    hOQ (stCyl_subset_window (by linarith) hR₀1 hball hKΩ (hmem z hz))
  have hpt : ∀ i, ∀ z ∈ ball x₀ (R₀ / 4), |cX w i (z, 2)| ≤ Bh.toReal := fun i z hz => by
    have h := (le_iSup₂ (f := fun X (_ : X ∈ Ω ×ˢ Ioc (0 : ℝ) 4) => ‖G i X‖ₑ) (z, 2)
      (hmemQ z hz)).trans (hsup i)
    rw [hGid i _ (hmem z hz), ← ofReal_norm, Complex.norm_real, Real.norm_eq_abs] at h
    exact (ENNReal.ofReal_le_iff_le_toReal hBht).1 h
  have hdif : ∀ i, |cX w i (x, 2) - cX w i (y, 2)| ≤ Bh.toReal * ‖x - y‖ ^ α := fun i => by
    by_cases hxy : x = y
    · subst hxy; simp only [sub_self, abs_zero, norm_zero]; positivity
    have hne : ((x, 2) : E × ℝ) ≠ (y, 2) := fun h => hxy (congrArg Prod.fst h)
    have h := (le_iSup₂ (f := fun X (_ : X ∈ Ω ×ˢ Ioc (0 : ℝ) 4) => ⨆ Y ∈ Ω ×ˢ Ioc (0 : ℝ) 4,
      ⨆ (_ : X ≠ Y), ENNReal.ofReal (‖G i X - G i Y‖ / parabolicDist X Y ^ α)) (x, 2)
      (hmemQ x hx)).trans (hhs i)
    have h' := (le_iSup₂ (f := fun Y (_ : Y ∈ Ω ×ˢ Ioc (0 : ℝ) 4) => ⨆ (_ : ((x, 2) : E × ℝ) ≠ Y),
      ENNReal.ofReal (‖G i (x, 2) - G i Y‖ / parabolicDist (x, 2) Y ^ α)) (y, 2)
      (hmemQ y hy)).trans h
    have h'' := (le_iSup (fun _ : ((x, 2) : E × ℝ) ≠ (y, 2) =>
      ENNReal.ofReal (‖G i (x, 2) - G i (y, 2)‖ / parabolicDist (x, 2) (y, 2) ^ α)) hne).trans h'
    have hd : parabolicDist ((x, 2) : E × ℝ) (y, 2) = ‖x - y‖ := by
      simp [parabolicDist]
    rw [hd, hGid i _ (hmem x hx), hGid i _ (hmem y hy), ← Complex.ofReal_sub,
      Complex.norm_real, Real.norm_eq_abs] at h''
    have hpos : 0 < ‖x - y‖ ^ α := Real.rpow_pos_of_pos (norm_pos_iff.2 (sub_ne_zero.2 hxy)) α
    rw [ENNReal.ofReal_le_iff_le_toReal hBht, div_le_iff₀ hpos] at h''
    exact h''
  constructor
  · refine (norm_clm_le_sum _).trans ?_
    calc ∑ i, |fderiv ℝ (fun z => w (z, 2)) x (EuclideanSpace.single i 1)|
        ≤ ∑ _i : Fin N, Bh.toReal := Finset.sum_le_sum fun i _ => hpt i x hx
      _ = N * Bh.toReal := by simp
  · refine (norm_clm_le_sum _).trans ?_
    calc ∑ i, |(fderiv ℝ (fun z => w (z, 2)) x - fderiv ℝ (fun z => w (z, 2)) y)
          (EuclideanSpace.single i 1)|
        ≤ ∑ _i : Fin N, Bh.toReal * ‖x - y‖ ^ α := Finset.sum_le_sum fun i _ => hdif i
      _ = N * Bh.toReal * ‖x - y‖ ^ α := by simp [mul_assoc]

/-- **Uniform interior `C^{1+α}` bounds of `Du(·, s)`** on a compact `K ⊆ Ω`, for `s ≥ s₀ + 2`
(step S6 of the proof of Lam–Lou, Corollary 1.2.4). -/
theorem exists_interior_gradient_holder (hset : IsObliqueEllipticSetting Ω a b c p p0)
    (hN : 0 < N) (hp_C1 : ∃ P : E → E, ContDiff ℝ 1 P ∧ EqOn p P (frontier Ω))
    {u : E × ℝ → ℝ} {s₀ M MF : ℝ} (hu : IsC21On (Ω ×ˢ Ioi s₀) u)
    (hM : ∀ X ∈ Ω ×ˢ Ioi s₀, |u X| ≤ M)
    (hF : ∀ X ∈ Ω ×ˢ Ioi s₀,
      |parabolicOp (fun X => a X.1) (fun X => b X.1) (fun X => c X.1) u X| ≤ MF)
    {K : Set E} (hK : IsCompact K) (hKΩ : K ⊆ Ω) :
    ∃ C α : ℝ, 0 < α ∧ α ≤ 1 ∧ ∀ s : ℝ, s₀ + 2 ≤ s → ∀ x ∈ K, ∀ y ∈ K,
      ‖fderiv ℝ (fun z => u (z, s)) x‖ ≤ C ∧
      ‖fderiv ℝ (fun z => u (z, s)) x - fderiv ℝ (fun z => u (z, s)) y‖ ≤
        C * ‖x - y‖ ^ α := by
  have hΩo : IsOpen Ω := setting_isOpen hset
  obtain ⟨δ, hδ, hsub⟩ := hK.exists_cthickening_subset_open hΩo hKΩ
  have hK' : IsCompact (cthickening δ K) := hK.cthickening
  set R₀ : ℝ := min 1 δ with hR₀def
  have hR₀ : 0 < R₀ := lt_min one_pos hδ
  have hR₀1 : R₀ ≤ 1 := min_le_left _ _
  obtain ⟨C, hC⟩ := exists_interior_holder_window (a := a) (b := b) (c := c) hset hN hp_C1 hK'
    hsub hR₀ hR₀1 (le_max_right M 0) (le_max_right MF 0)
  set α : ℝ := 1 - ((N : ℝ) + 2) / ((N : ℝ) + 3) with hα
  have hα0 : 0 < α := holder_exponent_pos
  have hr0 : 0 < R₀ / 4 := by positivity
  have hrα : 0 < (R₀ / 4) ^ α := Real.rpow_pos_of_pos hr0 α
  refine ⟨|C| + 2 * |C| / (R₀ / 4) ^ α, α, hα0, holder_exponent_le_one,
    fun s hs x hx y hy => ?_⟩
  set w : E × ℝ → ℝ := fun X => u (X.1, X.2 + (s - 2)) with hwdef
  have hwin : Ω ×ˢ Ioo (0 : ℝ) 4 ⊆ {X : E × ℝ | (X.1, X.2 + (s - 2)) ∈ Ω ×ˢ Ioi s₀} :=
    fun X hX => ⟨hX.1, show s₀ < X.2 + (s - 2) by linarith [hX.2.1]⟩
  have hw : IsC21On (Ω ×ˢ Ioo (0 : ℝ) 4) w :=
    IsC21On.mono (Ch01Cmp.isC21On_shift hu (s - 2)) (hΩo.prod isOpen_Ioo) hwin
  have hwM : ∀ X ∈ Ω ×ˢ Ioo (0 : ℝ) 4, |w X| ≤ max M 0 := fun X hX =>
    (hM _ (hwin hX)).trans (le_max_left _ _)
  have hwF : ∀ X ∈ Ω ×ˢ Ioo (0 : ℝ) 4,
      |parabolicOp (fun X => a X.1) (fun X => b X.1) (fun X => c X.1) w X| ≤ max MF 0 :=
    fun X hX => by
      rw [hwdef, Ch01Cmp.parabolicOp_shift]
      exact (hF _ (hwin hX)).trans (le_max_left _ _)
  have e : (fun z : E => w (z, 2)) = fun z => u (z, s) := funext fun z => by
    change u (z, 2 + (s - 2)) = u (z, s)
    rw [show (2 : ℝ) + (s - 2) = s by ring]
  have hballx : ∀ z ∈ K, closedBall z R₀ ⊆ cthickening δ K := fun z hz =>
    (closedBall_subset_closedBall (min_le_right _ _)).trans (closedBall_subset_cthickening hz δ)
  have hDz : ∀ z ∈ K, ‖fderiv ℝ (fun z => u (z, s)) z‖ ≤ C := fun z hz => by
    have h := (hC w z (hballx z hz) hw hwM hwF z (mem_ball_self hr0) z
      (mem_ball_self hr0)).1
    rwa [e] at h
  have hC0 : 0 ≤ |C| := abs_nonneg C
  have hCC : |C| ≤ |C| + 2 * |C| / (R₀ / 4) ^ α := le_add_of_nonneg_right (by positivity)
  refine ⟨(hDz x hx).trans ((le_abs_self C).trans hCC), ?_⟩
  have hnα : 0 ≤ ‖x - y‖ ^ α := Real.rpow_nonneg (norm_nonneg _) α
  by_cases hxy : ‖x - y‖ < R₀ / 4
  · have hy' : y ∈ ball x (R₀ / 4) := by rwa [mem_ball, dist_eq_norm, norm_sub_rev]
    have h := (hC w x (hballx x hx) hw hwM hwF x (mem_ball_self hr0) y hy').2
    rw [e] at h
    exact h.trans (mul_le_mul_of_nonneg_right ((le_abs_self C).trans hCC) hnα)
  · have h1 : (R₀ / 4) ^ α ≤ ‖x - y‖ ^ α :=
      Real.rpow_le_rpow hr0.le (not_lt.1 hxy) hα0.le
    calc ‖fderiv ℝ (fun z => u (z, s)) x - fderiv ℝ (fun z => u (z, s)) y‖
        ≤ ‖fderiv ℝ (fun z => u (z, s)) x‖ + ‖fderiv ℝ (fun z => u (z, s)) y‖ :=
          norm_sub_le _ _
      _ ≤ |C| + |C| := add_le_add ((hDz x hx).trans (le_abs_self C))
          ((hDz y hy).trans (le_abs_self C))
      _ = 2 * |C| / (R₀ / 4) ^ α * (R₀ / 4) ^ α := by rw [div_mul_cancel₀ _ hrα.ne']; ring
      _ ≤ 2 * |C| / (R₀ / 4) ^ α * ‖x - y‖ ^ α := by gcongr
      _ ≤ (|C| + 2 * |C| / (R₀ / 4) ^ α) * ‖x - y‖ ^ α := by
          gcongr
          exact le_add_of_nonneg_left hC0

section Bridge

variable {a' : E × ℝ → Matrix (Fin N) (Fin N) ℝ} {b' : E × ℝ → E} {c' : E × ℝ → ℝ}
  {f' : E × ℝ → ℝ → E → ℝ} {u : E × ℝ → ℝ}

/-- A classical (sub)solution on `Ω × (0, T]` for every `T` is `C^{2,1}(Ω × (0, ∞))`. -/
theorem isC21On_of_forall_classicalSub (hΩo : IsOpen Ω)
    (h : ∀ T : ℝ, 0 < T → IsParabolicClassicalSubsolution (Ω ×ˢ Ioc 0 T) a' b' c' f' u) :
    IsC21On (Ω ×ˢ Ioi 0) u := by
  refine isC21On_of_local (hΩo.prod isOpen_Ioi) fun X hX => ?_
  have hT : 0 < X.2 + 1 := by linarith [hX.2.out]
  obtain ⟨V, hXV, θ, hθ, heq, -⟩ := h (X.2 + 1) hT X ⟨hX.1, hX.2, by linarith⟩
  refine ⟨V ∩ (univ ×ˢ Iio (X.2 + 1)), ⟨hXV, mem_univ _, by simp⟩, θ,
    IsC21On.inter hθ (isOpen_univ.prod isOpen_Iio), fun Y hY => heq ⟨hY.1.1, ?_⟩⟩
  exact ⟨hY.2.1, hY.2.2.out, hY.1.2.2.out.le⟩

/-- The equation holds pointwise for a classical sub- and supersolution on `Ω × (0, T]` for
every `T`. -/
theorem parabolicOp_eq_of_forall_classical (hΩo : IsOpen Ω)
    (hsub : ∀ T : ℝ, 0 < T → IsParabolicClassicalSubsolution (Ω ×ˢ Ioc 0 T) a' b' c' f' u)
    (hsup : ∀ T : ℝ, 0 < T → IsParabolicClassicalSupersolution (Ω ×ˢ Ioc 0 T) a' b' c' f' u)
    {X : E × ℝ} (hX : X ∈ Ω ×ˢ Ioi 0) :
    parabolicOp a' b' c' u X = f' X (u X) (gradient (fun y => u (y, X.2)) X.1) := by
  have hT : 0 < X.2 + 1 := by linarith [hX.2.out]
  have hXT : X ∈ Ω ×ˢ Ioc 0 (X.2 + 1) := ⟨hX.1, hX.2, by linarith⟩
  have hnhds : Ω ×ˢ Ioc 0 (X.2 + 1) ∈ 𝓝 X :=
    mem_of_superset ((hΩo.prod isOpen_Ioo).mem_nhds ⟨hX.1, hX.2, by linarith⟩)
      (prod_mono subset_rfl Ioo_subset_Ioc_self)
  have key : ∀ (θ : E × ℝ → ℝ) (V : Set (E × ℝ)), X ∈ V → IsC21On V θ →
      EqOn θ u (V ∩ (Ω ×ˢ Ioc 0 (X.2 + 1))) →
      parabolicOp a' b' c' θ X = parabolicOp a' b' c' u X ∧ θ X = u X ∧
        gradient (fun y => θ (y, X.2)) X.1 = gradient (fun y => u (y, X.2)) X.1 := by
    intro θ V hXV hθ heq
    have hev : θ =ᶠ[𝓝 X] u :=
      Filter.eventuallyEq_of_mem (inter_mem ((IsC21On.isOpen hθ).mem_nhds hXV) hnhds) heq
    have hsl : (fun y => θ (y, X.2)) =ᶠ[𝓝 X.1] fun y => u (y, X.2) :=
      ((continuous_id.prodMk (continuous_const (y := X.2))).tendsto X.1).eventually hev
    refine ⟨parabolicOp_congr hev, heq ⟨hXV, hXT⟩, ?_⟩
    simp only [gradient, hsl.fderiv_eq]
  obtain ⟨V₁, hX₁, θ₁, hθ₁, heq₁, hle⟩ := hsub (X.2 + 1) hT X hXT
  obtain ⟨V₂, hX₂, θ₂, hθ₂, heq₂, hge⟩ := hsup (X.2 + 1) hT X hXT
  obtain ⟨e1, e2, e3⟩ := key θ₁ V₁ hX₁ hθ₁ heq₁
  obtain ⟨e1', e2', e3'⟩ := key θ₂ V₂ hX₂ hθ₂ heq₂
  rw [e1, e2, e3] at hle
  rw [e1', e2', e3'] at hge
  exact le_antisymm hle hge

end Bridge

end ReactionDiffusionLib.LamLou.Internal.Ch01Lim

end
