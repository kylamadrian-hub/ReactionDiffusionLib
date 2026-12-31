/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.LamLou.Internal.Ch03Sys.SysLemmas
public import ReactionDiffusionLib.LamLou.Internal.Ch03Sys.Monotone
import ReactionDiffusionLib.LamLou.Internal.PrincipalEigen.Setting
import ReactionDiffusionLib.LamLou.Internal.Ch03Sys.DimZero
import ReactionDiffusionLib.LamLou.Internal.Ch03Sys.Principal
import ReactionDiffusionLib.LamLou.Internal.Ch03Sys.Neumann
import ReactionDiffusionLib.LamLou.Internal.Ch03Sys.Spectral

/-!
# Subsolutions and the principal eigenvalue of a cooperative system in the weak sense

Lam–Lou, Lemma 3.2.10 assumes `inf_Ω c_{kl} > 0` (`k ≠ l`). For the proof of Theorem 3.2.8 the
comparison is needed for the principal eigenvalue in the sense of Theorem 3.2.4
(`IsSysWeakPrincipal`), with merely `c_{kl} ≥ 0`: if `w ≥ 0`, `w ≢ 0` is a subsolution of
`L_k w_k ≤ ∑_l c_{kl} w_l + λ w_k`, `B_k w_k ≤ 0` (local data), then `λ₁ ≤ λ`
(`sys_weakPrincipal_le_of_subDatum`).

Route: `w` is also a subsolution for `c + ε` (all entries raised by `ε > 0`), whose system has a
positive eigenfunction (Theorem 3.2.5, `sys_exists_principal`), so `λ₁(c + ε) ≤ λ` by
`sys_le_of_subDatum`. As `ε → 0`, the coupled resolvent `T^ε_k = (1 − T_k E_ε)⁻¹ T_k` of
`c + ε` tends to `T_k` in norm, and the spectral radius is upper semicontinuous
(`exists_gelfandRadius_lt`), so `(λ + k)⁻¹ ≤ (λ₁(c + ε) + k)⁻¹ ≤ r(T^ε_k) → r(T_k) = (λ₁ + k)⁻¹`
in the limit.

## Main statements

* `exists_gelfandRadius_lt`, `sys_weakPrincipal_le_of_subDatum`
-/

public section

noncomputable section

namespace ReactionDiffusionLib.LamLou.Internal.Ch03Sys

open MeasureTheory Metric Set Filter Topology TauCeti.PDE ReactionDiffusionLib.GilbargTrudinger
open ReactionDiffusionLib.LamLou.Internal.Comparison
open ReactionDiffusionLib.LamLou.Internal.PrincipalEigen
open scoped ENNReal RealInnerProductSpace ContDiff NNReal

/-- **Upper semicontinuity of the spectral radius.** -/
theorem exists_gelfandRadius_lt {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (T : X →L[ℝ] X) {θ : ℝ} (hθ : 0 < θ) :
    ∃ δ > 0, ∀ S : X →L[ℝ] X, ‖S - T‖ < δ → gelfandRadius S < gelfandRadius T + θ := by
  have hev := (tendsto_gelfandRadius T).eventually (gt_mem_nhds
    (show gelfandRadius T < gelfandRadius T + θ / 2 by linarith))
  obtain ⟨n, hn, hn1⟩ := (hev.and (eventually_ge_atTop 1)).exists
  have hn0 : n ≠ 0 := by omega
  set F : (X →L[ℝ] X) → ℝ := fun S => ‖S ^ n‖ ^ (n : ℝ)⁻¹ with hF
  have hFc : Continuous F :=
    (continuous_id.pow n).norm.rpow_const fun _ => Or.inr (by positivity)
  obtain ⟨δ, hδ, hδ'⟩ := Metric.continuousAt_iff.1 hFc.continuousAt (θ / 2) (by linarith)
  refine ⟨δ, hδ, fun S hS => ?_⟩
  have h1 := hδ' (show dist S T < δ by rwa [dist_eq_norm])
  rw [Real.dist_eq] at h1
  have h2 := gelfandRadius_le_norm_pow S hn0
  have h3 : F T < gelfandRadius T + θ / 2 := hn
  have h4 := (abs_lt.1 h1).2
  simp only [hF] at h2 h3 h4 ⊢
  linarith

variable {N K : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin N))}
  {a : Fin K → EuclideanSpace ℝ (Fin N) → Matrix (Fin N) (Fin N) ℝ}
  {b p : Fin K → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
  {p0 : Fin K → EuclideanSpace ℝ (Fin N) → ℝ}
  {C : EuclideanSpace ℝ (Fin N) → Matrix (Fin K) (Fin K) ℝ}

/-- The coupling raised by `ε` in every entry. -/
@[expose] def addConst (C : EuclideanSpace ℝ (Fin N) → Matrix (Fin K) (Fin K) ℝ) (ε : ℝ) :
    EuclideanSpace ℝ (Fin N) → Matrix (Fin K) (Fin K) ℝ :=
  fun x => C x + Matrix.of fun _ _ => ε

theorem addConst_apply (C : EuclideanSpace ℝ (Fin N) → Matrix (Fin K) (Fin K) ℝ) (ε : ℝ)
    (x : EuclideanSpace ℝ (Fin N)) (k l : Fin K) : addConst C ε x k l = C x k l + ε := rfl

theorem continuousOn_addConst {s : Set (EuclideanSpace ℝ (Fin N))} (hC : ContinuousOn C s)
    (ε : ℝ) : ContinuousOn (addConst C ε) s :=
  hC.add continuousOn_const

/-- The sum `∑_l (c_{kl} + ε) φ_l` split. -/
theorem sum_addConst_mul (x : EuclideanSpace ℝ (Fin N)) (k : Fin K) (ε : ℝ) (φ : Fin K → ℝ) :
    ∑ l, addConst C ε x k l * φ l = ∑ l, C x k l * φ l + ∑ l, ε * φ l := by
  simp only [addConst_apply, add_mul, Finset.sum_add_distrib]

/-- **Comparison with a subsolution for the principal eigenvalue in the sense of
Theorem 3.2.4** (cooperative coupling, no irreducibility). -/
theorem sys_weakPrincipal_le_of_subDatum (hK : 1 ≤ K)
    (hset : ∀ k, IsObliqueEllipticSetting Ω (a k) (b k) (fun _ => 0) (p k) (p0 k))
    (hC : ContinuousOn C (closure Ω))
    (hp : ∀ k, ∃ L : ℝ≥0, LipschitzOnWith L (p k) (frontier Ω))
    (hp0 : ∀ k, ∃ L : ℝ≥0, LipschitzOnWith L (p0 k) (frontier Ω))
    (hcoop : ∀ k l, k ≠ l → ∀ x ∈ Ω, 0 ≤ C x k l) {lam1 : ℝ}
    (hlam1 : IsSysWeakPrincipal Ω a b C p p0 lam1) {lam : ℝ}
    {w : Fin K → EuclideanSpace ℝ (Fin N) → ℝ} (hwc : ∀ k, ContinuousOn (w k) (closure Ω))
    (hwnn : ∀ k, ∀ x ∈ closure Ω, 0 ≤ w k x) (hwne : ∃ k, ∃ x ∈ closure Ω, w k x ≠ 0)
    (hw : ∀ k, ∀ x₀ ∈ closure Ω, 0 < w k x₀ → ∃ μ : ℝ,
      μ * w k x₀ ≤ ∑ l, C x₀ k l * w l x₀ + lam * w k x₀ ∧
      IsSubDatumAt Ω (a k) (b k) (fun _ => 0) (p k) (p0 k) μ (w k) x₀) :
    lam1 ≤ lam := by
  have hj₀ := hset ⟨0, hK⟩
  have hΩo := setting_isOpen hj₀
  have : CompactSpace (closure Ω) := isCompact_iff_compactSpace.mp (setting_isCompact_closure hj₀)
  obtain ⟨hΩ, lamE, B, hlamE, hell, hB⟩ := setting_sys_data hK hset
  obtain ⟨R⟩ := exists_sysResolvent_of_pos hK hset hp hp0 hC hcoop
  set k := R.k₀
  have hk : k ≥ R.k₀ := le_rfl
  obtain ⟨hpos1, hr⟩ := R.gelfandRadius_eq hΩo (by omega) hlam1 k hk
  set T := R.T k with hT
  have hnorm : ∀ x y : Fin K → C(closure Ω, ℝ), x ∈ sysCone (closure Ω) K →
      y - x ∈ sysCone (closure Ω) K →
      ‖x‖ ≤ ‖y‖ := fun x y hx hxy => norm_le_of_mem_sysCone hx hxy
  -- the claim for every `θ > 0`
  have claim : ∀ θ > 0, 0 < lam + k ∧ (lam + k)⁻¹ < gelfandRadius T + θ := by
    intro θ hθ
    obtain ⟨δ, hδ, hδT⟩ := exists_gelfandRadius_lt T hθ
    set c0 : ℝ := 2 * (‖T‖ + 1) ^ 2 * (K + 1) with hc0
    have hc0pos : 0 < c0 := by positivity
    have hK0 : (0 : ℝ) ≤ K := by positivity
    have hT0 := norm_nonneg T
    have hTK : ‖T‖ * K ≤ (‖T‖ + 1) ^ 2 * (K + 1) := by nlinarith [mul_nonneg hT0 hK0]
    have hTK2 : ‖T‖ ^ 2 * K ≤ (‖T‖ + 1) ^ 2 * (K + 1) := by
      nlinarith [mul_nonneg (sq_nonneg ‖T‖) hK0, mul_nonneg hT0 hK0]
    set ε : ℝ := min (δ / (2 * c0)) (1 / c0) with hεdef
    have hε : 0 < ε := lt_min (by positivity) (by positivity)
    have hεc : ε * c0 ≤ 1 := by
      have := min_le_right (δ / (2 * c0)) (1 / c0)
      rw [le_div_iff₀ hc0pos] at this
      linarith
    have hεδ : ε * c0 < δ := by
      have := min_le_left (δ / (2 * c0)) (1 / c0)
      rw [le_div_iff₀ (by positivity)] at this
      linarith
    -- the perturbed system and its positive eigenfunction
    have hcoopε : ∀ k' l, k' ≠ l → ∃ ε' : ℝ, 0 < ε' ∧ ∀ x ∈ Ω, ε' ≤ addConst C ε x k' l :=
      fun k' l hkl => ⟨ε, hε, fun x hx => by
        rw [addConst_apply]; linarith [hcoop k' l hkl x hx]⟩
    obtain ⟨lamε, φε, hφε, hφεpos, -⟩ :=
      sys_exists_principal hK hset (continuousOn_addConst hC ε) hp hp0 hcoopε
    have hlamε : lamε ≤ lam := sys_le_of_subDatum hK hΩ hlamE hell hB
      (continuousOn_addConst hC ε)
      (fun k' l hkl x hx => (hcoopε k' l hkl).elim fun ε' h => h.1.le.trans (h.2 x hx))
      (fun k' => (hset k').2.2.2.2.2.1) (fun k' => (hset k').2.2.2.2.2.2) hφε hφεpos hwc hwnn
      hwne fun k' x₀ hx₀ hpos => by
        obtain ⟨μ, hμ, hd⟩ := hw k' x₀ hx₀ hpos
        refine ⟨μ, ?_, hd⟩
        rw [sum_addConst_mul x₀ k' ε (fun l => w l x₀)]
        have : 0 ≤ ∑ l, ε * w l x₀ :=
          Finset.sum_nonneg fun l _ => mul_nonneg hε.le (hwnn l x₀ hx₀)
        linarith
    -- the perturbation operator `E φ = (∑_l ε φ_l)_j`
    set E : (Fin K → C(closure Ω, ℝ)) →L[ℝ] (Fin K → C(closure Ω, ℝ)) :=
      mulCLM fun _ _ => ContinuousMap.const _ ε with hE
    have hEnorm : ‖E‖ ≤ K * ε := by
      refine E.opNorm_le_bound (by positivity) fun φ => ?_
      refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun j => ?_
      refine (ContinuousMap.norm_le _ (by positivity)).2 fun x => ?_
      rw [hE, mulCLM_apply_apply]
      refine (norm_sum_le _ _).trans ?_
      calc ∑ l, ‖ContinuousMap.const (closure Ω) ε x * φ l x‖ ≤ ∑ _l : Fin K, ε * ‖φ‖ :=
            Finset.sum_le_sum fun l _ => by
              rw [ContinuousMap.const_apply, Real.norm_eq_abs, abs_mul, abs_of_nonneg hε.le]
              exact mul_le_mul_of_nonneg_left (((Real.norm_eq_abs _) ▸
                (φ l).norm_coe_le_norm x).trans (norm_le_pi_norm φ l)) hε.le
        _ = K * ε * ‖φ‖ := by simp; ring
    have hTE : ‖T * E‖ ≤ 1 / 2 := by
      refine (norm_mul_le T E).trans ?_
      have h1 : ‖T‖ * ‖E‖ ≤ ‖T‖ * (K * ε) := mul_le_mul_of_nonneg_left hEnorm (norm_nonneg T)
      have h2 : ‖T‖ * (K * ε) ≤ ε * c0 / 2 := by
        have e : ε * c0 / 2 = ((‖T‖ + 1) ^ 2 * (K + 1)) * ε := by rw [hc0]; ring
        rw [e, ← mul_assoc]
        exact mul_le_mul_of_nonneg_right hTK hε.le
      linarith
    have hTE1 : ‖T * E‖ < 1 := by linarith
    set Tε := neumannResolvent T E with hTε
    have hTεpos : ∀ f ∈ sysCone (closure Ω) K, Tε f ∈ sysCone (closure Ω) K :=
      fun f hf => neumannResolvent_mem isCone_sysCone hTE1 (R.pos k hk)
        (fun φ hφ => mulCLM_mem (fun _ _ _ => hε.le) hφ) hf
    -- `‖Tε − T‖ < δ`
    have hdist : ‖Tε - T‖ < δ := by
      have hb : ∀ f, ‖Tε f‖ ≤ 2 * ‖T‖ * ‖f‖ := fun f => by
        have e := neumannResolvent_apply_eq hTE1 f
        have h1 : ‖Tε f‖ ≤ ‖T f‖ + ‖(T * E) (Tε f)‖ := by
          rw [clm_mul_apply]
          calc ‖Tε f‖ = ‖T f + T (E (Tε f))‖ := by rw [← map_add, ← e]
            _ ≤ _ := norm_add_le _ _
        have h2 := (T * E).le_opNorm (Tε f)
        have h3 := T.le_opNorm f
        have h4 := mul_le_mul_of_nonneg_right hTE (norm_nonneg (Tε f))
        linarith
      have hb2 : ‖Tε - T‖ ≤ ‖T‖ * (K * ε) * (2 * ‖T‖) := by
        refine (Tε - T).opNorm_le_bound (by positivity) fun f => ?_
        have e := neumannResolvent_apply_eq hTE1 f
        have e2 : (Tε - T) f = T (E (Tε f)) := by
          change Tε f - T f = _
          nth_rewrite 1 [e]
          rw [map_add]; abel
        rw [e2]
        calc ‖T (E (Tε f))‖ ≤ ‖T‖ * (‖E‖ * ‖Tε f‖) :=
              (T.le_opNorm _).trans (mul_le_mul_of_nonneg_left (E.le_opNorm _) (norm_nonneg _))
          _ ≤ ‖T‖ * ((K * ε) * (2 * ‖T‖ * ‖f‖)) := by gcongr; exact hb f
          _ = ‖T‖ * (K * ε) * (2 * ‖T‖) * ‖f‖ := by ring
      have h3 : ‖T‖ * (K * ε) * (2 * ‖T‖) ≤ ε * c0 := by
        have e : ε * c0 = (2 * ((‖T‖ + 1) ^ 2 * (K + 1))) * ε := by rw [hc0]; ring
        have e2 : ‖T‖ * (K * ε) * (2 * ‖T‖) = (2 * (‖T‖ ^ 2 * K)) * ε := by ring
        rw [e, e2]
        exact mul_le_mul_of_nonneg_right (by linarith) hε.le
      linarith
    -- the restricted eigenfunction
    set Φ : Fin K → C(closure Ω, ℝ) := fun j => ⟨fun x => φε j x, (hφε j).1.domRestrict⟩ with hΦ
    have hΦK : Φ ∈ sysCone (closure Ω) K := fun j x => (hφεpos j x x.2).le
    obtain ⟨x₁, hx₁⟩ := (setting_isConnected hj₀).nonempty
    have hΦ0 : Φ ≠ 0 := fun h => by
      have := congrFun (congrArg DFunLike.coe (congrFun h ⟨0, hK⟩)) ⟨x₁, subset_closure hx₁⟩
      exact (hφεpos ⟨0, hK⟩ x₁ (subset_closure hx₁)).ne' this
    have hΦeq : Φ = Tε ((lamε + k) • Φ) := by
      rw [eq_neumannResolvent_iff hTE1]
      funext j
      ext x
      have := R.apply_eq k hk φε (fun j x => ∑ l, ε * φε l x + lamε * φε j x)
        (fun j => IsObliqueStrongSolution.congr_source hΩo (hφε j) fun y _ => by
          rw [sum_addConst_mul y j ε (fun l => φε l y)]; ring)
        ((lamε + k) • Φ + E Φ) (fun j y hy => by
          rw [Pi.add_apply, ContinuousMap.add_apply, Pi.smul_apply, ContinuousMap.smul_apply,
            hE, mulCLM_apply_apply]
          change (lamε + k) * φε j y + ∑ l, ε * φε l y =
            ∑ l, ε * φε l y + lamε * φε j y + k * φε j y
          ring) j x
      rw [this]
      rfl
    obtain ⟨hcpos, hcle⟩ := pos_and_inv_le_gelfandRadius isCone_sysCone hnorm hTεpos hΦK hΦ0
      hΦeq
    have hlk : 0 < lam + k := by linarith
    refine ⟨hlk, ?_⟩
    calc (lam + k)⁻¹ ≤ (lamε + k)⁻¹ := inv_anti₀ hcpos (by linarith)
      _ ≤ gelfandRadius Tε := hcle
      _ < gelfandRadius T + θ := hδT Tε hdist
  have hlk := (claim 1 one_pos).1
  have hle : (lam + k)⁻¹ ≤ (lam1 + k)⁻¹ := by
    rw [← hr]
    exact le_of_forall_pos_lt_add fun θ hθ => (claim θ hθ).2
  rw [inv_le_inv₀ hlk hpos1] at hle
  linarith

end ReactionDiffusionLib.LamLou.Internal.Ch03Sys

end
