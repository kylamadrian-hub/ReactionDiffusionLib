/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.LamLou.Internal.Ch01Refl.RfProps
public import ReactionDiffusionLib.LamLou.Internal.Ch01Refl.Transform
import TauCeti.MeasureTheory.Function.Jacobian

/-!
# The equation satisfied by the reflected function (internal)

For `u_t − Δu + bⁱ D_i u + c u ≤ f` on `Ω × (0, T)` and a Neumann chart `F`, the reflected
function `rfU` satisfies, almost everywhere on `B_{ρ₁} × (0, T)`,
`rfT − cA^{kl} rfXX_{kl} − cB^m rfX_m − cC rfU ≤ cf` (`rf_ineq`), with
`cA_{kl} = s_k s_l A_{kl} ∘ fold`, `cB^m = s_m B^m ∘ fold`, `cC = −c ∘ (F ∘ fold)`,
`cf = f ∘ (F ∘ fold)` (`A`, `B` from `Transform`); `cB`, `cC` are set to `0` on the null set
`{z₀ = 0}`. The coefficients are only measurable (`cA` and `cB` jump across `{z₀ = 0}`), bounded,
and `cA` is uniformly elliptic (`cA_elliptic`, `cA_bound`, `cB_bound`, `cC_bound`).

## Main statements

* `ReactionDiffusionLib.LamLou.Internal.Ch01Refl.rf_ineq`
-/

@[expose] public section

noncomputable section

namespace ReactionDiffusionLib.LamLou.Internal.Ch01Refl

open MeasureTheory Set Filter TopologicalSpace Metric Matrix
open ReactionDiffusionLib.ParabolicEmbedding.Bounded
open scoped ENNReal NNReal Topology

variable {n : ℕ}

local notation "𝕏" => EuclideanSpace ℝ (Fin n) × ℝ
local notation "𝔼" => EuclideanSpace ℝ (Fin n)

/-- The reflected second-order coefficients `s_k s_l A_{kl} ∘ fold`. -/
def cA (hn : 0 < n) (F : 𝔼 → 𝔼) (Z : 𝕏) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun k l => sg hn k Z.1 * sg hn l Z.1 * coefA (Mf F (fold hn Z.1)) k l

/-- The unreflected drift `B^m` at `fold z`. -/
def cB0 (hn : 0 < n) (F : 𝔼 → 𝔼) (b : 𝕏 → 𝔼) (Z : 𝕏) (m : Fin n) : ℝ :=
  coefB (Mf F (fold hn Z.1)) (Hf F (fold hn Z.1)) (fun i => b (F (fold hn Z.1), Z.2) i) m

/-- The reflected drift `s_m B^m ∘ fold`, set to `0` on `{z₀ = 0}`. -/
def cB (hn : 0 < n) (F : 𝔼 → 𝔼) (b : 𝕏 → 𝔼) (Z : 𝕏) : 𝔼 :=
  WithLp.toLp 2 fun m =>
    {Z : 𝕏 | Z.1 ⟨0, hn⟩ ≠ 0}.indicator (fun Z => sg hn m Z.1 * cB0 hn F b Z m) Z

/-- The zeroth-order coefficient `−c ∘ (F ∘ fold)`, set to `0` on `{z₀ = 0}`. -/
def cC (hn : 0 < n) (F : 𝔼 → 𝔼) (c : 𝕏 → ℝ) (Z : 𝕏) : ℝ :=
  {Z : 𝕏 | Z.1 ⟨0, hn⟩ ≠ 0}.indicator (fun Z => -c (F (fold hn Z.1), Z.2)) Z

/-- The right side `f ∘ (F ∘ fold)`. -/
def cf (hn : 0 < n) (F : 𝔼 → 𝔼) (f : 𝕏 → ℝ) (Z : 𝕏) : ℝ := f (F (fold hn Z.1), Z.2)

theorem cB_apply (hn : 0 < n) (F : 𝔼 → 𝔼) (b : 𝕏 → 𝔼) (Z : 𝕏) (m : Fin n) :
    cB hn F b Z m =
      {Z : 𝕏 | Z.1 ⟨0, hn⟩ ≠ 0}.indicator (fun Z => sg hn m Z.1 * cB0 hn F b Z m) Z := rfl

/-- **The reflected inequality.** -/
theorem rf_ineq (hn : 0 < n) {Ω : Set 𝔼} {x₀ : 𝔼} {ρ ρ₁ : ℝ} {F : 𝔼 → 𝔼}
    (hF : IsNeumannChart hn Ω x₀ ρ F) (hρ₁ : ρ₁ < ρ) {T : ℝ}
    {u ut f c : 𝕏 → ℝ} {b : 𝕏 → 𝔼} {Dx : Fin n → 𝕏 → ℝ} {uxx : Fin n → Fin n → 𝕏 → ℝ}
    (hP : ∀ᵐ X ∂(volume.restrict (Ω ×ˢ Ioo 0 T)),
      ut X - ∑ i, ∑ j, (1 : Matrix (Fin n) (Fin n) ℝ) i j * uxx i j X -
        ∑ i, -b X i * Dx i X - -c X * u X ≤ f X) :
    ∀ᵐ Z ∂(volume.restrict (ball 0 ρ₁ ×ˢ Ioo 0 T)),
      rfT hn F ut Z - ∑ k, ∑ l, cA hn F Z k l * rfXX hn F Dx uxx k l Z -
        ∑ m, cB hn F b Z m * rfX hn F Dx m Z - cC hn F c Z * rfU hn F u Z ≤ cf hn F f Z := by
  set Sp : Set 𝕏 := (ball 0 ρ₁ ∩ {x | 0 < x ⟨0, hn⟩}) ×ˢ Ioo 0 T with hSp
  set Sm : Set 𝕏 := (ball 0 ρ₁ ∩ {x | x ⟨0, hn⟩ < 0}) ×ˢ Ioo 0 T with hSm
  have hc0 : Continuous fun x : 𝔼 => x ⟨0, hn⟩ :=
    (EuclideanSpace.proj (⟨0, hn⟩ : Fin n) : 𝔼 →L[ℝ] ℝ).continuous
  have hSpo : IsOpen Sp :=
    (isOpen_ball.inter (isOpen_lt continuous_const hc0)).prod isOpen_Ioo
  set G : 𝕏 → 𝕏 := spaceMap F with hG
  have hFd : ∀ z ∈ ball (0 : 𝔼) ρ, DifferentiableAt ℝ F z := fun z hz =>
    (hF.contDiffOn.differentiableOn (by norm_num) z hz).differentiableAt (isOpen_ball.mem_nhds hz)
  have hGd : DifferentiableOn ℝ G Sp := fun Z hZ =>
    (hasFDerivAt_spaceMap (hFd _ (ball_subset_ball hρ₁.le hZ.1.1))).differentiableAt
      |>.differentiableWithinAt
  have hGinj : InjOn G Sp := fun Z hZ Z' hZ' h => by
    simp only [hG, spaceMap, Prod.mk.injEq] at h
    exact Prod.ext (hF.injOn (ball_subset_ball hρ₁.le hZ.1.1) (ball_subset_ball hρ₁.le hZ'.1.1)
      h.1) h.2
  have hdet : ∀ Z ∈ Sp, (fderiv ℝ G Z).det ≠ 0 := fun Z hZ => by
    rw [hG, det_fderiv_spaceMap (hFd _ (ball_subset_ball hρ₁.le hZ.1.1))]
    exact hF.det_ne _ (ball_subset_ball hρ₁.le hZ.1.1)
  have hmaps : MapsTo G Sp (Ω ×ˢ Ioo 0 T) := fun Z hZ =>
    ⟨hF.mem_of_pos _ (ball_subset_ball hρ₁.le hZ.1.1) hZ.1.2, hZ.2⟩
  have hpull := MeasureTheory.ae_restrict_comp_of_differentiableOn (μ := volume) hSpo hGd hGinj
    hdet hmaps hP
  -- the inequality for the pull-back on the upper half
  set Qp : 𝕏 → Prop := fun Z =>
    pbT F ut Z - ∑ k, ∑ l, coefA (Mf F Z.1) k l * pbXX F Dx uxx k l Z -
      ∑ m, coefB (Mf F Z.1) (Hf F Z.1) (fun i => b (F Z.1, Z.2) i) m * pbX F Dx m Z -
        -c (F Z.1, Z.2) * pbU F u Z ≤ f (F Z.1, Z.2) with hQp
  have hup : ∀ᵐ Z ∂(volume.restrict Sp), Qp Z := by
    filter_upwards [hpull, ae_restrict_mem hSpo.measurableSet] with Z hZ hZS
    have hU : IsUnit (Mf F Z.1).det := by
      rw [det_Mf (hFd _ (ball_subset_ball hρ₁.le hZS.1.1))]
      exact (hF.det_ne _ (ball_subset_ball hρ₁.le hZS.1.1)).isUnit
    exact transform_ineq (Mf F Z.1) hU (fun i => Dx i (F Z.1, Z.2))
      (Matrix.of fun i j => uxx i j (F Z.1, Z.2)) (Hf F Z.1) (fun i => b (F Z.1, Z.2) i)
      (ut (F Z.1, Z.2)) (u (F Z.1, Z.2)) (c (F Z.1, Z.2)) (f (F Z.1, Z.2)) hZ
  -- upper half
  have hSp_ae : ∀ᵐ Z ∂(volume.restrict Sp),
      rfT hn F ut Z - ∑ k, ∑ l, cA hn F Z k l * rfXX hn F Dx uxx k l Z -
        ∑ m, cB hn F b Z m * rfX hn F Dx m Z - cC hn F c Z * rfU hn F u Z ≤ cf hn F f Z := by
    filter_upwards [hup, ae_restrict_mem hSpo.measurableSet] with Z hZ hZS
    have hpos : 0 ≤ Z.1 ⟨0, hn⟩ := hZS.1.2.le
    have hne : Z ∈ {Z : 𝕏 | Z.1 ⟨0, hn⟩ ≠ 0} := hZS.1.2.ne'
    have hf : fold hn Z.1 = Z.1 := fold_of_nonneg hn hpos
    simp only [hQp] at hZ
    simp only [rfT, rfXX, rfX, rfU, cA, cB_apply, cC, cf, cB0, of_apply,
      indicator_of_mem hne, hf, sg_of_nonneg hn _ hpos, one_mul, Prod.mk.eta]
    exact hZ
  -- lower half
  have hmp := (measurePreserving_refl0X hn (n := n)).restrict_preimage hSpo.measurableSet
  have hpre : (fun z : 𝕏 => (refl0 hn z.1, z.2)) ⁻¹' Sp = Sm := by
    ext ⟨x, t⟩
    simp only [hSp, hSm, mem_preimage, mem_prod, mem_inter_iff, mem_ball, dist_zero_right,
      norm_refl0, mem_ofPred_eq, refl0_zero_coord, Left.neg_pos_iff]
  rw [hpre] at hmp
  have hlow := hmp.quasiMeasurePreserving.ae hup
  have hSm_ae : ∀ᵐ Z ∂(volume.restrict Sm),
      rfT hn F ut Z - ∑ k, ∑ l, cA hn F Z k l * rfXX hn F Dx uxx k l Z -
        ∑ m, cB hn F b Z m * rfX hn F Dx m Z - cC hn F c Z * rfU hn F u Z ≤ cf hn F f Z := by
    have hSmm : MeasurableSet Sm :=
      (measurableSet_ball.inter (measurableSet_lt hc0.measurable measurable_const)).prod
        measurableSet_Ioo
    filter_upwards [hlow, ae_restrict_mem hSmm] with Z hZ hZS
    have hneg : Z.1 ⟨0, hn⟩ < 0 := hZS.1.2
    have hne : Z ∈ {Z : 𝕏 | Z.1 ⟨0, hn⟩ ≠ 0} := hneg.ne
    have hf : fold hn Z.1 = refl0 hn Z.1 := fold_of_neg hn hneg
    simp only [hQp] at hZ
    have hA : ∀ k l, cA hn F Z k l * rfXX hn F Dx uxx k l Z =
        coefA (Mf F (refl0 hn Z.1)) k l * pbXX F Dx uxx k l (refl0 hn Z.1, Z.2) := by
      intro k l
      simp only [cA, rfXX, of_apply, hf]
      calc sg hn k Z.1 * sg hn l Z.1 * coefA (Mf F (refl0 hn Z.1)) k l *
            (sg hn k Z.1 * sg hn l Z.1 * pbXX F Dx uxx k l (refl0 hn Z.1, Z.2))
          = (sg hn k Z.1 * sg hn k Z.1) * (sg hn l Z.1 * sg hn l Z.1) *
            (coefA (Mf F (refl0 hn Z.1)) k l * pbXX F Dx uxx k l (refl0 hn Z.1, Z.2)) := by ring
        _ = _ := by rw [sg_mul_self, sg_mul_self]; ring
    have hB : ∀ m, cB hn F b Z m * rfX hn F Dx m Z =
        coefB (Mf F (refl0 hn Z.1)) (Hf F (refl0 hn Z.1))
          (fun i => b (F (refl0 hn Z.1), Z.2) i) m * pbX F Dx m (refl0 hn Z.1, Z.2) := by
      intro m
      simp only [cB_apply, indicator_of_mem hne, cB0, rfX, hf]
      calc sg hn m Z.1 * coefB (Mf F (refl0 hn Z.1)) (Hf F (refl0 hn Z.1))
            (fun i => b (F (refl0 hn Z.1), Z.2) i) m * (sg hn m Z.1 * pbX F Dx m
              (refl0 hn Z.1, Z.2))
          = (sg hn m Z.1 * sg hn m Z.1) * (coefB (Mf F (refl0 hn Z.1)) (Hf F (refl0 hn Z.1))
            (fun i => b (F (refl0 hn Z.1), Z.2) i) m * pbX F Dx m (refl0 hn Z.1, Z.2)) := by ring
        _ = _ := by rw [sg_mul_self]; ring
    rw [Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => hA k l,
      Finset.sum_congr rfl fun m _ => hB m]
    simp only [rfT, rfU, cC, cf, indicator_of_mem hne, hf]
    exact hZ
  exact ae_mono (restrict_le_add_halves hn ρ₁ (Ioo 0 T))
    (ae_add_measure_iff.2 ⟨hSp_ae, hSm_ae⟩)

end ReactionDiffusionLib.LamLou.Internal.Ch01Refl

end
