/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.LamLou.Internal.Ch03Sys.SuperField
public import ReactionDiffusionLib.LamLou.Internal.Ch03Sys.SysWeakSub
public import ReactionDiffusionLib.LamLou.Internal.Ch03Sys.PFField
import ReactionDiffusionLib.LamLou.Internal.SmallDiffusion.EigenBounds
import ReactionDiffusionLib.LamLou.Internal.PrincipalEigen.Setting
import ReactionDiffusionLib.LamLou.Internal.Ch03Sys.Principal

/-!
# Lower bound in the small-diffusion limit for cooperative systems

Lam–Lou, Theorem 3.2.8 (pp. 65–66), lower bound `liminf_{d → 0} λ₁(d) ≥ −max_{Ω̄} Λ₁(c(x))`,
for `L_k = −d_k Δ`, continuous cooperative `c` (the book proves only the case `c ∈ C²`, `c(x)`
irreducible, and leaves the reduction as an exercise). Route:
* `D = c + τ J` (all entries raised by `τ > 0`) has positive off-diagonal entries, hence a
  positive eigenfunction (Theorem 3.2.5), and its real eigenvalues are `≤ M + η/3` uniformly on
  `Ω̄` for `τ` small (`exists_addConst_eig_le`);
* a smooth positive field `w` with `D(x) w ≤ (M + 2η/3) w` and `B_k w_k ≥ 0`
  (`exists_super_field`) is a supersolution for `λ = −M − η` once `max_k d_k` is small;
* `sys_le_of_superDatum` and monotonicity (`sys_weakPrincipal_anti`, `c' ≤ D`) give
  `λ₁(d, c') ≥ −M − η` for every cooperative `c' ≤ c + τ` (uniformity in `c'` is used for
  Corollary 3.2.11).

## Main statements

* `nonDivergenceOp_smul_one`, `setting_smul_one`, `sys_lower_bound`
-/

public section

noncomputable section

namespace ReactionDiffusionLib.LamLou.Internal.Ch03Sys

open MeasureTheory Metric Set Filter Topology TauCeti.PDE ReactionDiffusionLib.GilbargTrudinger
open ReactionDiffusionLib.LamLou.Internal.Comparison
open ReactionDiffusionLib.LamLou.Internal.PrincipalEigen
open scoped ENNReal RealInnerProductSpace ContDiff NNReal

variable {N K : ℕ}

/-- `L = −dΔ`: `nonDivergenceOp (d I) 0 0 g = d · nonDivergenceOp I 0 0 g`. -/
theorem nonDivergenceOp_smul_one (d : ℝ) (g : EuclideanSpace ℝ (Fin N) → ℝ)
    (x : EuclideanSpace ℝ (Fin N)) :
    nonDivergenceOp (fun _ => d • (1 : Matrix (Fin N) (Fin N) ℝ)) 0 (fun _ => 0) g x =
      d * nonDivergenceOp (fun _ => (1 : Matrix (Fin N) (Fin N) ℝ)) 0 (fun _ => 0) g x := by
  simp only [nonDivergenceOp_def, Matrix.smul_apply, smul_eq_mul]
  simp only [Pi.zero_apply, map_zero, zero_mul, add_zero, Finset.mul_sum, mul_assoc]

/-- The setting with `a = I` gives the setting with `a = d I`, `d > 0`. -/
theorem setting_smul_one {Ω : Set (EuclideanSpace ℝ (Fin N))}
    {p : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)} {p0 : EuclideanSpace ℝ (Fin N) → ℝ}
    (hset : IsObliqueEllipticSetting Ω (fun _ => 1) 0 (fun _ => 0) p p0) {d : ℝ} (hd : 0 < d) :
    IsObliqueEllipticSetting Ω (fun _ => d • (1 : Matrix (Fin N) (Fin N) ℝ)) 0 (fun _ => 0)
      p p0 := by
  obtain ⟨hΩ, -, hb, hc, -, hp, hp0⟩ := hset
  exact ⟨hΩ, continuousOn_const, hb, hc, SmallDiffusion.ell_smul_one hd, hp, hp0⟩

/-- **Lower bound behind Lam–Lou, Theorem 3.2.8**, uniform in the coupling `c' ≤ c + τ`. -/
theorem sys_lower_bound {Ω : Set (EuclideanSpace ℝ (Fin N))} (hK : 1 ≤ K)
    {p : Fin K → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    {p0 : Fin K → EuclideanSpace ℝ (Fin N) → ℝ}
    {C : EuclideanSpace ℝ (Fin N) → Matrix (Fin K) (Fin K) ℝ}
    (hset : ∀ k, IsObliqueEllipticSetting Ω (fun _ => 1) 0 (fun _ => 0) (p k) (p0 k))
    (hC : ContinuousOn C (closure Ω))
    (hp : ∀ k, ∃ L : ℝ≥0, LipschitzOnWith L (p k) (frontier Ω))
    (hp0 : ∀ k, ∃ L : ℝ≥0, LipschitzOnWith L (p0 k) (frontier Ω))
    (hcoop : ∀ k l, k ≠ l → ∀ x ∈ Ω, 0 ≤ C x k l) {Λ : EuclideanSpace ℝ (Fin N) → ℝ}
    (hΛ : ∀ x ∈ closure Ω, IsPFEigenvalue (C x) (Λ x)) {M : ℝ}
    (hM : ∀ x ∈ closure Ω, Λ x ≤ M) {η : ℝ} (hη : 0 < η) :
    ∃ τ > 0, ∃ d₀ > 0, ∀ C' : EuclideanSpace ℝ (Fin N) → Matrix (Fin K) (Fin K) ℝ,
      ContinuousOn C' (closure Ω) → (∀ k l, k ≠ l → ∀ x ∈ Ω, 0 ≤ C' x k l) →
      (∀ k l, ∀ x ∈ Ω, C' x k l ≤ C x k l + τ) → ∀ d : Fin K → ℝ, (∀ k, 0 < d k) →
      (∀ k, d k < d₀) → ∀ lam1 : ℝ,
      IsSysWeakPrincipal Ω (fun k _ => d k • (1 : Matrix (Fin N) (Fin N) ℝ)) 0 C' p p0 lam1 →
      -M - η ≤ lam1 := by
  have hΩ := (hset ⟨0, hK⟩).1
  have hΩb := (isSmoothConnectedDomain_iff.mp hΩ).1
  have hcpt := hΩb.isBounded.isCompact_closure
  obtain ⟨x₁, hx₁⟩ := (isSmoothConnectedDomain_iff.mp hΩ).2.nonempty
  have hent : ∀ k l, ContinuousOn (fun x => C x k l) (closure Ω) := fun k l =>
    (continuous_apply l).comp_continuousOn ((continuous_apply k).comp_continuousOn hC)
  have hcoopc : ∀ x ∈ closure Ω, ∀ k l, k ≠ l → 0 ≤ C x k l := fun x hx k l hkl =>
    nonneg_on_closure (hent k l) (hcoop k l hkl) x hx
  obtain ⟨τ, hτ, hτeig⟩ := exists_addConst_eig_le hcpt hC hΛ hM (by positivity : 0 < η / 3)
  set D := addConst C τ with hDdef
  have hD : ContinuousOn D (closure Ω) := continuousOn_addConst hC τ
  -- local positive super-vectors of `D`
  have hloc : ∀ x₀ ∈ closure Ω, ∃ v : Fin K → ℝ, (∀ k, 0 < v k) ∧ ∃ r > 0,
      ∀ y ∈ closure Ω, dist y x₀ < r → ∀ k, ∑ l, D y k l * v l < (M + 2 * η / 3) * v k := by
    intro x₀ hx₀
    obtain ⟨μ, v, hv, hDv⟩ := exists_pos_eigvec_addConst hK (hcoopc x₀ hx₀) hτ
    have hv0 : v ≠ 0 := fun h => (hv ⟨0, hK⟩).ne' (by rw [h]; rfl)
    have hμ := hτeig x₀ hx₀ μ v hv0 hDv
    have hf : ∀ k, ContinuousOn (fun y => ∑ l, D y k l * v l) (closure Ω) := fun k =>
      continuousOn_finsetSum _ fun l _ => ((hent k l).add continuousOn_const).mul
        continuousOn_const
    have hf0 : ∀ k, ∑ l, D x₀ k l * v l = μ * v k := fun k => by
      have := congrFun hDv k
      simpa [Matrix.mulVec, dotProduct, hDdef, addConst] using this
    have hev : ∀ᶠ y in 𝓝[closure Ω] x₀, ∀ k, ∑ l, D y k l * v l < (M + 2 * η / 3) * v k :=
      eventually_all.2 fun k => (hf k x₀ hx₀).eventually (gt_mem_nhds (by
        beta_reduce
        rw [hf0 k]
        have := hv k
        nlinarith))
    obtain ⟨r, hr, hrsub⟩ := Metric.mem_nhdsWithin_iff.1 hev
    exact ⟨v, hv, r, hr, fun y hy hyr => hrsub ⟨mem_ball.2 hyr, hy⟩⟩
  have hpc : ∀ k, ContinuousOn (p k) (frontier Ω) := fun k =>
    (hp k).elim fun L hL => hL.continuousOn
  obtain ⟨w, hw2, hwpos, hwsup, hwB⟩ := exists_super_field hΩ hloc hpc
    (fun k => (hset k).2.2.2.2.2.1) (fun k => (hset k).2.2.2.2.2.2)
  obtain ⟨m, hm, hmw⟩ := exists_sys_bounds hcpt ⟨x₁, hx₁⟩
    (fun k => (hw2 k).continuous.continuousOn) hwpos
  have hbd : ∀ k, ∃ Mk, ∀ x ∈ Ω,
      |nonDivergenceOp (fun _ => (1 : Matrix (Fin N) (Fin N) ℝ)) 0 (fun _ => 0) (w k) x| ≤ Mk :=
    fun k => exists_abs_nonDivergenceOp_le (K := 1) hΩb.isBounded (fun x _ => ⟨fun i j => by
      rw [Matrix.one_apply]; split_ifs <;> simp, by simp, by simp⟩) (hw2 k)
  choose Mk hMk using hbd
  set Mw := ∑ k, |Mk k| with hMw
  have hMw0 : 0 ≤ Mw := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hMkw : ∀ k, ∀ x ∈ Ω, |nonDivergenceOp (fun _ => (1 : Matrix (Fin N) (Fin N) ℝ)) 0
      (fun _ => 0) (w k) x| ≤ Mw := fun k x hx => (hMk k x hx).trans ((le_abs_self _).trans
    (Finset.single_le_sum (f := fun k => |Mk k|) (fun _ _ => abs_nonneg _) (Finset.mem_univ k)))
  refine ⟨τ, hτ, η * m / (3 * (Mw + 1)), by positivity, ?_⟩
  intro C' hC' hcoop' hC'D d hd hdd lam1 hlam1
  have hsetd : ∀ k, IsObliqueEllipticSetting Ω ((fun k _ => d k • (1 : Matrix (Fin N) (Fin N) ℝ))
      k) ((0 : Fin K → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)) k) (fun _ => 0)
      (p k) (p0 k) := fun k => setting_smul_one (hset k) (hd k)
  have hcoopD : ∀ k l, k ≠ l → ∃ ε : ℝ, 0 < ε ∧ ∀ x ∈ Ω, ε ≤ D x k l := fun k l hkl =>
    ⟨τ, hτ, fun x hx => by rw [hDdef, addConst_apply]; linarith [hcoop k l hkl x hx]⟩
  obtain ⟨lamD, φD, hφD, hφDpos, -, -, hbD, -⟩ := sys_exists_principal hK hsetd hD hp hp0 hcoopD
  have hWD : IsSysWeakPrincipal Ω (fun k _ => d k • (1 : Matrix (Fin N) (Fin N) ℝ)) 0 D p p0
      lamD := ⟨⟨φD, ⟨⟨0, hK⟩, x₁, hx₁, (hφDpos _ x₁ (subset_closure hx₁)).ne'⟩,
        fun k x hx => (hφDpos k x hx).le, hφD⟩, hbD⟩
  have hanti := sys_weakPrincipal_anti hK hsetd hC' hD hp hp0 hcoop'
    (fun k l x hx => by rw [hDdef, addConst_apply]; exact hC'D k l x hx) hlam1 hWD
  obtain ⟨-, lamE, B, hlamE, hell, hB⟩ := setting_sys_data hK hsetd
  have hΩo := hΩb.isOpen
  have hcore : -M - η ≤ lamD := by
    refine sys_le_of_superDatum hK hΩ hlamE hell hB hD
      (fun k l hkl x hx => (hcoopD k l hkl).elim fun ε h => h.1.le.trans (h.2 x hx))
      (fun k => (hsetd k).2.2.2.2.2.1) (fun k => (hsetd k).2.2.2.2.2.2) hφD hφDpos
      (fun k => (hw2 k).continuous.continuousOn) hwpos fun k x₀ hx₀ => ?_
    set F := ∑ l, D x₀ k l * w l x₀ + (-M - η) * w k x₀ with hF
    have hgen : IsObliqueGenSuperequilibrium Ω (fun _ => d k • (1 : Matrix (Fin N) (Fin N) ℝ))
        ((0 : Fin K → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)) k) (fun _ => 0)
        (p k) (p0 k) (fun x _ _ => ∑ l, D x k l * w l x + (-M - η) * w k x) (w k) := by
      intro y hy
      refine ⟨univ, isOpen_univ, mem_univ _, w k, (hw2 k).contDiffOn, fun _ _ => le_rfl, rfl,
        fun hyΩ => ?_, fun hfr => hwB k y hfr⟩
      change _ ≤ -nonDivergenceOp (fun _ => d k • (1 : Matrix (Fin N) (Fin N) ℝ)) 0
        (fun _ => 0) (w k) y
      rw [nonDivergenceOp_smul_one]
      have h1 := hwsup k y hy
      have h2 := hmw k y hy
      have h3 := (abs_le.1 (hMkw k y hyΩ)).2
      have h4 : d k * Mw ≤ η * m / 3 := by
        have h5 : d k ≤ η * m / (3 * (Mw + 1)) := (hdd k).le
        rw [le_div_iff₀ (by positivity)] at h5
        nlinarith
      have h6 := mul_le_mul_of_nonneg_left h3 (hd k).le
      nlinarith
    exact ⟨F / w k x₀, (div_mul_cancel₀ _ (hwpos k x₀ hx₀).ne').ge,
      isSuperDatumAt_of_genSuperequilibrium hΩo (hsetd k).2.1 (hsetd k).2.2.1 (hsetd k).2.2.2.1
        hgen hx₀ fun _ _ => (div_mul_cancel₀ _ (hwpos k x₀ hx₀).ne').le⟩
  linarith

end ReactionDiffusionLib.LamLou.Internal.Ch03Sys

end
