/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.LamLou.Ch01.IsObliquePrincipalEigenvalue
public import ReactionDiffusionLib.LamLou.Internal.PrincipalEigen.ResolventOp
public import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import ReactionDiffusionLib.LamLou.Internal.DiffusionDependence.SmoothBranch
import ReactionDiffusionLib.LamLou.Internal.PrincipalEigen.Correspondence
import ReactionDiffusionLib.LamLou.Internal.PrincipalEigen.Shift
import ReactionDiffusionLib.LamLou.Internal.PrincipalEigen.Setting
import ReactionDiffusionLib.LamLou.Internal.SmallDiffusion.EigenBounds
import ReactionDiffusionLib.LamLou.Internal.DiffusionDependence.BoundaryLipschitz

/-!
# The smooth branch of the principal eigenvalue of (1.37) in `d`

Lam–Lou, proof of Proposition 1.3.15 (pp. 21–22): "the smooth dependence … follows from the
implicit function theorem". With `s = 1/d`, (1.37) `−dΔφ − cφ = μφ`, `n · ∇φ + p^0 φ = 0` reads
`−Δφ − s c φ = λ φ` with `λ = μ/d`, i.e. `φ = T((λ + k)φ + s c φ)` for the resolvent
`T = (−Δ + k)⁻¹` of the Robin problem on `C(Ω̄)` (Theorem 1.3.6, `setting_exists_resolvent`).
The abstract implicit function step `ParamDependence.exists_smooth_branch` gives a `C^∞` curve
`s ↦ (λ(s), φ(s))`; `φ(s) > 0` near `s₀`, so by item 4 of the principal eigenvalue
`μ_1(d) = d λ(1/d)` near `d₀`, and `μ_1` is `C^∞`.

## Main statements

* `isObliqueStrongSolution_smul_one_iff`: scaling of (1.37) by `d`
* `exists_smooth_branch_mu1`: `μ_1` is `C^∞` near every `d₀ > 0`, with eigenfunctions continuous
  in `d` in `C(Ω̄)`
-/

public section

open Set Filter Topology TauCeti.PDE ReactionDiffusionLib.GilbargTrudinger
open scoped NNReal ContDiff

namespace ReactionDiffusionLib.LamLou.Internal.DiffusionDependence

open PrincipalEigen ParamDependence

variable {N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin N))}
  {p : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)} {c p0 : EuclideanSpace ℝ (Fin N) → ℝ}

/-- **Scaling of (1.37).** `−dΔu − cu = f` iff `−Δu = (f + cu)/d` (`d ≠ 0`). -/
theorem isObliqueStrongSolution_smul_one_iff {d : ℝ} (hd : d ≠ 0)
    {u f : EuclideanSpace ℝ (Fin N) → ℝ} :
    IsObliqueStrongSolution Ω (fun _ => d • (1 : Matrix (Fin N) (Fin N) ℝ)) 0 c p p0 u f ↔
      IsObliqueStrongSolution Ω (fun _ => (1 : ℝ) • (1 : Matrix (Fin N) (Fin N) ℝ)) 0 0 p p0 u
        (fun x => (f x + c x * u x) / d) := by
  constructor
  · rintro ⟨h1, Du, D2u, hW, hD, hL, hB⟩
    refine ⟨h1, Du, D2u, hW, hD, hL.mono fun x hx => ?_, hB⟩
    rw [SmallDiffusion.strongOp_smul_one] at hx ⊢
    simp only [Pi.zero_apply, zero_mul, add_zero, one_mul]
    rw [← hx]
    field_simp
    ring
  · rintro ⟨h1, Du, D2u, hW, hD, hL, hB⟩
    refine ⟨h1, Du, D2u, hW, hD, hL.mono fun x hx => ?_, hB⟩
    rw [SmallDiffusion.strongOp_smul_one] at hx ⊢
    simp only [Pi.zero_apply, zero_mul, add_zero, one_mul] at hx
    field_simp at hx
    linarith

variable {k : ℝ} {T : C(closure Ω, ℝ) →L[ℝ] C(closure Ω, ℝ)}
  {sol : C(closure Ω, ℝ) → EuclideanSpace ℝ (Fin N) → ℝ}
  {M : C(closure Ω, ℝ) →L[ℝ] C(closure Ω, ℝ)}

/-- An eigenfunction of (1.37) at `d` with eigenvalue `μ` is a fixed point of
`W ↦ T((μ/d + k) W + d⁻¹ c W)`. -/
theorem apply_eq_of_eigen
    (hset : IsObliqueEllipticSetting Ω (fun _ => (1 : ℝ) • (1 : Matrix (Fin N) (Fin N) ℝ)) 0 0 p
      p0)
    (hk : ∀ x ∈ Ω, (0 : EuclideanSpace ℝ (Fin N) → ℝ) x - k < 0)
    (hsol : ∀ f, IsObliqueStrongSolution Ω (fun _ => (1 : ℝ) • (1 : Matrix (Fin N) (Fin N) ℝ)) 0
      (fun x => (0 : EuclideanSpace ℝ (Fin N) → ℝ) x - k) p p0 (sol f) (extendClosure Ω f))
    (hT : ∀ f (x : closure Ω), T f x = sol f x) (hM : ∀ w (x : closure Ω), M w x = c x * w x)
    {d μ : ℝ} (hd : 0 < d) {u : EuclideanSpace ℝ (Fin N) → ℝ}
    (hu : IsObliqueStrongSolution Ω (fun _ => d • (1 : Matrix (Fin N) (Fin N) ℝ)) 0 c p p0 u
      (fun x => μ * u x))
    (W : C(closure Ω, ℝ)) (hW : ∀ x : closure Ω, W x = u x) :
    T ((μ / d + k) • W + d⁻¹ • M W) = W := by
  have h1 := (isObliqueStrongSolution_smul_one_iff hd.ne').1 hu
  ext x
  rw [apply_eq_of_isObliqueStrongSolution hset hk hsol hT h1 _ (fun y hy => ?_) x, hW]
  simp only [ContinuousMap.add_apply, ContinuousMap.smul_apply, smul_eq_mul, hM, hW]
  field_simp
  ring

/-- A fixed point `W = T((λ + k) W + d⁻¹ c W + h)` gives a strong solution `u = sol(…)` of
`−dΔu − cu = dλ u + d h` with `u = W` on `Ω̄`. -/
theorem eigen_of_apply_eq
    (hset : IsObliqueEllipticSetting Ω (fun _ => (1 : ℝ) • (1 : Matrix (Fin N) (Fin N) ℝ)) 0 0 p
      p0)
    (hsol : ∀ f, IsObliqueStrongSolution Ω (fun _ => (1 : ℝ) • (1 : Matrix (Fin N) (Fin N) ℝ)) 0
      (fun x => (0 : EuclideanSpace ℝ (Fin N) → ℝ) x - k) p p0 (sol f) (extendClosure Ω f))
    (hT : ∀ f (x : closure Ω), T f x = sol f x) (hM : ∀ w (x : closure Ω), M w x = c x * w x)
    {d lam : ℝ} (hd : 0 < d) (W h : C(closure Ω, ℝ))
    (hW : T ((lam + k) • W + d⁻¹ • M W + h) = W) :
    IsObliqueStrongSolution Ω (fun _ => d • (1 : Matrix (Fin N) (Fin N) ℝ)) 0 c p p0
        (sol ((lam + k) • W + d⁻¹ • M W + h))
        (fun x => d * lam * sol ((lam + k) • W + d⁻¹ • M W + h) x + d * extendClosure Ω h x) ∧
      ∀ x : closure Ω, sol ((lam + k) • W + d⁻¹ • M W + h) x = W x := by
  set F := (lam + k) • W + d⁻¹ • M W + h with hF
  have hsW : ∀ x : closure Ω, sol F x = W x := fun x => by rw [← hT, hW]
  refine ⟨(isObliqueStrongSolution_smul_one_iff hd.ne').2 ?_, hsW⟩
  refine IsObliqueStrongSolution.congr_source (setting_isOpen hset)
    (isObliqueStrongSolution_sol hset hsol F) fun x hx => ?_
  have hx' := subset_closure hx
  have e := hsW ⟨x, hx'⟩
  simp only [extendClosure_of_mem _ hx', hF, ContinuousMap.add_apply, ContinuousMap.smul_apply,
    smul_eq_mul, hM]
  simp only at e
  rw [e]
  field_simp
  ring

/-- **The smooth branch of `μ_1` in `d`** (Lam–Lou, proof of Proposition 1.3.15). For `N ≥ 1`,
`c` continuous on `Ω̄` and `p^0 ≥ 0` Lipschitz on `∂Ω`, if `μ_1(d)` is the principal eigenvalue
of (1.37) for every `d > 0`, then near every `d₀ > 0`: `μ_1` is `C^∞`, and there are
eigenfunctions `φ_d` (for `μ_1(d)`) depending continuously on `d` in `C(Ω̄)`, `φ_{d₀} > 0`. -/
theorem exists_smooth_branch_mu1 (hN : 0 < N) (hΩ : IsSmoothConnectedDomain Ω)
    (hc : ContinuousOn c (closure Ω)) (hp0n : ∀ x ∈ frontier Ω, 0 ≤ p0 x)
    (hp0L : ∃ K : ℝ≥0, LipschitzOnWith K p0 (frontier Ω)) {μ1 : ℝ → ℝ}
    (hμ1 : ∀ d : ℝ, 0 < d → IsObliquePrincipalEigenvalue Ω
      (fun _ => d • (1 : Matrix (Fin N) (Fin N) ℝ)) 0 c (fun x => -inwardUnitNormal Ω x) p0
      (μ1 d))
    {d0 : ℝ} (hd0 : 0 < d0) :
    ContDiffAt ℝ ∞ μ1 d0 ∧ ∃ Φ : ℝ → C(closure Ω, ℝ), ContinuousAt Φ d0 ∧
      (∀ x, 0 < Φ d0 x) ∧ ∀ᶠ d in 𝓝 d0, ∃ u : EuclideanSpace ℝ (Fin N) → ℝ,
        IsObliqueStrongSolution Ω (fun _ => d • (1 : Matrix (Fin N) (Fin N) ℝ)) 0 c
          (fun x => -inwardUnitNormal Ω x) p0 u (fun x => μ1 d * u x) ∧
        ∀ x : closure Ω, u x = Φ d x := by
  obtain ⟨hΩs, hΩc⟩ := isSmoothConnectedDomain_iff.1 hΩ
  have : CompactSpace (closure Ω) := isCompact_iff_compactSpace.1 hΩs.isBounded.isCompact_closure
  have hset : IsObliqueEllipticSetting Ω (fun _ => (1 : ℝ) • (1 : Matrix (Fin N) (Fin N) ℝ)) 0 0
      (fun x => -inwardUnitNormal Ω x) p0 :=
    ⟨hΩ, continuousOn_const, continuousOn_const, continuousOn_const,
      SmallDiffusion.ell_smul_one one_pos, SmallDiffusion.inner_normal_pos hΩ, hp0n⟩
  obtain ⟨k, hk, T, sol, hsol, hT, hTc, -⟩ := setting_exists_resolvent hset hN
    (exists_lipschitzOnWith_neg_inwardUnitNormal hΩ) hp0L
  have hk' : ∀ x ∈ Ω, (0 : EuclideanSpace ℝ (Fin N) → ℝ) x - k < 0 := fun x hx => by
    linarith [hk x (subset_closure hx)]
  set cK : C(closure Ω, ℝ) := ⟨fun x => c x, hc.domRestrict⟩ with hcK
  set M : C(closure Ω, ℝ) →L[ℝ] C(closure Ω, ℝ) := ContinuousLinearMap.mul ℝ _ cK with hMdef
  have hM : ∀ w (x : closure Ω), M w x = c x * w x := fun w x => rfl
  -- the principal eigenpair at `d₀`, normalized at a point `x⋆`
  obtain ⟨φ1, hφ1, hpos1, hgeo1, halg1, -, -⟩ := hμ1 d0 hd0
  obtain ⟨xs, hxs⟩ := hΩc.nonempty
  set xstar : closure Ω := ⟨xs, subset_closure hxs⟩
  have hφx : 0 < φ1 xstar := hpos1 _ xstar.2
  set ℓ : C(closure Ω, ℝ) →L[ℝ] ℝ := ContinuousMap.evalCLM ℝ xstar with hℓ
  set φ0 : C(closure Ω, ℝ) := (φ1 xstar)⁻¹ • ⟨fun x => φ1 x, hφ1.1.domRestrict⟩ with hφ0
  have hφ0x : ∀ x : closure Ω, φ0 x = (φ1 xstar)⁻¹ * φ1 x := fun x => rfl
  set s0 := d0⁻¹ with hs0
  set lam0 := μ1 d0 / d0 with hlam0
  have hdl : d0 * lam0 = μ1 d0 := by rw [hlam0]; field_simp
  have hu0 := IsObliqueStrongSolution.const_mul hφ1 (φ1 xstar)⁻¹
  have heq0 : T ((lam0 + k) • φ0 + s0 • M φ0) = φ0 :=
    apply_eq_of_eigen hset hk' hsol hT hM hd0 (μ := μ1 d0)
      (u := fun x => (φ1 xstar)⁻¹ * φ1 x)
      (IsObliqueStrongSolution.congr_source hΩs.isOpen hu0 fun x _ => by ring) φ0 hφ0x
  have hnorm : ℓ φ0 = 1 := by
    simp only [hℓ, ContinuousMap.evalCLM_apply, hφ0x]
    exact inv_mul_cancel₀ hφx.ne'
  have hker : ∀ w, w - T ((lam0 + k) • w + s0 • M w) = 0 → ∃ t : ℝ, w = t • φ0 := by
    intro w hw
    have hw' : T ((lam0 + k) • w + s0 • M w + 0) = w := by
      rw [add_zero]; exact (sub_eq_zero.1 hw).symm
    obtain ⟨hu, hsw⟩ := eigen_of_apply_eq hset hsol hT hM hd0 w 0 hw'
    generalize sol ((lam0 + k) • w + d0⁻¹ • M w + 0) = U at hu hsw
    have hu' := IsObliqueStrongSolution.congr_source hΩs.isOpen hu (f' := fun x =>
      μ1 d0 * U x) fun x hx => by
        rw [extendClosure_of_mem _ (subset_closure hx), ContinuousMap.zero_apply, hdl]
        ring
    obtain ⟨κ, hκ⟩ := hgeo1 _ hu'
    refine ⟨κ * φ1 xstar, ContinuousMap.ext fun x => ?_⟩
    rw [← hsw x, hκ x x.2, ContinuousMap.smul_apply, hφ0x, smul_eq_mul]
    field_simp
  have hv : ∀ w, w - T ((lam0 + k) • w + s0 • M w) ≠ T φ0 := by
    intro w hw
    have hw' : T ((lam0 + k) • w + s0 • M w + φ0) = w := by
      rw [map_add, ← hw]; abel
    obtain ⟨hu, -⟩ := eigen_of_apply_eq hset hsol hT hM hd0 w φ0 hw'
    generalize sol ((lam0 + k) • w + d0⁻¹ • M w + φ0) = U at hu
    apply halg1
    refine ⟨fun x => (φ1 xstar / d0) * U x, ?_⟩
    refine IsObliqueStrongSolution.congr_source hΩs.isOpen
      (IsObliqueStrongSolution.const_mul hu (φ1 xstar / d0)) fun x hx => ?_
    rw [extendClosure_of_mem _ (subset_closure hx), hφ0x, hdl]
    field_simp
  obtain ⟨Ψ, hΨ, hΨ0, hev⟩ := exists_smooth_branch' hTc (sub_eq_zero.2 heq0.symm) hnorm hker hv
  -- positivity of the branch near `s₀`
  have : Nonempty (closure Ω) := ⟨xstar⟩
  obtain ⟨xm, -, hxm⟩ := isCompact_univ.exists_isMinOn univ_nonempty
    (f := fun x : closure Ω => φ0 x) φ0.continuous.continuousOn
  have hm0 : 0 < φ0 xm := by rw [hφ0x]; exact mul_pos (inv_pos.2 hφx) (hpos1 _ xm.2)
  have hΨc : ContinuousAt (fun s => (Ψ s).2) s0 := hΨ.continuousAt.snd
  have hnear : ∀ᶠ s in 𝓝 s0, dist (Ψ s).2 φ0 < φ0 xm := by
    have := hΨc.tendsto
    rw [hΨ0] at this
    exact this (Metric.ball_mem_nhds _ hm0)
  have hs0pos : 0 < s0 := inv_pos.2 hd0
  have hkey : ∀ᶠ s in 𝓝 s0, 0 < s ∧ μ1 s⁻¹ = s⁻¹ * (Ψ s).1 ∧
      ∃ u : EuclideanSpace ℝ (Fin N) → ℝ,
        IsObliqueStrongSolution Ω (fun _ => s⁻¹ • (1 : Matrix (Fin N) (Fin N) ℝ)) 0 c
          (fun x => -inwardUnitNormal Ω x) p0 u (fun x => μ1 s⁻¹ * u x) ∧
        ∀ x : closure Ω, u x = (Ψ s).2 x := by
    filter_upwards [hev, hnear, lt_mem_nhds hs0pos] with s hs hsn hs0
    have hsd : 0 < s⁻¹ := inv_pos.2 hs0
    simp only [eigenMap, Prod.mk_eq_zero, sub_eq_zero] at hs
    obtain ⟨h1, -⟩ := hs
    have h1' : T (((Ψ s).1 + k) • (Ψ s).2 + (s⁻¹)⁻¹ • M (Ψ s).2 + 0) = (Ψ s).2 := by
      rw [inv_inv, add_zero]; exact h1.symm
    obtain ⟨hu, hsw⟩ := eigen_of_apply_eq hset hsol hT hM hsd _ 0 h1'
    set u := sol (((Ψ s).1 + k) • (Ψ s).2 + (s⁻¹)⁻¹ • M (Ψ s).2 + 0)
    have hu' : IsObliqueStrongSolution Ω (fun _ => s⁻¹ • (1 : Matrix (Fin N) (Fin N) ℝ)) 0 c
        (fun x => -inwardUnitNormal Ω x) p0 u (fun x => s⁻¹ * (Ψ s).1 * u x) :=
      IsObliqueStrongSolution.congr_source hΩs.isOpen hu fun x hx => by
        rw [extendClosure_of_mem _ (subset_closure hx)]
        simp
    have hupos : ∀ x : closure Ω, 0 < (Ψ s).2 x := fun x => by
      have h2 : |(Ψ s).2 x - φ0 x| < φ0 xm := by
        rw [← Real.dist_eq]
        exact (ContinuousMap.dist_apply_le_dist x).trans_lt hsn
      have h3 : φ0 xm ≤ φ0 x := hxm (mem_univ x)
      linarith [neg_abs_le ((Ψ s).2 x - φ0 x)]
    obtain ⟨-, -, -, -, -, -, h4⟩ := hμ1 s⁻¹ hsd
    have hμ : s⁻¹ * (Ψ s).1 = μ1 s⁻¹ := h4 _ u hu'
      (fun x hx => by rw [hsw ⟨x, hx⟩]; exact (hupos _).le)
      ⟨xs, hxs, by rw [hsw xstar]; exact (hupos _).ne'⟩
    refine ⟨hs0, hμ.symm, u, ?_, hsw⟩
    rw [← hμ]
    exact hu'
  -- back to `d = 1/s`
  have hinv : Tendsto (fun d : ℝ => d⁻¹) (𝓝 d0) (𝓝 s0) := (continuousAt_inv₀ hd0.ne').tendsto
  have hkey' := hinv.eventually hkey
  simp only [inv_inv] at hkey'
  have hsmooth : ContDiffAt ℝ ∞ (fun d : ℝ => d * (Ψ d⁻¹).1) d0 :=
    contDiffAt_id.mul (contDiffAt_fst.comp d0 (hΨ.comp d0 (contDiffAt_inv ℝ hd0.ne')))
  refine ⟨hsmooth.congr_of_eventuallyEq (hkey'.mono fun d hd => hd.2.1), fun d => (Ψ d⁻¹).2,
    hΨc.comp (continuousAt_inv₀ hd0.ne'), fun x => ?_, hkey'.mono fun d hd => hd.2.2⟩
  simp only [← hs0, hΨ0]
  exact hm0.trans_le (hxm (mem_univ x))

end ReactionDiffusionLib.LamLou.Internal.DiffusionDependence

end
