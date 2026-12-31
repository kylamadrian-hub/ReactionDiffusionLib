/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.LamLou.Internal.Ch02Thm231.NoCoex
public import ReactionDiffusionLib.LamLou.Internal.Ch02Thm231.JointBranch
public import ReactionDiffusionLib.LamLou.Internal.Ch02Param.EigenSmooth
import Mathlib.Analysis.Normed.Module.HahnBanach

/-!
# Theorem 2.3.1: joint dependence of `λ(d, q)` on `(d, q)` (internal)

Lam–Lou, Theorem 2.3.1 (p. 52, step 5), joint dependence of `λ(d, q)`. The book uses that
`∂_d λ(d, q)` is continuous in `(d, q)`. We take the parameter `s = (d, g) ∈ ℝ × L^∞(Ω × (0, 1))` in
the eigen-equation `φ = R(d)((λ + 1)φ + M_g φ)` of `Ch02Param` (`R(d) = R₀(1 − (d − d₁)B)⁻¹`,
`R₀ = (∂_t − d₁Δ + 1)⁻¹`, independent of the potential), apply the Banach-parameter branch
`exists_branch_pertRes_banach` at `(d₁, [c + λ(d₁, c)])`, identify the branch with the principal
eigenvalue `λ(d, q)` at every `(d, [q])` near this point with `q` continuous (`hid_at`, the
pointwise form of `ResSpec.hid`), and conclude with `exists_gap_of_contDiffAt`:

* `holderL_toLp`: the multiplier of `Lp.holderL` at `[c]` is `mulOp` of `c`;
* `hid_at`: identification of the branch with the principal eigenvalue at one diffusion rate;
* `T1Data.eigGap`: **`EigGap` holds for all data**.

## Main statements

* `ReactionDiffusionLib.LamLou.Internal.Ch02Thm231.T1Data.eigGap`
-/

public section

noncomputable section

namespace ReactionDiffusionLib.LamLou.Internal.Ch02Thm231

open MeasureTheory Set Filter Topology TauCeti.PDE
open ReactionDiffusionLib.LamLou.Internal.Ch02Comp ReactionDiffusionLib.LamLou.Internal.Ch02Param
open scoped ENNReal NNReal BoundedContinuousFunction

variable {N : ℕ}

set_option hygiene false in
local notation "E" => EuclideanSpace ℝ (Fin N)

/-- The Hölder multiplication operator at `[c]` is `mulOp` of `c`. -/
theorem holderL_toLp {α : Type*} [MeasurableSpace α] {μ : Measure α} {r : ℝ≥0∞} [Fact (1 ≤ r)]
    {c : α → ℝ} (hc : MemLp c ∞ μ) :
    (ContinuousLinearMap.mul ℝ ℝ).holderL μ ∞ r r (hc.toLp c) = mulOp μ r hc := by
  ext1 f
  refine Lp.ext ?_
  have h1 := (ContinuousLinearMap.mul ℝ ℝ).coeFn_holder (r := r) (hc.toLp c) f
  filter_upwards [h1, coeFn_mulOp hc f, hc.coeFn_toLp] with x hx hx' hx''
  rw [ContinuousLinearMap.holderL_apply_apply, hx, hx', ContinuousLinearMap.mul_apply', hx'']

variable {Ω : Set E} {r : ℝ} [Fact (1 ≤ ENNReal.ofReal r)]
  {R0 B : Lp ℝ (ENNReal.ofReal r) (volume.restrict (Ω ×ˢ Ioc (0 : ℝ) 1)) →L[ℝ]
    Lp ℝ (ENNReal.ofReal r) (volume.restrict (Ω ×ˢ Ioc (0 : ℝ) 1))}
  {RY : Lp ℝ (ENNReal.ofReal r) (volume.restrict (Ω ×ˢ Ioc (0 : ℝ) 1)) →L[ℝ]
    (↥(closure Ω ×ˢ Icc (0 : ℝ) 1) →ᵇ ℝ)}

/-- **Identification at one diffusion rate** (pointwise form of `ResSpec.hid`): a solution of
the perturbed resolvent eigen-equation at `s > 0` with positive representative gives the
principal eigenvalue at `s`. -/
theorem hid_at (hN : 0 < N) (hΩ : IsSmoothConnectedDomain Ω) {d₀ : ℝ}
    (hq1 : (N : ℝ) + 1 ≤ r) (hspec : ResSpec Ω d₀ 1 r R0 B RY) {c : E × ℝ → ℝ}
    (hc : ContinuousOn c (closure Ω ×ˢ Icc 0 1))
    (hcm : MemLp c ⊤ (volume.restrict (Ω ×ˢ Ioc (0 : ℝ) 1))) {s l : ℝ} (hs : 0 < s)
    (hl : IsPeriodicParabolicPrincipalEigenvalue Ω 1
      (fun _ => s • (1 : Matrix (Fin N) (Fin N) ℝ)) 0 c (fun X => -inwardUnitNormal Ω X.1) 0 l)
    {P : Set (↥(closure Ω ×ˢ Icc (0 : ℝ) 1) →ᵇ ℝ)}
    (hP : ∀ f ∈ P, ∀ X : ↥(closure Ω ×ˢ Icc (0 : ℝ) 1), 0 < f X) {μ : ℝ}
    {g : Lp ℝ (ENNReal.ofReal r) (volume.restrict (Ω ×ˢ Ioc (0 : ℝ) 1))}
    (hg : g - (s - d₀) • B g = (μ + 1) • R0 g + mulOp _ _ hcm (R0 g)) (hgP : RY g ∈ P) :
    l = μ := by
  obtain ⟨-, -, x₁, hx₁⟩ := smoothConnected_facts hN hΩ
  obtain ⟨u, ut, ux, uxx, hus, hW, hequ, hR0, hRY, hB⟩ := hspec g
  have hF : ∀ᵐ X ∂(volume.restrict (Ω ×ˢ Ioc (0 : ℝ) 1)),
      g X - (s - d₀) * ∑ i, uxx i i X = μ * u X + (c X - -1) * u X := by
    filter_upwards [Lp.coeFn_sub g ((s - d₀) • B g), Lp.coeFn_smul (s - d₀) (B g), hB,
      Lp.coeFn_add ((μ + 1) • R0 g) (mulOp _ _ hcm (R0 g)), Lp.coeFn_smul (μ + 1) (R0 g),
      coeFn_mulOp hcm (R0 g), hR0] with X e1 e2 e3 e4 e5 e6 e7
    have h := congrFun (congrArg (fun f : Lp ℝ (ENNReal.ofReal r)
      (volume.restrict (Ω ×ˢ Ioc (0 : ℝ) 1)) => (f : E × ℝ → ℝ)) hg) X
    simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at e1 e2 e4 e5
    linear_combination -e1 + e2 + (s - d₀) * e3 + h + e4 + e5 + e6 + (μ + 1 + c X) * e7
  have hcls : IsPerNeumannSol Ω s 1 r (fun X => μ * u X + (c X - -1) * u X) u :=
    isPerNeumannSol_diffusion hus hW hequ hF
  have hper := periodic_of_continuous hN hΩ hc hq1 hs (f := fun X => μ * u X)
    (continuousOn_const.mul hus.1) hcls
  obtain ⟨-, -, -, -, -, -, h4⟩ := hl
  have hpos : ∀ X ∈ closure Ω ×ˢ Icc (0 : ℝ) 1, 0 < u X := fun X hX => by
    rw [← hRY ⟨X, hX⟩]; exact hP _ hgP ⟨X, hX⟩
  exact (h4 μ u hper (fun X hX => (hpos X hX).le)
    ⟨(x₁, 1), ⟨hx₁, zero_lt_one, le_rfl⟩,
      (hpos _ ⟨subset_closure hx₁, zero_le_one, le_rfl⟩).ne'⟩).symm

/-- The exponent `N + 3` is at least `1`. -/
theorem fact_one_le_expQ : Fact (1 ≤ ENNReal.ofReal ((N : ℝ) + 3)) :=
  ⟨ENNReal.one_le_ofReal.2 (by linarith [(Nat.cast_nonneg N : (0 : ℝ) ≤ N)])⟩

/-- **Identification through the perturbed resolvent** (`hid_at` after `pertRes_spec₂`). -/
theorem hid_pert (hN : 0 < N) (hΩ : IsSmoothConnectedDomain Ω) {d₀ : ℝ}
    (hq1 : (N : ℝ) + 1 ≤ r) (hspec : ResSpec Ω d₀ 1 r R0 B RY) {c : E × ℝ → ℝ}
    (hc : ContinuousOn c (closure Ω ×ˢ Icc 0 1))
    (hcm : MemLp c ⊤ (volume.restrict (Ω ×ˢ Ioc (0 : ℝ) 1)))
    {P : Set (↥(closure Ω ×ˢ Icc (0 : ℝ) 1) →ᵇ ℝ)}
    (hP : ∀ f ∈ P, ∀ X : ↥(closure Ω ×ˢ Icc (0 : ℝ) 1), 0 < f X) {d l μ : ℝ}
    {φ : Lp ℝ (ENNReal.ofReal r) (volume.restrict (Ω ×ˢ Ioc (0 : ℝ) 1))} (hd : 0 < d)
    (hs : |d - d₀| * ‖B‖ < 1)
    (hφ : φ = pertRes R0 B d₀ d ((μ + 1) • φ + mulOp _ _ hcm φ))
    (hY : pertRes RY B d₀ d ((μ + 1) • φ + mulOp _ _ hcm φ) ∈ P)
    (hl : IsTauEig Ω 1 d c l) : l = μ := by
  obtain ⟨g, hg0, hgY, hgf⟩ := pertRes_spec₂ (R0 := R0) (RY := RY) hs
    ((μ + 1) • φ + mulOp _ _ hcm φ)
  have hφg : φ = R0 g := hφ.trans hg0
  refine hid_at hN hΩ hq1 hspec hc hcm hd (isTauEig_one_iff.1 hl) hP ?_ (by
    rw [← hgY]; exact hY)
  rw [hgf, hφg]

namespace T1Data

variable (D : T1Data Ω)

/-- **The eigenvalue branch in `(d, [q])`** near `(d₁, [c + λ(d₁, c)])`: a `C¹` function `Ψ`
on `ℝ × L^∞(Ω × (0, 1))` with `λ(d, q) = Ψ(d, [q])` for continuous `q` near `c + λ(d₁, c)`
and `d` near `d₁`. -/
theorem exists_branch_eig (hN : 1 ≤ N) (hΩ : IsSmoothConnectedDomain Ω)
    {qi : E × ℝ → ℝ} (hqi : ∀ X, qi X = D.c X + D.lam D.d₁)
    (hqim : MemLp qi ⊤ (volume.restrict (Ω ×ˢ Ioc (0 : ℝ) 1))) :
    ∃ Ψ : ℝ × Lp ℝ ⊤ (volume.restrict (Ω ×ˢ Ioc (0 : ℝ) 1)) → ℝ,
      ContDiffAt ℝ 1 Ψ (D.d₁, hqim.toLp qi) ∧ ∃ ρ : ℝ, 0 < ρ ∧
        ∀ (d : ℝ) (q : E × ℝ → ℝ), ContinuousOn q (closure Ω ×ˢ Icc 0 1) →
        ∀ (hqm : MemLp q ⊤ (volume.restrict (Ω ×ˢ Ioc (0 : ℝ) 1))) (l : ℝ),
          |d - D.d₁| < ρ → ‖hqm.toLp q - hqim.toLp qi‖ < ρ → IsTauEig Ω 1 d q l →
          l = Ψ (d, hqm.toLp q) := by
  have := fact_one_le_expQ (N := N)
  have hN0 : 0 < N := hN
  have hq : (N : ℝ) + 2 < (N : ℝ) + 3 := by linarith
  obtain ⟨hΩo, hΩb, x₁, hx₁⟩ := smoothConnected_facts hN0 hΩ
  have hQm : MeasurableSet (Ω ×ˢ Ioc (0 : ℝ) 1) := hΩo.measurableSet.prod measurableSet_Ioc
  have hQK : Ω ×ˢ Ioc (0 : ℝ) 1 ⊆ closure Ω ×ˢ Icc 0 1 :=
    prod_mono subset_closure Ioc_subset_Icc_self
  have hKc : IsCompact (closure Ω ×ˢ Icc (0 : ℝ) 1) := hΩb.isCompact_closure.prod isCompact_Icc
  obtain ⟨C, D', -, -, R0, B, RY, hR0c, hsp⟩ :=
    exists_resolvent_ops_compact hN0 hΩ D.hd₁ one_pos hq
  have hspec : ResSpec Ω D.d₁ 1 ((N : ℝ) + 3) R0 B RY := fun g => by
    obtain ⟨u, ut, ux, uxx, a1, a2, a3, a4, a5, a6, -⟩ := hsp g
    exact ⟨u, ut, ux, uxx, a1, a2, a3, a4, a5, a6⟩
  have hq1 : (N : ℝ) + 1 ≤ (N : ℝ) + 3 := by linarith
  -- the base potential `q∞ = c + λ(d₁, c)` and its eigenpair `(0, φ₁)`
  have hqic : ContinuousOn qi (closure Ω ×ˢ univ) :=
    (D.hc.add continuousOn_const).congr fun X _ => hqi X
  have hqiK : ContinuousOn qi (closure Ω ×ˢ Icc 0 1) :=
    hqic.mono (prod_mono subset_rfl (subset_univ _))
  have he0 : IsTauEig Ω 1 D.d₁ qi 0 := by
    have h := isTauEig_add_const (k := D.lam D.d₁) (c' := qi) hqi (D.hlam D.d₁ D.hd₁)
    rwa [sub_self] at h
  obtain ⟨φ1, hφs, hφpos, hsimp, halg, -, -⟩ := isTauEig_one_iff.1 he0
  have hφc : ContinuousOn φ1 (closure Ω ×ˢ Icc 0 1) := hφs.2.1.1
  have hφL := (memLp_of_continuousOn_K hΩo hΩb hφc).2 (ENNReal.ofReal ((N : ℝ) + 3))
  obtain ⟨heq, hRY0⟩ := hspec.eigen_eq hN0 hΩ D.hd₁ hq1 hqim hφL hφs
  have hne := toLp_ne_zero_of_pos hN0 hΩ hφL hφpos
  obtain ⟨g₁, -, hg₁⟩ := exists_dual_vector ℝ (hφL.toLp φ1) (norm_ne_zero_iff.2 hne)
  have hnorm : (‖hφL.toLp φ1‖⁻¹ • g₁) (hφL.toLp φ1) = 1 := by
    rw [smul_apply, hg₁, smul_eq_mul, RCLike.ofReal_real_eq_id, id,
      inv_mul_cancel₀ (norm_ne_zero_iff.2 hne)]
  obtain ⟨X₀, hX₀, hmin⟩ := hKc.exists_isMinOn ⟨(x₁, 1), subset_closure hx₁, zero_le_one, le_rfl⟩
    hφc
  have hm0 : 0 < φ1 X₀ := hφpos X₀ hX₀
  set f0 := RY (((0 : ℝ) + 1) • hφL.toLp φ1 + mulOp _ _ hqim (hφL.toLp φ1)) with hf0
  have hP : ∀ f ∈ Metric.ball f0 (φ1 X₀), ∀ X : ↥(closure Ω ×ˢ Icc (0 : ℝ) 1), 0 < f X := by
    intro f hf X
    have h1 : dist (f X) (f0 X) < φ1 X₀ :=
      (BoundedContinuousFunction.dist_coe_le_dist X).trans_lt hf
    rw [hf0, hRY0 X, Real.dist_eq] at h1
    have h2 : φ1 X₀ ≤ φ1 X := hmin X.2
    linarith [neg_abs_le (f X - φ1 X)]
  -- the branch with parameter `(d, g) ∈ ℝ × L^∞`
  obtain ⟨Aop, hAop⟩ : ∃ A, A = (ContinuousLinearMap.mul ℝ ℝ).holderL
      (volume.restrict (Ω ×ˢ Ioc (0 : ℝ) 1)) ∞ (ENNReal.ofReal ((N : ℝ) + 3))
      (ENNReal.ofReal ((N : ℝ) + 3)) := ⟨_, rfl⟩
  obtain ⟨g₀, hg₀⟩ : ∃ g, g = hqim.toLp qi := ⟨_, rfl⟩
  have hA0 : Aop g₀ = mulOp _ _ hqim := by rw [hAop, hg₀]; exact holderL_toLp hqim
  have hAc : ContDiffAt ℝ 1 (fun s : ℝ × _ => Aop s.2) (D.d₁, g₀) :=
    (Aop.contDiff.comp contDiff_snd).contDiffAt
  obtain ⟨Ψ, hΨ, hΨ0, hbr, hlim⟩ := exists_branch_pertRes_banach (B := B) hR0c RY
    (σ := Prod.fst) (A := fun s => Aop s.2) (s0 := (D.d₁, g₀)) rfl one_ne_zero contDiffAt_fst
    hAc (by rw [hA0]; exact heq) hnorm
    (by rw [hA0]; exact hspec.ker hN0 hΩ D.hd₁ hq1 hqiK hqim hφL hsimp)
    (by rw [hA0]; exact hspec.range hN0 hΩ D.hd₁ hq1 hqiK hqim hφc hφL halg)
  have hl2 := hlim
  dsimp only at hl2
  rw [hA0] at hl2
  have hlim' := hl2.eventually (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hm0))
  obtain ⟨r₁, hr₁, hball⟩ := exists_radius_of_eventually (hbr.and hlim')
  refine ⟨fun s => (Ψ s).1, by rw [← hg₀]; exact contDiffAt_fst.comp _ hΨ, min r₁ D.d₁,
    lt_min hr₁ D.hd₁,
    fun d q hqc hqm l hd hg hl => ?_⟩
  have hdpos : 0 < d := by
    have := (abs_lt.1 (hd.trans_le (min_le_right _ _))).1
    linarith
  rw [← hg₀] at hg
  obtain ⟨⟨hs, hφ, -⟩, hY⟩ := hball d (hqm.toLp q) (hd.trans_le (min_le_left _ _))
    (hg.trans_le (min_le_left _ _))
  dsimp only at hs hφ hY
  have hAq : Aop (hqm.toLp q) = mulOp _ _ hqm := by rw [hAop]; exact holderL_toLp hqm
  rw [hAq] at hφ hY
  exact hid_pert hN0 hΩ hq1 hspec hqc hqm hP hdpos hs hφ hY hl

/-- **`EigGap` holds** (for every data set, `N ≥ 1`). -/
theorem eigGap (hN : 1 ≤ N) (hΩ : IsSmoothConnectedDomain Ω) : D.EigGap := by
  have hN0 : 0 < N := hN
  obtain ⟨hΩo, hΩb, -, -⟩ := smoothConnected_facts hN0 hΩ
  have hQm : MeasurableSet (Ω ×ˢ Ioc (0 : ℝ) 1) := hΩo.measurableSet.prod measurableSet_Ioc
  have hQK : Ω ×ˢ Ioc (0 : ℝ) 1 ⊆ closure Ω ×ˢ Icc 0 1 :=
    prod_mono subset_closure Ioc_subset_Icc_self
  have hKc : IsCompact (closure Ω ×ˢ Icc (0 : ℝ) 1) := hΩb.isCompact_closure.prod isCompact_Icc
  have : IsFiniteMeasure (volume.restrict (Ω ×ˢ Ioc (0 : ℝ) 1)) :=
    isFiniteMeasure_restrict.2 ((measure_mono hQK).trans_lt hKc.measure_lt_top).ne
  set qi : E × ℝ → ℝ := fun X => D.c X + D.lam D.d₁ with hqi
  have hqiK : ContinuousOn qi (closure Ω ×ˢ Icc 0 1) :=
    (D.hc.add continuousOn_const).mono (prod_mono subset_rfl (subset_univ _))
  have hqim : MemLp qi ⊤ (volume.restrict (Ω ×ˢ Ioc (0 : ℝ) 1)) :=
    memLp_top_of_continuousOn hKc hqiK hQm hQK
  obtain ⟨Ψ, hΨ, r₁, hr₁, hid⟩ := D.exists_branch_eig hN hΩ (fun _ => rfl) hqim
  obtain ⟨g₀, hg₀⟩ : ∃ g, g = hqim.toLp qi := ⟨_, rfl⟩
  rw [← hg₀] at hΨ
  -- the partial derivative at `(d₁, g₀)`
  obtain ⟨Dv, hDv, hder⟩ := D.hderiv
  have hρ₁ : 0 < min r₁ D.d₁ := lt_min hr₁ D.hd₁
  have hcurve : ∀ᶠ d in 𝓝 D.d₁, Ψ (d, g₀) = D.lam d - D.lam D.d₁ := by
    filter_upwards [Ioo_mem_nhds (show D.d₁ - min r₁ D.d₁ < D.d₁ by linarith)
      (show D.d₁ < D.d₁ + min r₁ D.d₁ by linarith)] with d hd
    have hdpos : 0 < d := by linarith [hd.1, min_le_right r₁ D.d₁]
    have hl := isTauEig_add_const (k := D.lam D.d₁) (c' := qi) (fun _ => rfl)
      (D.hlam d hdpos)
    have hd' : |d - D.d₁| < r₁ :=
      abs_lt.2 ⟨by linarith [hd.1, min_le_left r₁ D.d₁], by linarith [hd.2, min_le_left r₁ D.d₁]⟩
    have h := hid d qi hqiK hqim _ hd' (by rw [sub_self, norm_zero]; exact hr₁) hl
    rw [← hg₀] at h
    exact h.symm
  have hder' : HasDerivAt (fun d => Ψ (d, g₀)) Dv D.d₁ :=
    (hder.sub_const (D.lam D.d₁)).congr_of_eventuallyEq hcurve
  obtain ⟨r₂, hr₂, hgap⟩ := exists_gap_of_contDiffAt hΨ hDv hder'
  -- conclusion
  set ρ := min r₁ r₂ / 2 with hρdef
  have hρ : 0 < ρ := by positivity
  have hρ1 : ρ < r₁ := by
    have := min_le_left r₁ r₂
    linarith
  have hρ2 : ρ < r₂ := by
    have := min_le_right r₁ r₂
    linarith
  refine ⟨ρ, hρ, fun q hqc hqper hclose d₂ h1 h2 l₁ l₂ e1 e2 => ?_⟩
  have hqK : ContinuousOn q (closure Ω ×ˢ Icc 0 1) :=
    hqc.mono (prod_mono subset_rfl (subset_univ _))
  have hqm : MemLp q ⊤ (volume.restrict (Ω ×ˢ Ioc (0 : ℝ) 1)) :=
    memLp_top_of_continuousOn hKc hqK hQm hQK
  have hnorm' : ‖hqm.toLp q - g₀‖ ≤ ρ := by
    rw [hg₀, ← MemLp.toLp_sub]
    refine (Lp.norm_le_of_ae_bound hρ.le ?_).trans_eq ?_
    · filter_upwards [(hqm.sub hqim).coeFn_toLp, ae_restrict_mem hQm] with X hX hXQ
      rw [hX, Pi.sub_apply, Real.norm_eq_abs]
      exact (hclose X (hQK hXQ)).le
    · simp
  have hn1 : ‖hqm.toLp q - hqim.toLp qi‖ < r₁ := by rw [← hg₀]; exact hnorm'.trans_lt hρ1
  have hd1 : |D.d₁ - D.d₁| < r₁ := by rw [sub_self, abs_zero]; exact hr₁
  have hd2 : |d₂ - D.d₁| < r₁ := by
    rw [abs_lt]; constructor <;> linarith
  rw [hid D.d₁ q hqK hqm l₁ hd1 hn1 e1, hid d₂ q hqK hqm l₂ hd2 hn1 e2]
  exact hgap _ (hnorm'.trans_lt hρ2) d₂ h1 (by linarith)

end T1Data

/-- **Theorem 2.3.1, relative to the regularity input `hE4` and `CoexConv`** (with
`T1Data.eigGap`). -/
theorem thm_2_3_1_rel_conv (hN : 1 ≤ N) (hΩ : IsSmoothConnectedDomain Ω)
    (hE4 : ∀ D : T1Data Ω, D.E4Hyp) (hf : ∀ D : T1Data Ω, D.CoexConv) :
    ∃ (m : E × ℝ → ℝ) (d₁ d₂ : ℝ), 0 < d₁ ∧ d₁ < d₂ ∧
      ContinuousOn m (closure Ω ×ˢ Set.univ) ∧
      (∃ α K : ℝ≥0, 0 < α ∧ α < 1 ∧ HolderOnWith K α m (closure Ω ×ˢ Set.univ)) ∧
      (∀ X ∈ closure Ω ×ˢ Set.univ, 0 < m X) ∧
      (∀ x ∈ closure Ω, ∀ t : ℝ, m (x, t + 1) = m (x, t)) ∧
      ∃ V : E × ℝ → ℝ, (∀ X ∈ closure Ω ×ˢ Set.Ici 0, 0 < V X) ∧
        (∀ x ∈ closure Ω, ∀ t : ℝ, 0 ≤ t → V (x, t + 1) = V (x, t)) ∧
        IsCompetitionNeumannSolution Ω 1 d₁ d₂ m 0 V ∧
        IsCompetitionGloballyAsymptoticallyStable Ω 1 d₁ d₂ m 0 V :=
  thm_2_3_1_rel' hN hΩ hE4 (fun D => D.eigGap hN hΩ) hf

end ReactionDiffusionLib.LamLou.Internal.Ch02Thm231

end
