/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import Mathlib.Topology.UniformSpace.UniformConvergence
public import Mathlib.Topology.Order.Basic
public import ReactionDiffusionLib.LamLou.Internal.Ch03Sys.UpperBound
import ReactionDiffusionLib.LamLou.Internal.DiffusionDependence.BoundaryLipschitz
import ReactionDiffusionLib.LamLou.Internal.SmallDiffusion.EigenBounds

/-!
# Theorem 3.2.8 and Corollary 3.2.11 of Lam–Lou (internal form)

The small-diffusion limit of the principal eigenvalue of a cooperative system,
`lim_{max d_k → 0} λ₁ = −max_{Ω̄} Λ₁(c(x))` (Theorem 3.2.8, p. 65), and its version with
coefficients `c^n → c^*` in `C(Ω̄)` and Neumann boundary conditions (Corollary 3.2.11, p. 68),
from the uniform bounds `sys_lower_bound` and `sys_upper_bound`. Uniformity in the coupling
replaces the book's monotone envelopes `sup_{n ≥ N} c^n`, `inf_{n ≥ N} c^n` in (3.18).

`sys_thm_3_2_8` and `sys_cor_3_2_11` have the binders of `lamlou_thm_3_2_8` and
`lamlou_cor_3_2_11`, with `IsSysWeakPrincipal` and `IsPFEigenvalue` (bodies of
`IsObliqueSystemWeakPrincipalEigenvalue`, `IsPerronFrobeniusEigenvalue`).

## Main statements

* `sys_thm_3_2_8`, `sys_cor_3_2_11`
-/

public section

noncomputable section

namespace ReactionDiffusionLib.LamLou.Internal.Ch03Sys

open Metric Set Filter Topology TauCeti.PDE
open scoped RealInnerProductSpace NNReal

variable {N K : ℕ}

/-- `K ≥ 1` follows from the existence of a principal eigenvalue. -/
theorem one_le_of_isSysWeakPrincipal {Ω : Set (EuclideanSpace ℝ (Fin N))}
    {a : Fin K → EuclideanSpace ℝ (Fin N) → Matrix (Fin N) (Fin N) ℝ}
    {b p : Fin K → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    {p0 : Fin K → EuclideanSpace ℝ (Fin N) → ℝ}
    {C : EuclideanSpace ℝ (Fin N) → Matrix (Fin K) (Fin K) ℝ} {lam : ℝ}
    (h : IsSysWeakPrincipal Ω a b C p p0 lam) : 1 ≤ K := by
  obtain ⟨⟨φ, ⟨k, -⟩, -⟩, -⟩ := h
  exact k.pos

/-- The limit from the two uniform bounds, along any filter on the diffusion rates. -/
theorem tendsto_of_bounds {ι : Type*} {F : Filter ι} {lam1 : ι → ℝ} {M : ℝ}
    (h : ∀ η > 0, ∀ᶠ i in F, -M - η ≤ lam1 i ∧ lam1 i ≤ -M + 2 * η) :
    Tendsto lam1 F (𝓝 (-M)) := by
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  filter_upwards [h (ε / 3) (by positivity)] with i hi
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith [hi.1, hi.2]

/-- **Lam–Lou, Theorem 3.2.8** (internal form; binders of `lamlou_thm_3_2_8`). -/
theorem sys_thm_3_2_8 {Ω : Set (EuclideanSpace ℝ (Fin N))}
    {p : Fin K → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    {p0 : Fin K → EuclideanSpace ℝ (Fin N) → ℝ}
    {C : EuclideanSpace ℝ (Fin N) → Matrix (Fin K) (Fin K) ℝ}
    (hset : ∀ k, IsObliqueEllipticSetting Ω (fun _ => 1) 0 (fun _ => 0) (p k) (p0 k))
    (hC : ContinuousOn C (closure Ω))
    (hp : ∀ k, ∃ L : ℝ≥0, LipschitzOnWith L (p k) (frontier Ω))
    (hp0 : ∀ k, ∃ L : ℝ≥0, LipschitzOnWith L (p0 k) (frontier Ω))
    (hcoop : ∀ k l, k ≠ l → ∀ x ∈ Ω, 0 ≤ C x k l) {lam1 : (Fin K → ℝ) → ℝ}
    (hlam1 : ∀ d : Fin K → ℝ, (∀ k, 0 < d k) →
      IsSysWeakPrincipal Ω
        (fun k _ => d k • (1 : Matrix (Fin N) (Fin N) ℝ)) 0 C p p0 (lam1 d))
    {Λ : EuclideanSpace ℝ (Fin N) → ℝ}
    (hΛ : ∀ x ∈ closure Ω, IsPFEigenvalue (C x) (Λ x)) {M : ℝ}
    (hM : IsLUB (Λ '' closure Ω) M) :
    Tendsto lam1 (𝓝[{d | ∀ k, 0 < d k}] 0) (𝓝 (-M)) := by
  have hK := one_le_of_isSysWeakPrincipal (hlam1 (fun _ => 1) fun _ => one_pos)
  have hMub : ∀ x ∈ closure Ω, Λ x ≤ M := fun x hx => hM.1 ⟨x, hx, rfl⟩
  refine tendsto_of_bounds fun η hη => ?_
  obtain ⟨τ, hτ, d₀, hd₀, HL⟩ := sys_lower_bound hK hset hC hp hp0 hcoop hΛ hMub hη
  obtain ⟨_, ⟨x₀, hx₀, rfl⟩, hlt, -⟩ := hM.exists_between (show M - η < M by linarith)
  obtain ⟨τ', hτ', d₀', hd₀', HU⟩ := sys_upper_bound hK hset hC hp hp0 hcoop hx₀ (hΛ x₀ hx₀) hη
  have hev : ∀ᶠ d : Fin K → ℝ in 𝓝 0, ∀ k, d k < min d₀ d₀' := eventually_all.2 fun k =>
    ((continuous_apply k).tendsto (0 : Fin K → ℝ)).eventually (gt_mem_nhds (lt_min hd₀ hd₀'))
  filter_upwards [eventually_nhdsWithin_of_eventually_nhds hev, self_mem_nhdsWithin]
    with d hd hpos
  refine ⟨HL C hC hcoop (fun k l x _ => by linarith) d hpos
      (fun k => (hd k).trans_le (min_le_left _ _)) _ (hlam1 d hpos), ?_⟩
  have := HU C hC hcoop (fun k l x _ => by linarith) d hpos
    (fun k => (hd k).trans_le (min_le_right _ _)) _ (hlam1 d hpos)
  linarith

/-- **Lam–Lou, Corollary 3.2.11** (internal form; binders of `lamlou_cor_3_2_11`). -/
theorem sys_cor_3_2_11 {Ω : Set (EuclideanSpace ℝ (Fin N))}
    (hΩ : IsSmoothConnectedDomain Ω) {d : ℕ → Fin K → ℝ} (hd_pos : ∀ n k, 0 < d n k)
    (hd : Tendsto d atTop (𝓝 0)) {c : ℕ → EuclideanSpace ℝ (Fin N) → Matrix (Fin K) (Fin K) ℝ}
    {cstar : EuclideanSpace ℝ (Fin N) → Matrix (Fin K) (Fin K) ℝ}
    (hc : ∀ n, ContinuousOn (c n) (closure Ω))
    (hcoop : ∀ n k l, k ≠ l → ∀ x ∈ Ω, 0 ≤ c n x k l)
    (hcstar : ∀ k l, TendstoUniformlyOn (fun n x => c n x k l) (fun x => cstar x k l) atTop
      (closure Ω))
    {lam1 : ℕ → ℝ}
    (hlam1 : ∀ n, IsSysWeakPrincipal Ω
      (fun k _ => d n k • (1 : Matrix (Fin N) (Fin N) ℝ)) 0 (c n)
      (fun _ x => -inwardUnitNormal Ω x) 0 (lam1 n))
    {Λ : EuclideanSpace ℝ (Fin N) → ℝ}
    (hΛ : ∀ x ∈ closure Ω, IsPFEigenvalue (cstar x) (Λ x)) {M : ℝ}
    (hM : IsLUB (Λ '' closure Ω) M) :
    Tendsto lam1 atTop (𝓝 (-M)) := by
  have hK := one_le_of_isSysWeakPrincipal (hlam1 0)
  have hMub : ∀ x ∈ closure Ω, Λ x ≤ M := fun x hx => hM.1 ⟨x, hx, rfl⟩
  -- the Neumann setting
  have hset : ∀ k : Fin K, IsObliqueEllipticSetting Ω (fun _ => 1) 0 (fun _ => 0)
      ((fun _ x => -inwardUnitNormal Ω x : Fin K → _ → EuclideanSpace ℝ (Fin N)) k)
      ((0 : Fin K → EuclideanSpace ℝ (Fin N) → ℝ) k) := fun k => by
    obtain ⟨lam0, hlam0, hell⟩ := SmallDiffusion.ell_smul_one (Ω := Ω) one_pos
    refine ⟨hΩ, continuousOn_const, continuousOn_const, continuousOn_const,
      ⟨lam0, hlam0, fun x hx ξ => ?_⟩, SmallDiffusion.inner_normal_pos hΩ, fun _ _ => le_rfl⟩
    simpa using hell x hx ξ
  have hp : ∀ k : Fin K, ∃ L : ℝ≥0, LipschitzOnWith L
      ((fun _ x => -inwardUnitNormal Ω x : Fin K → _ → EuclideanSpace ℝ (Fin N)) k)
      (frontier Ω) := fun _ => DiffusionDependence.exists_lipschitzOnWith_neg_inwardUnitNormal hΩ
  have hp0 : ∀ k : Fin K, ∃ L : ℝ≥0, LipschitzOnWith L
      ((0 : Fin K → EuclideanSpace ℝ (Fin N) → ℝ) k) (frontier Ω) :=
    fun _ => ⟨0, (LipschitzWith.const (0 : ℝ)).lipschitzOnWith⟩
  -- the limit coupling
  have hcs : ContinuousOn cstar (closure Ω) :=
    continuousOn_pi.2 fun k => continuousOn_pi.2 fun l =>
      (hcstar k l).continuousOn (Frequently.of_forall fun n =>
        (continuous_apply l).comp_continuousOn ((continuous_apply k).comp_continuousOn (hc n)))
  have hcoops : ∀ k l, k ≠ l → ∀ x ∈ Ω, 0 ≤ cstar x k l := fun k l hkl x hx =>
    ge_of_tendsto ((hcstar k l).tendsto_at (subset_closure hx))
      (Eventually.of_forall fun n => hcoop n k l hkl x hx)
  have hunif : ∀ τ > 0, ∀ᶠ n in atTop, ∀ k l, ∀ x ∈ closure Ω, |c n x k l - cstar x k l| < τ :=
    fun τ hτ => eventually_all.2 fun k => eventually_all.2 fun l => by
      filter_upwards [Metric.tendstoUniformlyOn_iff.1 (hcstar k l) τ hτ] with n hn x hx
      have := hn x hx
      rwa [Real.dist_eq, abs_sub_comm] at this
  have hdk : ∀ δ > 0, ∀ᶠ n in atTop, ∀ k, d n k < δ := fun δ hδ => eventually_all.2 fun k =>
    (((continuous_apply k).tendsto (0 : Fin K → ℝ)).comp hd).eventually (gt_mem_nhds hδ)
  refine tendsto_of_bounds fun η hη => ?_
  obtain ⟨τ, hτ, d₀, hd₀, HL⟩ := sys_lower_bound hK hset hcs hp hp0 hcoops hΛ hMub hη
  obtain ⟨_, ⟨x₀, hx₀, rfl⟩, hlt, -⟩ := hM.exists_between (show M - η < M by linarith)
  obtain ⟨τ', hτ', d₀', hd₀', HU⟩ :=
    sys_upper_bound hK hset hcs hp hp0 hcoops hx₀ (hΛ x₀ hx₀) hη
  filter_upwards [hunif (min τ τ') (lt_min hτ hτ'), hdk (min d₀ d₀') (lt_min hd₀ hd₀')]
    with n hn hdn
  refine ⟨HL (c n) (hc n) (hcoop n) (fun k l x hx => ?_) (d n) (hd_pos n)
      (fun k => (hdn k).trans_le (min_le_left _ _)) _ (hlam1 n), ?_⟩
  · have := (abs_lt.1 (hn k l x (subset_closure hx))).2
    linarith [min_le_left τ τ']
  · have := HU (c n) (hc n) (hcoop n) (fun k l x hx => by
        have := (abs_lt.1 (hn k l x (subset_closure hx))).1
        linarith [min_le_right τ τ']) (d n) (hd_pos n)
      (fun k => (hdn k).trans_le (min_le_right _ _)) _ (hlam1 n)
    linarith

end ReactionDiffusionLib.LamLou.Internal.Ch03Sys

end
