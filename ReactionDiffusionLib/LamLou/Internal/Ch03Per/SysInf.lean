/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.LamLou.Internal.Ch03Per.SysTranslate
public import ReactionDiffusionLib.LamLou.Internal.Ch03Per.SysShift

/-!
# The period map of the system on tuples liftable for every exponent (internal)

In the context `SysContext` of Theorem 3.2.1 (`N ≥ 1`), let `Linf X k` be the initial values of
component `k` that are liftable on `(0, T)` for every exponent `q > N + 2`. Solutions of the
system do not depend on `q`, so the period map of the system maps `liftSys (Linf X)` into
itself (`sysPerInf_mem`, from `sysPer_mem`: the scalar homogeneous part by `Ch02Evol.liftOp_mem`
for every `q`, the source part by `src_mem_liftSet` for every `q`). This avoids the dependence
of the space `X` on `q` (as `Ch02Eig.exists_pos_periodic_eigvec` does by uniqueness of positive
eigenvectors, which is not available in the weak case of Theorem 3.2.1).

## Main statements

* `ReactionDiffusionLib.LamLou.Internal.Ch03Per.SysContext.Linf`
* `ReactionDiffusionLib.LamLou.Internal.Ch03Per.SysContext.svInf`
* `ReactionDiffusionLib.LamLou.Internal.Ch03Per.SysContext.sysPerInf_mem`
-/

@[expose] public section

noncomputable section

namespace ReactionDiffusionLib.LamLou.Internal.Ch03Per

open MeasureTheory Set Filter Topology
open ReactionDiffusionLib.LamLou.Internal.Ch02Evol ReactionDiffusionLib.LamLou.Internal.Ch02Eig

namespace SysContext

variable {N K : ℕ} {hN : 0 < N} {Ω : Set (EuclideanSpace ℝ (Fin N))} [CompactSpace (closure Ω)]
  {T : ℝ} {a : Fin K → EuclideanSpace ℝ (Fin N) × ℝ → Matrix (Fin N) (Fin N) ℝ}
  {b p : Fin K → EuclideanSpace ℝ (Fin N) × ℝ → EuclideanSpace ℝ (Fin N)}
  {p0 : Fin K → EuclideanSpace ℝ (Fin N) × ℝ → ℝ}
  {C : EuclideanSpace ℝ (Fin N) × ℝ → Matrix (Fin K) (Fin K) ℝ}

/-- Initial values of component `k` liftable on `(0, T)` for every exponent `q > N + 2`. -/
def Linf (X : SysContext hN Ω T a b p p0 C) (k : Fin K) : Submodule ℝ C(closure Ω, ℝ) :=
  ⨅ (q : ℝ) (_ : (N : ℝ) + 2 < q), liftSet Ω (X.β k) (X.γ k) q T

theorem mem_Linf (X : SysContext hN Ω T a b p p0 C) {k : Fin K} {y : C(closure Ω, ℝ)} :
    y ∈ X.Linf k ↔ ∀ q : ℝ, (N : ℝ) + 2 < q → y ∈ liftSet Ω (X.β k) (X.γ k) q T := by
  simp [Linf, Submodule.mem_iInf]

theorem hq₀ : (N : ℝ) + 2 < (N : ℝ) + 3 := by linarith

/-- The scalar solvers for the spaces `Linf X`. -/
theorem svInf (X : SysContext hN Ω T a b p p0 C) :
    SysSolvers Ω T (fun k => symmT (a k)) b (fun k => ptOf (X.β k)) (fun k => p0Of (X.γ k))
      X.Linf := by
  have Sv := X.hSv _ T hq₀ X.hT
  refine ⟨Sv.hZ, fun k => ?_⟩
  obtain ⟨Kh, hKh⟩ := Sv.hL k
  exact ⟨Kh, fun y hy => hKh y ((X.mem_Linf.1 hy) _ hq₀)⟩

/-- **The period map of the system maps `liftSys (Linf X)` into itself.** -/
theorem sysPerInf_mem (X : SysContext hN Ω T a b p p0 C) (y : liftSys X.Linf) :
    sysPer (X.base X.hT) X.svInf y ∈ liftSys X.Linf := by
  have hT := X.hT
  have hT2 : 0 < 2 * T := by linarith
  refine sysPer_mem (X.base hT) X.svInf (X.base hT2) (X.hSv _ (2 * T) hq₀ hT2)
    (fun k y hy => liftSet_mono (X.hS k _ T hq₀ hT).hΩ hT (by linarith)
      ((X.mem_Linf.1 hy) _ hq₀)) ?_ ?_ y
  · intro k y hy h hh hh0
    have hc : ContinuousOn (fun x : EuclideanSpace ℝ (Fin N) => h (x, T)) (closure Ω) :=
      hh.cont.comp (continuous_id.prodMk continuous_const).continuousOn
        fun x hx => ⟨hx, hT.le, by linarith⟩
    refine ⟨⟨fun x => h (x, T), hc.comp_continuous continuous_subtype_val fun x => x.2⟩,
      X.mem_Linf.2 fun q hq => ?_, fun x => rfl⟩
    have hyq := (X.mem_Linf.1 hy) q hq
    have hmem := liftOp_mem (X.hS k q T hq hT) (X.hS k q (2 * T) hq hT2) (X.hβper k)
      (X.hγper k) ⟨y, hyq⟩
    have e : liftOp (X.hS k q T hq hT) ⟨y, hyq⟩ =
        ⟨fun x => h (x, T), hc.comp_continuous continuous_subtype_val fun x => x.2⟩ := by
      ext x
      exact liftOp_apply (X.hS k q T hq hT) ⟨y, hyq⟩ (hh.mono_right (by linarith)).isEvolSol
        hh0 x
    rwa [e] at hmem
  · intro k F z hF hz hz0
    have hc : ContinuousOn (fun x : EuclideanSpace ℝ (Fin N) => z (x, T)) (closure Ω) :=
      hz.cont.comp (continuous_id.prodMk continuous_const).continuousOn
        fun x hx => ⟨hx, hT.le, by linarith⟩
    refine ⟨⟨fun x => z (x, T), hc.comp_continuous continuous_subtype_val fun x => x.2⟩,
      X.mem_Linf.2 fun q hq => ?_, fun x => rfl⟩
    obtain ⟨w, hw, hwe⟩ := src_mem_liftSet (X.hS k q T hq hT) (X.hS k q (2 * T) hq hT2)
      (X.hβper k) (X.hγper k) hF hz hz0
    have e : w = ⟨fun x => z (x, T), hc.comp_continuous continuous_subtype_val fun x => x.2⟩ := by
      ext x; exact hwe x
    rwa [e] at hw

end SysContext

end ReactionDiffusionLib.LamLou.Internal.Ch03Per

end
