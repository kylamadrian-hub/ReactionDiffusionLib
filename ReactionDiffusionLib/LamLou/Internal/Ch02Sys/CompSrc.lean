/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.LamLou.Internal.Ch02Sys.Picard

/-!
# The competition nonlinearity and its truncation (internal)

Lam–Lou §2.3, system (2.35). After division of the first equation by `τ`, the
competition system reads `(u_k)_t − a_kⁱʲ D_{ij} u_k − b_kⁱ D_i u_k = σ_k u_k (m − u_0 − u_1)`,
`k = 0, 1` (`σ_0 = 1/τ`, `σ_1 = 1`, `a_0 = (d₁/τ) I`, `a_1 = d₂ I`, Neumann boundary data). The
source is `compSrc σ m k X w = σ_k w_k (m(X) − w_0 − w_1)`; `IsCompSol` is `IsLipSysSol` with
this source.

The truncated source `compSrcClip R σ m` evaluates `compSrc` at `clip R w = max 0 (min w R)`.
It is jointly continuous (`continuousOn_compSrcClip`) and globally Lipschitz in `w` with
constant `σ (M + 4 R)` for `|m| ≤ M` (`compSrcClip_lip`), so `exists_lipSysSol` applies. The
one-variable facts used to remove the truncation: `compSrcClip` vanishes when `w_k = 0`
(`compSrcClip_update_zero`) and is `≤ 0` when `w_k = R ≥ m` (`compSrcClip_update_R_nonpos`).
Difference quotients `dq` turn these into the linear inequalities of `IsSrcSol.le_of_lin`.

## Main statements

* `ReactionDiffusionLib.LamLou.Internal.Ch02Sys.clip`
* `ReactionDiffusionLib.LamLou.Internal.Ch02Sys.compSrc`
* `ReactionDiffusionLib.LamLou.Internal.Ch02Sys.IsCompSol`
* `ReactionDiffusionLib.LamLou.Internal.Ch02Sys.compSrcClip_lip`
* `ReactionDiffusionLib.LamLou.Internal.Ch02Sys.dq_mul`
-/

@[expose] public section

noncomputable section

namespace ReactionDiffusionLib.LamLou.Internal.Ch02Sys

open Set Function

variable {N : ℕ}

/-- The truncation `max 0 (min s R)` to `[0, R]`. -/
def clip (R s : ℝ) : ℝ := max 0 (min s R)

theorem clip_nonneg (R s : ℝ) : 0 ≤ clip R s := le_max_left _ _

theorem clip_le {R : ℝ} (hR : 0 ≤ R) (s : ℝ) : clip R s ≤ R :=
  max_le hR (min_le_right _ _)

theorem clip_of_mem {R s : ℝ} (h0 : 0 ≤ s) (hR : s ≤ R) : clip R s = s := by
  unfold clip; rw [min_eq_left hR, max_eq_right h0]

@[simp] theorem clip_zero (R : ℝ) (hR : 0 ≤ R) : clip R 0 = 0 := clip_of_mem le_rfl hR

theorem clip_self {R : ℝ} (hR : 0 ≤ R) : clip R R = R := clip_of_mem hR le_rfl

theorem abs_clip_sub_le (R s s' : ℝ) : |clip R s - clip R s'| ≤ |s - s'| := by
  unfold clip
  have h1 : |max 0 (min s R) - max 0 (min s' R)| ≤ |min s R - min s' R| := by
    rw [max_comm 0, max_comm 0]; exact abs_max_sub_max_le_abs _ _ _
  have h2 : |min s R - min s' R| ≤ |s - s'| := by
    have := abs_min_sub_min_le_max s R s' R
    simpa using this
  exact h1.trans h2

theorem continuous_clip (R : ℝ) : Continuous (clip R) := by
  unfold clip; fun_prop

/-- The competition source `σ_k w_k (m(X) − w_0 − w_1)`. -/
def compSrc (σ : Fin 2 → ℝ) (m : EuclideanSpace ℝ (Fin N) × ℝ → ℝ) (k : Fin 2)
    (X : EuclideanSpace ℝ (Fin N) × ℝ) (w : Fin 2 → ℝ) : ℝ :=
  σ k * w k * (m X - w 0 - w 1)

/-- The truncated competition source. -/
def compSrcClip (R : ℝ) (σ : Fin 2 → ℝ) (m : EuclideanSpace ℝ (Fin N) × ℝ → ℝ) (k : Fin 2)
    (X : EuclideanSpace ℝ (Fin N) × ℝ) (w : Fin 2 → ℝ) : ℝ :=
  compSrc σ m k X (fun l => clip R (w l))

/-- **Solutions of the competition system** (2.35) in the source class. -/
def IsCompSol (Ω : Set (EuclideanSpace ℝ (Fin N)))
    (a : Fin 2 → EuclideanSpace ℝ (Fin N) × ℝ → Matrix (Fin N) (Fin N) ℝ)
    (b p : Fin 2 → EuclideanSpace ℝ (Fin N) × ℝ → EuclideanSpace ℝ (Fin N))
    (p0 : Fin 2 → EuclideanSpace ℝ (Fin N) × ℝ → ℝ) (σ : Fin 2 → ℝ)
    (m : EuclideanSpace ℝ (Fin N) × ℝ → ℝ) (s t : ℝ)
    (u : Fin 2 → EuclideanSpace ℝ (Fin N) × ℝ → ℝ) : Prop :=
  IsLipSysSol Ω a b p p0 (compSrc σ m) s t u

theorem compSrcClip_eq {R : ℝ} {σ : Fin 2 → ℝ} {m : EuclideanSpace ℝ (Fin N) × ℝ → ℝ}
    {k : Fin 2} {X : EuclideanSpace ℝ (Fin N) × ℝ} {w : Fin 2 → ℝ}
    (hw : ∀ l, 0 ≤ w l ∧ w l ≤ R) : compSrcClip R σ m k X w = compSrc σ m k X w := by
  unfold compSrcClip
  congr 1
  funext l
  exact clip_of_mem (hw l).1 (hw l).2

/-- `|x e − x' e'| ≤ |x − x'| E + R |e − e'|` for `|e| ≤ E`, `|x'| ≤ R`. -/
theorem abs_mul_sub_mul_le {x x' e e' E R : ℝ} (he : |e| ≤ E) (hx' : |x'| ≤ R) :
    |x * e - x' * e'| ≤ |x - x'| * E + R * |e - e'| := by
  have e1 : x * e - x' * e' = (x - x') * e + x' * (e - e') := by ring
  rw [e1]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul]
  gcongr

/-- **Lipschitz bound of the truncated source.** -/
theorem compSrcClip_lip {R M : ℝ} (hR : 0 ≤ R) {σ : Fin 2 → ℝ}
    {m : EuclideanSpace ℝ (Fin N) × ℝ → ℝ} (k : Fin 2) {X : EuclideanSpace ℝ (Fin N) × ℝ}
    (hm : |m X| ≤ M) (w w' : Fin 2 → ℝ) (V : ℝ) (hV : ∀ l, |w l - w' l| ≤ V) :
    |compSrcClip R σ m k X w - compSrcClip R σ m k X w'| ≤ |σ k| * (M + 4 * R) * V := by
  have hc : ∀ l, |clip R (w l) - clip R (w' l)| ≤ V := fun l =>
    (abs_clip_sub_le R _ _).trans (hV l)
  have hV0 : 0 ≤ V := (abs_nonneg _).trans (hV 0)
  have hM0 : 0 ≤ M := (abs_nonneg _).trans hm
  set e := m X - clip R (w 0) - clip R (w 1) with he
  set e' := m X - clip R (w' 0) - clip R (w' 1) with he'
  have heb : |e| ≤ M + 2 * R := by
    have h0 := clip_nonneg R (w 0)
    have h1 := clip_nonneg R (w 1)
    have h0' := clip_le hR (w 0)
    have h1' := clip_le hR (w 1)
    rw [abs_le] at hm ⊢
    constructor <;> linarith
  have hee : |e - e'| ≤ 2 * V := by
    have : e - e' = -(clip R (w 0) - clip R (w' 0)) - (clip R (w 1) - clip R (w' 1)) := by
      rw [he, he']; ring
    rw [this]
    refine (abs_sub _ _).trans ?_
    rw [abs_neg]
    linarith [hc 0, hc 1]
  have hx' : |clip R (w' k)| ≤ R := by
    rw [abs_of_nonneg (clip_nonneg _ _)]; exact clip_le hR _
  have key := abs_mul_sub_mul_le (x := clip R (w k)) (e' := e') heb hx'
  unfold compSrcClip compSrc
  have e2 : σ k * clip R (w k) * e - σ k * clip R (w' k) * e' =
      σ k * (clip R (w k) * e - clip R (w' k) * e') := by ring
  simp only [← he, ← he']
  rw [e2, abs_mul]
  have hσ := abs_nonneg (σ k)
  calc |σ k| * |clip R (w k) * e - clip R (w' k) * e'|
      ≤ |σ k| * (|clip R (w k) - clip R (w' k)| * (M + 2 * R) + R * |e - e'|) := by gcongr
    _ ≤ |σ k| * (V * (M + 2 * R) + R * (2 * V)) := by
        refine mul_le_mul_of_nonneg_left ?_ hσ
        have hMR : 0 ≤ M + 2 * R := by linarith
        have h1 := mul_le_mul_of_nonneg_right (hc k) hMR
        have h2 := mul_le_mul_of_nonneg_left hee hR
        linarith
    _ = |σ k| * (M + 4 * R) * V := by ring

/-- Joint continuity of the truncated source. -/
theorem continuousOn_compSrcClip {S : Set (EuclideanSpace ℝ (Fin N) × ℝ)} (R : ℝ)
    (σ : Fin 2 → ℝ) {m : EuclideanSpace ℝ (Fin N) × ℝ → ℝ} (hm : ContinuousOn m S) (k : Fin 2) :
    ContinuousOn (fun P : (EuclideanSpace ℝ (Fin N) × ℝ) × (Fin 2 → ℝ) =>
      compSrcClip R σ m k P.1 P.2) (S ×ˢ univ) := by
  have hmP : ContinuousOn (fun P : (EuclideanSpace ℝ (Fin N) × ℝ) × (Fin 2 → ℝ) => m P.1)
      (S ×ˢ univ) := hm.comp continuousOn_fst fun P hP => hP.1
  have hcl : ∀ l, Continuous (fun P : (EuclideanSpace ℝ (Fin N) × ℝ) × (Fin 2 → ℝ) =>
      clip R (P.2 l)) := fun l => (continuous_clip R).comp ((continuous_apply l).comp
        continuous_snd)
  unfold compSrcClip compSrc
  exact (continuousOn_const.mul (hcl k).continuousOn).mul
    ((hmP.sub (hcl 0).continuousOn).sub (hcl 1).continuousOn)

theorem compSrcClip_update_zero {R : ℝ} (hR : 0 ≤ R) (σ : Fin 2 → ℝ)
    (m : EuclideanSpace ℝ (Fin N) × ℝ → ℝ) (k : Fin 2) (X : EuclideanSpace ℝ (Fin N) × ℝ)
    (w : Fin 2 → ℝ) : compSrcClip R σ m k X (update w k 0) = 0 := by
  simp [compSrcClip, compSrc, clip_zero R hR]

theorem compSrcClip_update_R_nonpos {R : ℝ} (hR : 0 ≤ R) {σ : Fin 2 → ℝ}
    {m : EuclideanSpace ℝ (Fin N) × ℝ → ℝ} (k : Fin 2) (hσ : 0 ≤ σ k)
    {X : EuclideanSpace ℝ (Fin N) × ℝ} (hmR : m X ≤ R) (w : Fin 2 → ℝ) :
    compSrcClip R σ m k X (update w k R) ≤ 0 := by
  unfold compSrcClip compSrc
  simp only [update_self, clip_self hR]
  have hle : m X - clip R (update w k R 0) - clip R (update w k R 1) ≤ 0 := by
    obtain rfl | rfl : k = 0 ∨ k = 1 := by fin_cases k <;> simp
    · simp only [update_self, clip_self hR]
      have := clip_nonneg R (update w 0 R 1)
      linarith
    · simp only [update_self, clip_self hR]
      have := clip_nonneg R (update w 1 R 0)
      linarith
  exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hσ hR) hle

/-- Lipschitz bound in one coordinate. -/
theorem compSrcClip_update_lip {R M : ℝ} (hR : 0 ≤ R) {σ : Fin 2 → ℝ}
    {m : EuclideanSpace ℝ (Fin N) × ℝ → ℝ} (k : Fin 2) {X : EuclideanSpace ℝ (Fin N) × ℝ}
    (hm : |m X| ≤ M) (w : Fin 2 → ℝ) (x y : ℝ) :
    |compSrcClip R σ m k X (update w k x) - compSrcClip R σ m k X (update w k y)| ≤
      |σ k| * (M + 4 * R) * |x - y| := by
  refine compSrcClip_lip hR k hm _ _ _ fun l => ?_
  by_cases hl : l = k
  · subst hl; simp
  · simp [update_of_ne hl]

/-- The difference quotient `(f x − f y)/(x − y)` (`0` if `x = y`). -/
def dq (f : ℝ → ℝ) (x y : ℝ) : ℝ := if x = y then 0 else (f x - f y) / (x - y)

theorem dq_mul (f : ℝ → ℝ) (x y : ℝ) : f x - f y = dq f x y * (x - y) := by
  unfold dq
  split_ifs with h
  · subst h; simp
  · rw [div_mul_cancel₀ _ (sub_ne_zero.2 h)]

theorem abs_dq_le {f : ℝ → ℝ} {x y L : ℝ} (hL : 0 ≤ L) (hf : |f x - f y| ≤ L * |x - y|) :
    |dq f x y| ≤ L := by
  unfold dq
  split_ifs with h
  · simpa using hL
  · rw [abs_div, div_le_iff₀ (abs_pos.2 (sub_ne_zero.2 h))]
    exact hf

end ReactionDiffusionLib.LamLou.Internal.Ch02Sys

end
