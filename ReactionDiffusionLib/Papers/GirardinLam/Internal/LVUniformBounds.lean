/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.Papers.GirardinLam.Internal.HalfTimeEstimates
public import ReactionDiffusionLib.Papers.GirardinLam.Internal.LVComparison

/-!
# Uniform interior estimates for classical Lotka–Volterra solutions

For a classical solution with data in `[0, 1]`, the cut-offs `ψu`, `ψu_x`, `ψu_xx` (and the same
for `v`), `ψ(t) = smoothTransition(t − 5/2)`, are uniformly continuous and bounded on `ℝ²`; they
equal `u`, `u_x`, `u_xx` for `t ≥ 7/2`. Three levels of `HalfTimeEstimates`: Lipschitz bounds for
`u, v` (`t ≥ 3/2`), for `u_x, v_x` (`t ≥ 5/2`), uniform continuity.

## Main definitions

* `LipX f s`, `BddX f s`: uniform Lipschitz bound in space, uniform bound, for `t ≥ s`.

## Main statements

* `lvClassical_uniform`
-/

@[expose] public section

namespace GirardinLam.Internal

/-- Uniform Lipschitz bound in space for `t ≥ s`. -/
def LipX (f : ℝ → ℝ → ℝ) (s : ℝ) : Prop :=
  ∃ L : ℝ, 0 ≤ L ∧ ∀ τ, s ≤ τ → ∀ x y, |f τ x - f τ y| ≤ L * |x - y|

/-- Uniform bound for `t ≥ s`. -/
def BddX (f : ℝ → ℝ → ℝ) (s : ℝ) : Prop :=
  ∃ B : ℝ, 0 ≤ B ∧ ∀ τ, s ≤ τ → ∀ x, |f τ x| ≤ B

end GirardinLam.Internal

end

public section

namespace GirardinLam.Internal

open Set Filter Topology Real Function ReactionDiffusionLib ReactionDiffusionLib.Competition

variable {f g : ℝ → ℝ → ℝ} {s : ℝ}

theorem LipX.mono {s' : ℝ} (h : LipX f s) (hs : s ≤ s') : LipX f s' := by
  obtain ⟨L, hL, h⟩ := h
  exact ⟨L, hL, fun τ hτ => h τ (hs.trans hτ)⟩

theorem BddX.mono {s' : ℝ} (h : BddX f s) (hs : s ≤ s') : BddX f s' := by
  obtain ⟨B, hB, h⟩ := h
  exact ⟨B, hB, fun τ hτ => h τ (hs.trans hτ)⟩

theorem LipX.add (hf : LipX f s) (hg : LipX g s) : LipX (fun τ x => f τ x + g τ x) s := by
  obtain ⟨L₁, h1, hf⟩ := hf
  obtain ⟨L₂, h2, hg⟩ := hg
  refine ⟨L₁ + L₂, by positivity, fun τ hτ x y => ?_⟩
  calc _ = |(f τ x - f τ y) + (g τ x - g τ y)| := by ring_nf
    _ ≤ |f τ x - f τ y| + |g τ x - g τ y| := abs_add_le _ _
    _ ≤ L₁ * |x - y| + L₂ * |x - y| := add_le_add (hf τ hτ x y) (hg τ hτ x y)
    _ = (L₁ + L₂) * |x - y| := by ring

theorem LipX.const_mul (hf : LipX f s) (c : ℝ) : LipX (fun τ x => c * f τ x) s := by
  obtain ⟨L, hL, hf⟩ := hf
  refine ⟨|c| * L, by positivity, fun τ hτ x y => ?_⟩
  rw [← mul_sub, abs_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left (hf τ hτ x y) (abs_nonneg c)

theorem lipX_const (c : ℝ) : LipX (fun _ _ => c) s :=
  ⟨0, le_rfl, fun τ _ x y => by simp⟩

theorem LipX.sub (hf : LipX f s) (hg : LipX g s) : LipX (fun τ x => f τ x - g τ x) s := by
  have := hf.add (hg.const_mul (-1))
  obtain ⟨L, hL, h⟩ := this
  exact ⟨L, hL, fun τ hτ x y => by have := h τ hτ x y; ring_nf at this ⊢; linarith⟩

theorem LipX.mul (hf : LipX f s) (hg : LipX g s) (hbf : BddX f s) (hbg : BddX g s) :
    LipX (fun τ x => f τ x * g τ x) s := by
  obtain ⟨L₁, h1, hf⟩ := hf
  obtain ⟨L₂, h2, hg⟩ := hg
  obtain ⟨B₁, hB1, hbf⟩ := hbf
  obtain ⟨B₂, hB2, hbg⟩ := hbg
  refine ⟨B₁ * L₂ + B₂ * L₁, by positivity, fun τ hτ x y => ?_⟩
  have e : f τ x * g τ x - f τ y * g τ y = f τ x * (g τ x - g τ y) + g τ y * (f τ x - f τ y) := by
    ring
  rw [e]
  calc _ ≤ |f τ x * (g τ x - g τ y)| + |g τ y * (f τ x - f τ y)| := abs_add_le _ _
    _ = |f τ x| * |g τ x - g τ y| + |g τ y| * |f τ x - f τ y| := by rw [abs_mul, abs_mul]
    _ ≤ B₁ * (L₂ * |x - y|) + B₂ * (L₁ * |x - y|) :=
        add_le_add (mul_le_mul (hbf τ hτ x) (hg τ hτ x y) (abs_nonneg _) hB1)
          (mul_le_mul (hbg τ hτ y) (hf τ hτ x y) (abs_nonneg _) hB2)
    _ = (B₁ * L₂ + B₂ * L₁) * |x - y| := by ring

theorem BddX.add (hf : BddX f s) (hg : BddX g s) : BddX (fun τ x => f τ x + g τ x) s := by
  obtain ⟨B₁, h1, hf⟩ := hf
  obtain ⟨B₂, h2, hg⟩ := hg
  exact ⟨B₁ + B₂, by positivity, fun τ hτ x =>
    (abs_add_le _ _).trans (add_le_add (hf τ hτ x) (hg τ hτ x))⟩

theorem BddX.const_mul (hf : BddX f s) (c : ℝ) : BddX (fun τ x => c * f τ x) s := by
  obtain ⟨B, hB, hf⟩ := hf
  exact ⟨|c| * B, by positivity, fun τ hτ x => by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hf τ hτ x) (abs_nonneg c)⟩

theorem bddX_const (c : ℝ) : BddX (fun _ _ => c) s := ⟨|c|, abs_nonneg c, fun _ _ _ => le_rfl⟩

theorem BddX.sub (hf : BddX f s) (hg : BddX g s) : BddX (fun τ x => f τ x - g τ x) s := by
  obtain ⟨B, hB, h⟩ := hf.add (hg.const_mul (-1))
  exact ⟨B, hB, fun τ hτ x => by have := h τ hτ x; ring_nf at this ⊢; linarith⟩

theorem BddX.mul (hf : BddX f s) (hg : BddX g s) : BddX (fun τ x => f τ x * g τ x) s := by
  obtain ⟨B₁, h1, hf⟩ := hf
  obtain ⟨B₂, h2, hg⟩ := hg
  exact ⟨B₁ * B₂, by positivity, fun τ hτ x => by
    rw [abs_mul]; exact mul_le_mul (hf τ hτ x) (hg τ hτ x) (abs_nonneg _) h1⟩

/-- A derivative is bounded by a Lipschitz constant. -/
theorem bddX_of_lipX {fx : ℝ → ℝ → ℝ} (hf : LipX f s)
    (hd : ∀ τ, s ≤ τ → ∀ x, HasDerivAt (f τ) (fx τ x) x) : BddX fx s := by
  obtain ⟨L, hL, hf⟩ := hf
  refine ⟨L, hL, fun τ hτ x => ?_⟩
  have h := (hd τ hτ x).le_of_lip' hL (Eventually.of_forall fun y => by
    rw [Real.norm_eq_abs, Real.norm_eq_abs]
    exact hf τ hτ y x)
  rwa [Real.norm_eq_abs] at h

variable {d r a b : ℝ} {u₀ v₀ : ℝ → ℝ} {u v : ℝ → ℝ → ℝ}

/-- **Uniform estimates** for a classical solution with data in `[0, 1]`: with
`ψ = cutψ (5/2)`, the functions `ψu, ψu_x, ψu_xx, ψv, ψv_x, ψv_xx` are uniformly continuous on
`ℝ²` and bounded. -/
theorem lvClassical_uniform (hd : 0 < d) (hr : 0 < r) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hu₀I : ∀ x, u₀ x ∈ Icc (0 : ℝ) 1) (hv₀I : ∀ x, v₀ x ∈ Icc (0 : ℝ) 1)
    (hsol : IsLVClassicalSolution d r a b u₀ v₀ u v) :
    UniformContinuous (uncurry fun τ x => cutψ (5 / 2) τ * u τ x) ∧
    UniformContinuous (uncurry fun τ x => cutψ (5 / 2) τ * deriv (u τ) x) ∧
    UniformContinuous (uncurry fun τ x => cutψ (5 / 2) τ * deriv (deriv (u τ)) x) ∧
    UniformContinuous (uncurry fun τ x => cutψ (5 / 2) τ * v τ x) ∧
    UniformContinuous (uncurry fun τ x => cutψ (5 / 2) τ * deriv (v τ) x) ∧
    UniformContinuous (uncurry fun τ x => cutψ (5 / 2) τ * deriv (deriv (v τ)) x) ∧
    ∃ B : ℝ, ∀ τ x, |cutψ (5 / 2) τ * u τ x| ≤ B ∧ |cutψ (5 / 2) τ * deriv (u τ) x| ≤ B ∧
      |cutψ (5 / 2) τ * deriv (deriv (u τ)) x| ≤ B ∧ |cutψ (5 / 2) τ * v τ x| ≤ B ∧
      |cutψ (5 / 2) τ * deriv (v τ) x| ≤ B ∧ |cutψ (5 / 2) τ * deriv (deriv (v τ)) x| ≤ B := by
  have hmem := lvClassical_mem_Icc hd hr ha hb hu₀I hv₀I hsol
  obtain ⟨C, hC0, hC⟩ := exists_cutψ'_bound
  obtain ⟨-, -, hu, hv, -, -, heq⟩ := hsol
  -- data
  set uT : ℝ → ℝ → ℝ := fun τ x => deriv (fun s => u s x) τ
  set uX : ℝ → ℝ → ℝ := fun τ x => deriv (u τ) x
  set uXX : ℝ → ℝ → ℝ := fun τ x => deriv (deriv (u τ)) x
  set vT : ℝ → ℝ → ℝ := fun τ x => deriv (fun s => v s x) τ
  set vX : ℝ → ℝ → ℝ := fun τ x => deriv (v τ) x
  set vXX : ℝ → ℝ → ℝ := fun τ x => deriv (deriv (v τ)) x
  set gu : ℝ → ℝ → ℝ := fun τ x => u τ x * (1 - u τ x - a * v τ x)
  set gv : ℝ → ℝ → ℝ := fun τ x => r * v τ x * (1 - v τ x - b * u τ x)
  set Q := Ioi (0 : ℝ) ×ˢ (univ : Set ℝ)
  have hQ : ∀ τ, 0 < τ → ∀ x, (τ, x) ∈ Q := fun τ hτ x => ⟨hτ, trivial⟩
  obtain ⟨hdu, cu, cuT₀, cuX₀, cuXX₀⟩ := hu
  obtain ⟨hdv, cv, cvT₀, cvX₀, cvXX₀⟩ := hv
  have cuT : ContinuousOn (uncurry uT) Q := cuT₀
  have cuX : ContinuousOn (uncurry uX) Q := cuX₀
  have cuXX : ContinuousOn (uncurry uXX) Q := cuXX₀
  have cvT : ContinuousOn (uncurry vT) Q := cvT₀
  have cvX : ContinuousOn (uncurry vX) Q := cvX₀
  have cvXX : ContinuousOn (uncurry vXX) Q := cvXX₀
  have huT : ∀ τ, 0 < τ → ∀ x, HasDerivAt (fun τ => u τ x) (uT τ x) τ := fun τ hτ x =>
    (hdu (τ, x) (hQ τ hτ x)).1.hasDerivAt
  have huX : ∀ τ, 0 < τ → ∀ x, HasDerivAt (u τ) (uX τ x) x := fun τ hτ x =>
    (hdu (τ, x) (hQ τ hτ x)).2.1.hasDerivAt
  have huXX : ∀ τ, 0 < τ → ∀ x, HasDerivAt (uX τ) (uXX τ x) x := fun τ hτ x =>
    (hdu (τ, x) (hQ τ hτ x)).2.2.hasDerivAt
  have hvT : ∀ τ, 0 < τ → ∀ x, HasDerivAt (fun τ => v τ x) (vT τ x) τ := fun τ hτ x =>
    (hdv (τ, x) (hQ τ hτ x)).1.hasDerivAt
  have hvX : ∀ τ, 0 < τ → ∀ x, HasDerivAt (v τ) (vX τ x) x := fun τ hτ x =>
    (hdv (τ, x) (hQ τ hτ x)).2.1.hasDerivAt
  have hvXX : ∀ τ, 0 < τ → ∀ x, HasDerivAt (vX τ) (vXX τ x) x := fun τ hτ x =>
    (hdv (τ, x) (hQ τ hτ x)).2.2.hasDerivAt
  have cgu : ContinuousOn (uncurry gu) Q := cu.mul ((continuousOn_const.sub cu).sub
    (continuousOn_const.mul cv))
  have cgv : ContinuousOn (uncurry gv) Q := (continuousOn_const.mul cv).mul
    ((continuousOn_const.sub cv).sub (continuousOn_const.mul cu))
  have hequ : ∀ τ, 0 < τ → ∀ x, uT τ x = 1 * uXX τ x + gu τ x := fun τ hτ x => by
    have := (heq τ hτ x).1; simp only [uT, uXX, gu]; linarith
  have heqv : ∀ τ, 0 < τ → ∀ x, vT τ x = d * vXX τ x + gv τ x := fun τ hτ x => by
    have := (heq τ hτ x).2; simp only [vT, vXX, gv]; linarith
  have hu1 : ∀ τ, 0 < τ → ∀ x, |u τ x| ≤ 1 := fun τ hτ x => by
    have h := hmem τ hτ.le x; exact abs_le.2 ⟨by linarith [h.1.1], h.1.2⟩
  have hv1 : ∀ τ, 0 < τ → ∀ x, |v τ x| ≤ 1 := fun τ hτ x => by
    have h := hmem τ hτ.le x; exact abs_le.2 ⟨by linarith [h.2.1], h.2.2⟩
  have hgu : ∀ τ, 0 < τ → ∀ x, |gu τ x| ≤ 1 + a := fun τ hτ x => by
    have h := hmem τ hτ.le x
    have h1 : |1 - u τ x - a * v τ x| ≤ 1 + a := by
      have := mul_le_mul_of_nonneg_left h.2.2 ha
      have := mul_nonneg ha h.2.1
      rw [abs_le]; constructor <;> linarith [h.1.1, h.1.2]
    simp only [gu]; rw [abs_mul]
    exact (mul_le_mul (hu1 τ hτ x) h1 (abs_nonneg _) zero_le_one).trans (by linarith)
  have hgv : ∀ τ, 0 < τ → ∀ x, |gv τ x| ≤ r * (1 + b) := fun τ hτ x => by
    have h := hmem τ hτ.le x
    have h1 : |1 - v τ x - b * u τ x| ≤ 1 + b := by
      have := mul_le_mul_of_nonneg_left h.1.2 hb
      have := mul_nonneg hb h.1.1
      rw [abs_le]; constructor <;> linarith [h.2.1, h.2.2]
    simp only [gv]; rw [abs_mul, abs_mul, abs_of_pos hr, mul_assoc]
    exact mul_le_mul_of_nonneg_left
      ((mul_le_mul (hv1 τ hτ x) h1 (abs_nonneg _) zero_le_one).trans (by linarith)) hr.le
  have h1a : (0 : ℝ) ≤ 1 + a := by linarith
  have hrb : 0 ≤ r * (1 + b) := by positivity
  -- level 1
  have L1u : LipX u (3 / 2) := ⟨_, by positivity, fun τ hτ x y =>
    halfTime_lipschitz (s := 1 / 2) one_pos (by norm_num) cu cuT cuX cuXX cgu huT huX huXX hu1 hgu
      hequ zero_le_one h1a hC τ (by linarith) x y⟩
  have L1v : LipX v (3 / 2) := ⟨_, by positivity, fun τ hτ x y =>
    halfTime_lipschitz (s := 1 / 2) hd (by norm_num) cv cvT cvX cvXX cgv hvT hvX hvXX hv1 hgv
      heqv zero_le_one hrb hC τ (by linarith) x y⟩
  have B0u : BddX u (3 / 2) := ⟨1, zero_le_one, fun τ hτ x => hu1 τ (by linarith) x⟩
  have B0v : BddX v (3 / 2) := ⟨1, zero_le_one, fun τ hτ x => hv1 τ (by linarith) x⟩
  have Lgu : LipX gu (3 / 2) :=
    L1u.mul (((lipX_const 1).sub L1u).sub (L1v.const_mul a)) B0u
      (((bddX_const 1).sub B0u).sub (B0v.const_mul a))
  have Lgv : LipX gv (3 / 2) := by
    have := (L1v.const_mul r).mul (((lipX_const 1).sub L1v).sub (L1u.const_mul b))
      (B0v.const_mul r) (((bddX_const 1).sub B0v).sub (B0u.const_mul b))
    exact this
  -- level 2
  obtain ⟨Lu, hLu, L1u'⟩ := L1u
  obtain ⟨Lv, hLv, L1v'⟩ := L1v
  obtain ⟨Lgu', hLgu', Lgu''⟩ := Lgu
  obtain ⟨Lgv', hLgv', Lgv''⟩ := Lgv
  have L2u : LipX uX (5 / 2) := ⟨_, by positivity, fun τ hτ x y =>
    halfTime_wx_lipschitz (s := 3 / 2) one_pos (by norm_num) cu cuT cuX cuXX cgu huT huX huXX
      hu1 hgu hequ zero_le_one h1a hC hLgu' hLu Lgu'' L1u' τ (by linarith) x y⟩
  have L2v : LipX vX (5 / 2) := ⟨_, by positivity, fun τ hτ x y =>
    halfTime_wx_lipschitz (s := 3 / 2) hd (by norm_num) cv cvT cvX cvXX cgv hvT hvX hvXX
      hv1 hgv heqv zero_le_one hrb hC hLgv' hLv Lgv'' L1v' τ (by linarith) x y⟩
  have B1u : BddX uX (3 / 2) := bddX_of_lipX ⟨Lu, hLu, L1u'⟩
    fun τ hτ x => huX τ (by linarith) x
  have B1v : BddX vX (3 / 2) := bddX_of_lipX ⟨Lv, hLv, L1v'⟩
    fun τ hτ x => hvX τ (by linarith) x
  -- level 3: space derivatives of the reactions
  set gux : ℝ → ℝ → ℝ := fun τ x =>
    uX τ x * (1 - u τ x - a * v τ x) + u τ x * (-uX τ x - a * vX τ x)
  set gvx : ℝ → ℝ → ℝ := fun τ x =>
    r * vX τ x * (1 - v τ x - b * u τ x) + r * v τ x * (-vX τ x - b * uX τ x)
  have hgux : ∀ τ, 0 < τ → ∀ x, HasDerivAt (gu τ) (gux τ x) x := fun τ hτ x => by
    have := (huX τ hτ x).mul (((huX τ hτ x).const_sub 1).sub ((hvX τ hτ x).const_mul a))
    exact this.congr_deriv (by simp only [gux, Pi.sub_apply])
  have hgvx : ∀ τ, 0 < τ → ∀ x, HasDerivAt (gv τ) (gvx τ x) x := fun τ hτ x => by
    have := ((hvX τ hτ x).const_mul r).mul (((hvX τ hτ x).const_sub 1).sub
      ((huX τ hτ x).const_mul b))
    exact this.congr_deriv (by simp only [gvx, Pi.sub_apply])
  have L1u5 : LipX u (5 / 2) := (show LipX u (3 / 2) from ⟨Lu, hLu, L1u'⟩).mono (by norm_num)
  have L1v5 : LipX v (5 / 2) := (show LipX v (3 / 2) from ⟨Lv, hLv, L1v'⟩).mono (by norm_num)
  have B0u5 := B0u.mono (show (3 : ℝ) / 2 ≤ 5 / 2 by norm_num)
  have B0v5 := B0v.mono (show (3 : ℝ) / 2 ≤ 5 / 2 by norm_num)
  have B1u5 := B1u.mono (show (3 : ℝ) / 2 ≤ 5 / 2 by norm_num)
  have B1v5 := B1v.mono (show (3 : ℝ) / 2 ≤ 5 / 2 by norm_num)
  have Lgux : LipX gux (5 / 2) :=
    (L2u.mul (((lipX_const 1).sub L1u5).sub (L1v5.const_mul a)) B1u5
      (((bddX_const 1).sub B0u5).sub (B0v5.const_mul a))).add
    (L1u5.mul (((lipX_const 0).sub L2u).sub (L2v.const_mul a)) B0u5
      (((bddX_const 0).sub B1u5).sub (B1v5.const_mul a)) |> fun h => by
        obtain ⟨L, hL, h⟩ := h
        exact ⟨L, hL, fun τ hτ x y => by have := h τ hτ x y; ring_nf at this ⊢; linarith⟩)
  have Lgvx : LipX gvx (5 / 2) :=
    ((L2v.const_mul r).mul (((lipX_const 1).sub L1v5).sub (L1u5.const_mul b))
      (B1v5.const_mul r) (((bddX_const 1).sub B0v5).sub (B0u5.const_mul b))).add
    ((L1v5.const_mul r).mul (((lipX_const 0).sub L2v).sub (L2u.const_mul b))
      (B0v5.const_mul r) (((bddX_const 0).sub B1v5).sub (B1u5.const_mul b)) |> fun h => by
        obtain ⟨L, hL, h⟩ := h
        exact ⟨L, hL, fun τ hτ x y => by have := h τ hτ x y; ring_nf at this ⊢; linarith⟩)
  obtain ⟨Lgx, hLgx, Lgux'⟩ := Lgux
  obtain ⟨Lgvx', hLgvx', Lgvx''⟩ := Lgvx
  obtain ⟨Kwu, hKwu, L2u'⟩ := L2u
  obtain ⟨Kwv, hKwv, L2v'⟩ := L2v
  have Lgu5 : ∀ τ, 5 / 2 ≤ τ → ∀ x y, |gu τ x - gu τ y| ≤ Lgu' * |x - y| := fun τ hτ =>
    Lgu'' τ (by linarith)
  have Lgv5 : ∀ τ, 5 / 2 ≤ τ → ∀ x y, |gv τ x - gv τ y| ≤ Lgv' * |x - y| := fun τ hτ =>
    Lgv'' τ (by linarith)
  have Lu5 : ∀ τ, 5 / 2 ≤ τ → ∀ x y, |u τ x - u τ y| ≤ Lu * |x - y| := fun τ hτ =>
    L1u' τ (by linarith)
  have Lv5 : ∀ τ, 5 / 2 ≤ τ → ∀ x y, |v τ x - v τ y| ≤ Lv * |x - y| := fun τ hτ =>
    L1v' τ (by linarith)
  obtain ⟨uc1, uc2, uc3, ub2, ub3⟩ := halfTime_uniformContinuous (s := 5 / 2) one_pos
    (by norm_num) cu cuT cuX cuXX cgu huT huX huXX hgux hu1 hgu hequ zero_le_one h1a hC
    hLgu' hLu hLgx hKwu Lgu5 Lu5 Lgux' L2u'
  obtain ⟨vc1, vc2, vc3, vb2, vb3⟩ := halfTime_uniformContinuous (s := 5 / 2) hd
    (by norm_num) cv cvT cvX cvXX cgv hvT hvX hvXX hgvx hv1 hgv heqv zero_le_one hrb hC
    hLgv' hLv hLgvx' hKwv Lgv5 Lv5 Lgvx'' L2v'
  refine ⟨uc1, uc2, uc3, vc1, vc2, vc3, ?_⟩
  set B1 := ((1 : ℝ) + 2 * ((1 + a) + C * 1)) / √(π * 1)
  set B2 := ((1 : ℝ) + 2 * ((1 + a) + C * 1)) / √(π * 1) + 2 * (Lgu' + C * Lu)
  set B3 := ((1 : ℝ) + 2 * (r * (1 + b) + C * 1)) / √(π * d)
  set B4 := (((1 : ℝ) + 2 * (r * (1 + b) + C * 1)) / √(π * d) + 2 * (Lgv' + C * Lv)) / √(π * d)
  refine ⟨max (max 1 (max B1 (B2 / √(π * 1)))) (max B3 B4), fun τ x => ?_⟩
  have hu1' : |cutψ (5 / 2) τ * u τ x| ≤ 1 := cutoff_abs_le1 hu1 (by norm_num) zero_le_one τ x
  have hv1' : |cutψ (5 / 2) τ * v τ x| ≤ 1 := cutoff_abs_le1 hv1 (by norm_num) zero_le_one τ x
  refine ⟨hu1'.trans ?_, (ub2 τ x).trans ?_, (ub3 τ x).trans ?_, hv1'.trans ?_,
    (vb2 τ x).trans ?_, (vb3 τ x).trans ?_⟩
  · exact (le_max_left _ _).trans (le_max_left _ _)
  · exact ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_left _ _)
  · exact ((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_left _ _)
  · exact (le_max_left _ _).trans (le_max_left _ _)
  · exact (le_max_left _ _).trans (le_max_right _ _)
  · exact (le_max_right _ _).trans (le_max_right _ _)

end GirardinLam.Internal

end
