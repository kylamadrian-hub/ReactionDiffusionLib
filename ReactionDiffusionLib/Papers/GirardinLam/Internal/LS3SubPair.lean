/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.Papers.GirardinLam.Internal.LVComparison
public import ReactionDiffusionLib.Papers.GirardinLam.Internal.RescaleSolOn

/-!
# The boundary profile as a sub-pair on a right half-line

Let `(U, V)` solve the wave system of
`F_{−δ} : (u, v) ↦ (u(1 − δ − u − av), rv(1 + 2δ − v − bu))` at speed `c_F` on `(−∞, 0)`, with
`U(0) = 0`, `0 ≤ U ≤ 1`, `V ≥ 0`, `V(0) + p ≥ 1`. With `ξ = x − X₀ − c_F(t − T)` put
`u̲ = U(min(ξ, 0))`, `v̄ = min(1, V(min(ξ, 0)) + p)`. If `ap ≤ δ` and
`2δV + p(2V + p + bU − 1) ≥ 0` on `(−∞, 0)`, then `(u̲, v̄)` is a generalized sub-pair of (1.1)
on `{t > T, x > X₀}`: the `u`-residual is `U(a(v̄ − V) − δ) ≤ U(ap − δ) ≤ 0` (for both values of
`v̄`, since `v̄ ≤ V + p`), the `v`-residual of `V + p` is `r[2δV + p(2V + p + bU − 1)]`; at the
kinks the touching functions are `0` and `1`. The comparison on the right half-line
(`lvClassical_ge_subPair_rightHalf`) then gives `u ≥ u̲` there, provided the order holds on
`x = X₀`.

## Main statements

* `lvClassical_ge_boundaryProfile`
-/

public section

namespace GirardinLam.Internal

open Set Filter Topology ReactionDiffusionLib ReactionDiffusionLib.Competition
  ReactionDiffusionLib.Comparison

variable {d r a b : ℝ} {u₀ v₀ : ℝ → ℝ} {u v : ℝ → ℝ → ℝ}

/-- `C^{2,1}` structure of `q ↦ F(q.2 − X₀ − c(q.1 − T))` on the set where the argument is
negative, for `F` with `F' = G`, `G' = H` on `(−∞, 0)`. -/
theorem hasC21_moving {F G H : ℝ → ℝ} {X₀ c T : ℝ} {O : Set (ℝ × ℝ)}
    (hO : ∀ q ∈ O, q.2 - X₀ - c * (q.1 - T) < 0)
    (hF : ∀ ξ < 0, HasDerivAt F (G ξ) ξ) (hG : ∀ ξ < 0, HasDerivAt G (H ξ) ξ)
    (hGc : Continuous G) (hHc : ContinuousOn H (Iio 0)) :
    HasC21 (fun q => F (q.2 - X₀ - c * (q.1 - T))) (fun q => G (q.2 - X₀ - c * (q.1 - T)) * -c)
      (fun q => G (q.2 - X₀ - c * (q.1 - T))) (fun q => H (q.2 - X₀ - c * (q.1 - T))) O := by
  have hξc : Continuous fun q : ℝ × ℝ => q.2 - X₀ - c * (q.1 - T) := by fun_prop
  refine ⟨fun q hq => ?_, fun q hq => ?_, fun q hq => ?_, ?_, ?_, ?_⟩
  · have hin : HasDerivAt (fun s => q.2 - X₀ - c * (s - T)) (-c) q.1 := by
      have := ((hasDerivAt_id q.1).sub_const T).const_mul c |>.const_sub (q.2 - X₀)
      exact this.congr_deriv (by simp)
    exact (hF _ (hO q hq)).comp q.1 hin
  · have hin : HasDerivAt (fun y => y - X₀ - c * (q.1 - T)) 1 q.2 :=
      ((hasDerivAt_id q.2).sub_const X₀).sub_const _
    exact ((hF _ (hO q hq)).comp q.2 hin).congr_deriv (mul_one _)
  · have hin : HasDerivAt (fun y => y - X₀ - c * (q.1 - T)) 1 q.2 :=
      ((hasDerivAt_id q.2).sub_const X₀).sub_const _
    exact ((hG _ (hO q hq)).comp q.2 hin).congr_deriv (mul_one _)
  · exact ((hGc.comp hξc).mul continuous_const).continuousOn
  · exact (hGc.comp hξc).continuousOn
  · exact hHc.comp hξc.continuousOn fun q hq => hO q hq

/-- **Boundary profile below the solution.** A solution with data in `[0,1]` lies above the moving
boundary profile on the right half-line `{x ≥ X₀}` from time `T` on, if the order holds on `x = X₀`.
-/
theorem lvClassical_ge_boundaryProfile (hd : 0 < d) (hr : 0 < r) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hu₀I : ∀ x, u₀ x ∈ Icc (0 : ℝ) 1) (hv₀I : ∀ x, v₀ x ∈ Icc (0 : ℝ) 1)
    (hsol : IsLVClassicalSolution d r a b u₀ v₀ u v) {δ cF p X₀ T : ℝ} (hT : 0 ≤ T)
    {U P V Q : ℝ → ℝ} (hUc : Continuous U) (hPc : Continuous P) (hVc : Continuous V)
    (hQc : Continuous Q) (hprof : IsLVDeltaSolOn d r a b (-δ) cF (Iio 0) U P V Q)
    (hU0 : U 0 = 0) (hUb : ∀ ξ ≤ 0, 0 ≤ U ξ ∧ U ξ ≤ 1) (hVnn : ∀ ξ ≤ 0, 0 ≤ V ξ)
    (hV1 : 1 ≤ V 0 + p) (hp : 0 ≤ p) (hap : a * p ≤ δ)
    (hpos : ∀ ξ < 0, 0 ≤ 2 * δ * V ξ + p * (2 * V ξ + p + b * U ξ - 1))
    (hbdry : ∀ t, T ≤ t → (∀ ξ ≤ 0, U ξ ≤ u t X₀) ∧ ∀ ξ ≤ 0, v t X₀ ≤ min 1 (V ξ + p)) :
    ∀ t, T ≤ t → ∀ x, X₀ ≤ x → U (min (x - X₀ - cF * (t - T)) 0) ≤ u t x := by
  have hmem := lvClassical_mem_Icc hd hr ha hb hu₀I hv₀I hsol
  set ξf : ℝ × ℝ → ℝ := fun q => q.2 - X₀ - cF * (q.1 - T) with hξf
  have hξc : Continuous ξf := by fun_prop
  set uS : ℝ × ℝ → ℝ := fun q => U (min (ξf q) 0) with huS
  set vS : ℝ × ℝ → ℝ := fun q => min 1 (V (min (ξf q) 0) + p) with hvS
  have huSc : Continuous uS := hUc.comp (hξc.min continuous_const)
  have hvSc : Continuous vS := continuous_const.min ((hVc.comp (hξc.min continuous_const)).add
    continuous_const)
  set D := openRightHalf T (fun _ => X₀) with hD
  have hDo : IsOpen D := isOpen_openRightHalf continuousOn_const
  set Om : Set (ℝ × ℝ) := D ∩ {q | ξf q < 0} with hOm
  have hOmo : IsOpen Om := hDo.inter (isOpen_lt hξc continuous_const)
  have huS0 : ∀ q, 0 ≤ uS q := fun q => (hUb _ (min_le_right _ _)).1
  have huS1 : ∀ q, uS q ≤ 1 := fun q => (hUb _ (min_le_right _ _)).2
  have hvS0 : ∀ q, 0 ≤ vS q := fun q =>
    le_min zero_le_one (add_nonneg (hVnn _ (min_le_right _ _)) hp)
  have hvS1 : ∀ q, vS q ≤ 1 := fun q => min_le_left _ _
  -- the `u`-component
  have hsubU : IsGenSubD 1 (fun _ => 0) (frozenV (lvR₁ a) vS) uS D := by
    refine ⟨huSc.continuousOn, fun q hq => ?_⟩
    by_cases hξ : ξf q < 0
    · refine ⟨Om, hOmo, ⟨hq, hξ⟩, inter_subset_left, fun q => U (ξf q), _, _, _,
        hasC21_moving (fun q hq => hq.2) (fun ξ hξ => (hprof ξ hξ).1)
          (fun ξ hξ => (hprof ξ hξ).2.1) hPc (by fun_prop),
        fun q' hq' => by
          simp only [huS, min_eq_left (show ξf q' < 0 from hq'.2).le]; exact le_rfl,
        by simp only [huS, min_eq_left hξ.le], ?_⟩
      simp only [parabolicOpD, frozenV, lvR₁]
      have hvle : vS q ≤ V (ξf q) + p := by
        simp only [hvS, min_eq_left hξ.le]; exact min_le_right _ _
      have hU := (hUb (ξf q) hξ.le).1
      have h1 : a * (vS q - V (ξf q)) ≤ δ := by
        have := mul_le_mul_of_nonneg_left (show vS q - V (ξf q) ≤ p by linarith) ha
        linarith
      have e : P (ξf q) * -cF - 1 * (-(cF * P (ξf q)) - U (ξf q) * (1 + -δ - U (ξf q) -
          a * V (ξf q))) - 0 * P (ξf q) - U (ξf q) * (1 - U (ξf q) - a * vS q) =
          U (ξf q) * (a * (vS q - V (ξf q)) - δ) := by ring
      rw [e]
      exact mul_nonpos_of_nonneg_of_nonpos hU (by linarith)
    · push Not at hξ
      have hq0 : uS q = 0 := by simp only [huS, min_eq_right hξ, hU0]
      refine ⟨D, hDo, hq, subset_rfl, fun _ => 0, _, _, _, hasC21_const 0 D,
        fun q' _ => huS0 q', hq0.symm, ?_⟩
      simp [parabolicOpD, frozenV, lvR₁]
  -- the `v`-component
  have hsupV : IsGenSuperD d (fun _ => 0) (frozenU (lvR₂ r b) uS) vS D := by
    refine ⟨hvSc.continuousOn, fun q hq => ?_⟩
    by_cases h1 : vS q = 1
    · refine ⟨D, hDo, hq, subset_rfl, fun _ => 1, _, _, _, hasC21_const 1 D,
        fun q' _ => hvS1 q', h1.symm, ?_⟩
      simp only [parabolicOpD, frozenU, lvR₂]
      have := mul_nonneg (mul_nonneg hr.le hb) (huS0 q)
      nlinarith
    · have hlt : V (min (ξf q) 0) + p < 1 := by
        by_contra hge
        push Not at hge
        exact h1 (min_eq_left hge)
      have hξ : ξf q < 0 := by
        by_contra hge
        push Not at hge
        rw [min_eq_right hge] at hlt
        linarith
      have hlt' : V (ξf q) + p < 1 := by rwa [min_eq_left hξ.le] at hlt
      refine ⟨Om, hOmo, ⟨hq, hξ⟩, inter_subset_left, fun q => V (ξf q) + p,
        fun q => Q (ξf q) * -cF, fun q => Q (ξf q),
        fun q => (-(cF * Q (ξf q)) - r * V (ξf q) * (1 - 2 * -δ - V (ξf q) - b * U (ξf q))) / d,
        ?_, fun q' hq' => by
          simp only [hvS, min_eq_left (show ξf q' < 0 from hq'.2).le]; exact min_le_right _ _,
        by simp only [hvS, min_eq_left hξ.le]; exact (min_eq_right hlt'.le).symm, ?_⟩
      · have h := hasC21_moving (O := Om) (X₀ := X₀) (c := cF) (T := T) (fun q hq => hq.2)
          (fun ξ hξ => (hprof ξ hξ).2.2.1) (fun ξ hξ => (hprof ξ hξ).2.2.2) hQc (by fun_prop)
        exact ⟨fun q hq => (h.hasDerivAt_t q hq).add_const p,
          fun q hq => (h.hasDerivAt_x q hq).add_const p, h.hasDerivAt_xx, h.continuousOn_t,
          h.continuousOn_x, h.continuousOn_xx⟩
      · simp only [parabolicOpD, frozenU, lvR₂]
        have huq : uS q = U (ξf q) := by simp only [huS, min_eq_left hξ.le]
        rw [huq]
        have e : Q (ξf q) * -cF - d * ((-(cF * Q (ξf q)) - r * V (ξf q) * (1 - 2 * -δ -
            V (ξf q) - b * U (ξf q))) / d) - 0 * Q (ξf q) -
            r * (V (ξf q) + p) * (1 - (V (ξf q) + p) - b * U (ξf q)) =
            r * (2 * δ * V (ξf q) + p * (2 * V (ξf q) + p + b * U (ξf q) - 1)) := by
          field_simp
          ring
        rw [e]
        exact mul_nonneg hr.le (hpos _ hξ)
  -- comparison on the right half-line
  intro t ht x hx
  have key := lvClassical_ge_subPair_rightHalf hd hr ha hb hu₀I hv₀I hsol hT
    (r₁ := fun _ => X₀) continuousOn_const (us := uS) (vs := vS) ⟨hsubU, hsupV⟩
    huSc.continuousOn hvSc.continuousOn
    ⟨1, fun q _ => ⟨abs_le.2 ⟨by linarith [huS0 q], huS1 q⟩,
      abs_le.2 ⟨by linarith [hvS0 q], hvS1 q⟩⟩⟩
    (fun q _ => ⟨huS0 q, hvS0 q⟩)
    (fun y hy => by
      have hξ : 0 ≤ ξf (T, y) := by simp only [hξf, sub_self, mul_zero]; linarith
      have h1 := hmem T hT y
      refine ⟨?_, ?_⟩
      · simp only [huS, min_eq_right hξ, hU0]; exact h1.1.1
      · simp only [hvS, min_eq_right hξ, min_eq_left hV1]; exact h1.2.2)
    (fun s hs => ⟨(hbdry s hs).1 _ (min_le_right _ _), (hbdry s hs).2 _ (min_le_right _ _)⟩)
    t ht x hx
  exact key.1

end GirardinLam.Internal

end
