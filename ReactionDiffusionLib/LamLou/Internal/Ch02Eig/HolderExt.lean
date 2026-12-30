/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import Mathlib.Analysis.MeanInequalitiesPow
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import Mathlib.Topology.MetricSpace.Pseudo.Lemmas

/-!
# Extension of boundary coefficients, Lipschitz in `x` and Hölder in `t` (internal)

`exists_holderExt`: a bounded `T`-periodic function `g` on `F × ℝ` with
`|g(x, t) − g(y, s)| ≤ L (dist x y + |t − s|^θ)` (`θ ∈ (0, 1]`) extends to `E × ℝ` with the
same bound, the same constants and the same period. Construction: McShane's infimum
`inf_{(z, s) ∈ F × ℝ} (g(z, s) + L (dist x z + |t − s|^θ))` for the metric
`dist x y + |t − s|^θ`, truncated to `[−B, B]`.

## References

* E. J. McShane, *Extension of range of functions*, Bull. Amer. Math. Soc. 40 (1934), 837–842.
-/

@[expose] public section

noncomputable section

namespace ReactionDiffusionLib.LamLou.Internal.Ch02Eig

open Set

variable {E : Type*} [PseudoMetricSpace E]

/-- The snowflake-type distance `dist x y + |t − s|^θ` on `E × ℝ`. -/
def hdist (θ : ℝ) (X Y : E × ℝ) : ℝ := dist X.1 Y.1 + |X.2 - Y.2| ^ θ

theorem hdist_nonneg (θ : ℝ) (X Y : E × ℝ) : 0 ≤ hdist θ X Y :=
  add_nonneg dist_nonneg (Real.rpow_nonneg (abs_nonneg _) _)

theorem hdist_self {θ : ℝ} (hθ : 0 < θ) (X : E × ℝ) : hdist θ X X = 0 := by
  simp [hdist, Real.zero_rpow hθ.ne']

theorem hdist_comm (θ : ℝ) (X Y : E × ℝ) : hdist θ X Y = hdist θ Y X := by
  simp [hdist, dist_comm, abs_sub_comm]

theorem hdist_triangle {θ : ℝ} (hθ : 0 ≤ θ) (hθ1 : θ ≤ 1) (X Y Z : E × ℝ) :
    hdist θ X Z ≤ hdist θ X Y + hdist θ Y Z := by
  have h1 := dist_triangle X.1 Y.1 Z.1
  have h2 : |X.2 - Z.2| ^ θ ≤ |X.2 - Y.2| ^ θ + |Y.2 - Z.2| ^ θ :=
    (Real.rpow_le_rpow (abs_nonneg _) (abs_sub_le _ _ _) hθ).trans
      (Real.rpow_add_le_add_rpow (abs_nonneg _) (abs_nonneg _) hθ hθ1)
  simp only [hdist]
  linarith

/-- A function with modulus `L · hdist θ` on a set is continuous there (`θ > 0`). -/
theorem continuousOn_of_hdist {F : Type*} [SeminormedAddCommGroup F] {S : Set (E × ℝ)}
    {f : E × ℝ → F} {L θ : ℝ} (hθ : 0 < θ)
    (hf : ∀ X ∈ S, ∀ Y ∈ S, ‖f X - f Y‖ ≤ L * hdist θ X Y) : ContinuousOn f S := by
  intro X hX
  have hc : Continuous fun Y : E × ℝ => L * hdist θ Y X :=
    continuous_const.mul ((continuous_fst.dist continuous_const).add
      ((continuous_snd.sub continuous_const).abs.rpow_const fun _ => Or.inr hθ.le))
  have h0 : Filter.Tendsto (fun Y => L * hdist θ Y X) (nhdsWithin X S) (nhds 0) := by
    have := hc.continuousAt (x := X) |>.tendsto
    rw [show L * hdist θ X X = 0 by simp [hdist_self hθ]] at this
    exact this.mono_left nhdsWithin_le_nhds
  rw [ContinuousWithinAt, tendsto_iff_norm_sub_tendsto_zero]
  exact squeeze_zero' (Filter.Eventually.of_forall fun _ => norm_nonneg _)
    (eventually_nhdsWithin_of_forall fun Y hY => hf Y hY X hX) h0

/-- McShane's infimum over the points of `F × ℝ`. -/
def mcInf (F : Set E) (g : E × ℝ → ℝ) (L θ : ℝ) (X : E × ℝ) : ℝ :=
  ⨅ Z : {Z : E × ℝ // Z.1 ∈ F}, (g Z + L * hdist θ X Z)

section

variable {F : Set E} {g : E × ℝ → ℝ} {L θ B : ℝ}

theorem bddBelow_mcInf (hL : 0 ≤ L) (hgB : ∀ Z : E × ℝ, Z.1 ∈ F → |g Z| ≤ B) (X : E × ℝ) :
    BddBelow (range fun Z : {Z : E × ℝ // Z.1 ∈ F} => g Z + L * hdist θ X Z) := by
  refine ⟨-B, ?_⟩
  rintro _ ⟨Z, rfl⟩
  have := (abs_le.1 (hgB Z Z.2)).1
  have := mul_nonneg hL (hdist_nonneg θ X Z)
  simp only
  linarith

theorem mcInf_eq (hθ : 0 < θ) (hL : 0 ≤ L) (hgB : ∀ Z : E × ℝ, Z.1 ∈ F → |g Z| ≤ B)
    (hg : ∀ Z W : E × ℝ, Z.1 ∈ F → W.1 ∈ F → |g Z - g W| ≤ L * hdist θ Z W)
    {X : E × ℝ} (hX : X.1 ∈ F) : mcInf F g L θ X = g X := by
  refine le_antisymm ?_ ?_
  · refine (ciInf_le (bddBelow_mcInf hL hgB X) ⟨X, hX⟩).trans ?_
    simp [hdist_self hθ]
  · have : Nonempty {Z : E × ℝ // Z.1 ∈ F} := ⟨⟨X, hX⟩⟩
    refine le_ciInf fun Z => ?_
    have := (abs_le.1 (hg X Z hX Z.2)).2
    linarith

theorem mcInf_le_add (hθ : 0 < θ) (hθ1 : θ ≤ 1) (hL : 0 ≤ L)
    (hgB : ∀ Z : E × ℝ, Z.1 ∈ F → |g Z| ≤ B) (X Y : E × ℝ) :
    mcInf F g L θ X ≤ mcInf F g L θ Y + L * hdist θ X Y := by
  rcases isEmpty_or_nonempty {Z : E × ℝ // Z.1 ∈ F} with he | hne
  · simp only [mcInf, Real.iInf_of_isEmpty, zero_add]
    exact mul_nonneg hL (hdist_nonneg θ X Y)
  · rw [← sub_le_iff_le_add]
    refine le_ciInf fun Z => ?_
    have h1 := ciInf_le (bddBelow_mcInf (θ := θ) hL hgB X) Z
    have h2 := mul_le_mul_of_nonneg_left (hdist_triangle hθ.le hθ1 X Y Z) hL
    simp only [mcInf] at h1 ⊢
    linarith

theorem abs_mcInf_sub_le (hθ : 0 < θ) (hθ1 : θ ≤ 1) (hL : 0 ≤ L)
    (hgB : ∀ Z : E × ℝ, Z.1 ∈ F → |g Z| ≤ B) (X Y : E × ℝ) :
    |mcInf F g L θ X - mcInf F g L θ Y| ≤ L * hdist θ X Y := by
  have h1 := mcInf_le_add hθ hθ1 hL hgB X Y
  have h2 := mcInf_le_add hθ hθ1 hL hgB Y X
  rw [hdist_comm] at h2
  rw [abs_le]
  constructor <;> linarith

theorem mcInf_periodic {T : ℝ} (hL : 0 ≤ L) (hgB : ∀ Z : E × ℝ, Z.1 ∈ F → |g Z| ≤ B)
    (hper : ∀ x ∈ F, ∀ t, g (x, t + T) = g (x, t)) (x : E) (t : ℝ) :
    mcInf F g L θ (x, t + T) = mcInf F g L θ (x, t) := by
  rcases isEmpty_or_nonempty {Z : E × ℝ // Z.1 ∈ F} with he | hne
  · simp [mcInf]
  refine le_antisymm (le_ciInf fun Z => ?_) (le_ciInf fun Z => ?_)
  · refine (ciInf_le (bddBelow_mcInf hL hgB _) ⟨(Z.1.1, Z.1.2 + T), Z.2⟩).trans_eq ?_
    simp only [hdist, hper _ Z.2]
    ring_nf
  · refine (ciInf_le (bddBelow_mcInf hL hgB _) ⟨(Z.1.1, Z.1.2 - T), Z.2⟩).trans_eq ?_
    have := hper _ Z.2 (Z.1.2 - T)
    simp only [sub_add_cancel] at this
    simp only [hdist, ← this]
    ring_nf

end

/-- **Extension of boundary coefficients** (see the module docstring). -/
theorem exists_holderExt {F : Set E} {g : E × ℝ → ℝ} {T θ L B : ℝ} (hθ : 0 < θ) (hθ1 : θ ≤ 1)
    (hL : 0 ≤ L) (hgB : ∀ x ∈ F, ∀ t, |g (x, t)| ≤ B)
    (hg : ∀ x ∈ F, ∀ y ∈ F, ∀ t s, |g (x, t) - g (y, s)| ≤ L * (dist x y + |t - s| ^ θ))
    (hper : ∀ x ∈ F, ∀ t, g (x, t + T) = g (x, t)) :
    ∃ G : E × ℝ → ℝ, (∀ x ∈ F, ∀ t, G (x, t) = g (x, t)) ∧ (∀ X, |G X| ≤ |B|) ∧
      (∀ x y t s, |G (x, t) - G (y, s)| ≤ L * (dist x y + |t - s| ^ θ)) ∧
      ∀ x t, G (x, t + T) = G (x, t) := by
  have hgB' : ∀ Z : E × ℝ, Z.1 ∈ F → |g Z| ≤ B := fun Z hZ => hgB Z.1 hZ Z.2
  have hg' : ∀ Z W : E × ℝ, Z.1 ∈ F → W.1 ∈ F → |g Z - g W| ≤ L * hdist θ Z W :=
    fun Z W hZ hW => hg Z.1 hZ W.1 hW Z.2 W.2
  set M := mcInf F g L θ with hM
  refine ⟨fun X => max (-|B|) (min |B| (M X)), fun x hx t => ?_, fun X => ?_,
    fun x y t s => ?_, fun x t => ?_⟩
  · have h := mcInf_eq hθ hL hgB' hg' (X := (x, t)) hx
    have hb := abs_le.1 ((hgB x hx t).trans (le_abs_self B))
    simp only [hM, h]
    rw [min_eq_right hb.2, max_eq_right hb.1]
  · rw [abs_le]
    constructor
    · exact le_max_left _ _
    · exact max_le (by linarith [abs_nonneg B]) (min_le_left _ _)
  · have h := abs_mcInf_sub_le hθ hθ1 hL hgB' (x, t) (y, s)
    calc |max (-|B|) (min |B| (M (x, t))) - max (-|B|) (min |B| (M (y, s)))|
        = |max (min |B| (M (x, t))) (-|B|) - max (min |B| (M (y, s))) (-|B|)| := by
          rw [max_comm, max_comm (-|B|)]
      _ ≤ |min |B| (M (x, t)) - min |B| (M (y, s))| := abs_max_sub_max_le_abs _ _ _
      _ ≤ max (abs (|B| - |B|)) |M (x, t) - M (y, s)| := abs_min_sub_min_le_max _ _ _ _
      _ ≤ L * (dist x y + |t - s| ^ θ) := by
          rw [sub_self, abs_zero]
          exact max_le (mul_nonneg hL (hdist_nonneg θ (x, t) (y, s))) h
  · simp only [hM, mcInf_periodic hL hgB' hper]

end ReactionDiffusionLib.LamLou.Internal.Ch02Eig

end
