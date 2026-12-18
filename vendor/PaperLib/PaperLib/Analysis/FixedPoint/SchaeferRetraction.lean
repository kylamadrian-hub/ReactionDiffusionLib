module

public import TauCeti.Analysis.Normed.Module.Ball.Retraction

import TauCeti.Analysis.Convex.SchauderFixedPoint

/-!
# Leray--Schauder and Schaefer Fixed-Point Reductions via Radial Retraction

This module formalizes quantitative Schaefer a priori bounds (`SchaeferBounded`), bornological
characterizations of Schaefer solution sets, radial scaling weights (`radialRetractScale`) bridging
`TauCeti.radialRetraction`, the Schauder fixed-point property on closed balls
(`HasSchauderFixedPointProperty`), and localized Leray--Schauder and Schaefer fixed-point theorems
on real normed spaces.

## Main declarations

- `SchaeferBounded`, `SchaeferBounded.isBounded_Ioo`,
  `isBounded_schaeferSet_iff_exists_schaeferBounded`: quantitative Schaefer a priori bounds and
  their equivalence with `Bornology.IsBounded` on Schaefer solution sets.
- `radialRetractScale`, `radialRetraction_eq_radialRetractScale_smul`,
  `radialRetractScale_mem_Icc`, `schaeferRadialMap`: radial retraction scaling coefficient and
  truncated Schaefer radial map built directly on `TauCeti.radialRetraction`.
- `HasSchauderFixedPointProperty`, `exists_fixed_point_on_closedBall`, `fixedPointOnClosedBall`,
  `hasSchauderFixedPointProperty_of_normedSpace`: Schauder fixed-point property on closed balls
  via `TauCeti.schauderFixedPoint_closedConvex_continuousOn`.
- `exists_fixed_point_of_schaeferBounded`, `fixedPointOfSchaeferBounded`,
  `exists_fixed_point_real_of_schaeferBounded`: localized quantitative Leray--Schauder and Schaefer
  fixed-point theorems requiring compactness only on $\overline{B}_{R+1}(0)$ and localizing the
  fixed point in $\overline{B}_R(0)$.
-/

@[expose] public section

section SchaeferRetraction

open Filter Metric Topology

/-- On a real seminormed space $E$, `SchaeferBounded V R` states that every $u \in E$ and
$\theta \in [0, 1]$ satisfying $u = \theta V(u)$ satisfy $\|u\| \le R$. -/
def SchaeferBounded {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (V : E → E) (R : ℝ) : Prop :=
  ∀ u : E, ∀ θ : ℝ, 0 ≤ θ → θ ≤ 1 → u = θ • V u → ‖u‖ ≤ R

/-- Definitional equality expanding `SchaeferBounded V R` in a real seminormed space. -/
lemma schaeferBounded_def {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (V : E → E) (R : ℝ) :
    SchaeferBounded V R = (∀ u : E, ∀ θ : ℝ, 0 ≤ θ → θ ≤ 1 → u = θ • V u → ‖u‖ ≤ R) :=
  rfl

/-- Equivalence characterizing `SchaeferBounded V R` in a real seminormed space. -/
@[simp, grind =]
lemma schaeferBounded_iff {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {V : E → E} {R : ℝ} :
    SchaeferBounded V R ↔ ∀ u : E, ∀ θ : ℝ, 0 ≤ θ → θ ≤ 1 → u = θ • V u → ‖u‖ ≤ R :=
  Iff.rfl

namespace SchaeferBounded

/-- Monotonicity of `SchaeferBounded` in the radius bound $R_1 \le R_2$. -/
lemma mono {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {V : E → E} {R₁ R₂ : ℝ} (hS : SchaeferBounded V R₁) (hR : R₁ ≤ R₂) :
    SchaeferBounded V R₂ :=
  fun u θ hθ0 hθ1 hu ↦ (hS u θ hθ0 hθ1 hu).trans hR

/-- On a real seminormed space $E$, `SchaeferBounded V R` implies boundedness of the open-interval
Schaefer solution set $\{u \in E \mid \exists \theta \in (0, 1),\, u = \theta V(u)\}$, matching the
a priori bound hypothesis of `TauCeti.schaeferFixedPoint`. -/
lemma isBounded_Ioo {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {V : E → E} {R : ℝ} (hS : SchaeferBounded V R) :
    Bornology.IsBounded {u : E | ∃ θ ∈ Set.Ioo (0 : ℝ) 1, u = θ • V u} := by
  rw [isBounded_iff_forall_norm_le]
  exact ⟨R, fun u ⟨θ, hθ, hu⟩ ↦ hS u θ hθ.1.le hθ.2.le hu⟩

end SchaeferBounded

/-- On a real seminormed space $E$, the Schaefer solution set
$\{u \in E \mid \exists \theta \in [0, 1],\, u = \theta V(u)\}$ is bounded in the bornology of $E$
if and only if $V$ satisfies `SchaeferBounded V R` for some nonnegative radius $R \ge 0$. -/
theorem isBounded_schaeferSet_iff_exists_schaeferBounded
    {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E] {V : E → E} :
    Bornology.IsBounded {u : E | ∃ θ ∈ Set.Icc (0 : ℝ) 1, u = θ • V u} ↔
      ∃ R : ℝ, 0 ≤ R ∧ SchaeferBounded V R := by
  rw [isBounded_iff_forall_norm_le]
  constructor
  · rintro ⟨C, hC⟩
    exact ⟨max C 0, le_max_right C 0, fun u θ hθ0 hθ1 hu ↦
      (hC u ⟨θ, ⟨hθ0, hθ1⟩, hu⟩).trans (le_max_left C 0)⟩
  · rintro ⟨R, -, hS⟩
    exact ⟨R, fun u ⟨θ, hθ, hu⟩ ↦ hS u θ hθ.1 hθ.2 hu⟩

/-- On a real seminormed space $E$, any operator $V : E \to E$ uniformly bounded in seminorm by $R$
satisfies `SchaeferBounded V R`. -/
theorem schaeferBounded_of_norm_le {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {V : E → E} {R : ℝ} (hV : ∀ u : E, ‖V u‖ ≤ R) :
    SchaeferBounded V R := by
  intro u θ hθ0 hθ1 hu
  calc ‖u‖ = ‖θ • V u‖ := congrArg norm hu
    _ = θ * ‖V u‖ := by rw [norm_smul, Real.norm_of_nonneg hθ0]
    _ ≤ 1 * ‖V u‖ := mul_le_mul_of_nonneg_right hθ1 (norm_nonneg (V u))
    _ ≤ R := by rw [one_mul]; exact hV u

/-- Non-vacuity witness on $\mathbb{R}$: the constant map $1$ satisfies `SchaeferBounded` at $1$. -/
lemma schaeferBounded_const_one : SchaeferBounded (fun _ : ℝ ↦ (1 : ℝ)) 1 :=
  schaeferBounded_of_norm_le fun _ ↦ by norm_num

/-- Non-tautology witness on $\mathbb{R}$: the constant map $2$ fails `SchaeferBounded` at $1$. -/
lemma not_schaeferBounded_const_two : ¬ SchaeferBounded (fun _ : ℝ ↦ (2 : ℝ)) 1 := by
  intro h
  have h2 := h 2 1 zero_le_one le_rfl (by norm_num)
  norm_num at h2

/-- On a real normed space $E$, if $V : E \to E$ is continuous and $u_k = \theta_k V(u_k) \to u$
with $\theta_k \to 1$, then $V(u) = u$. -/
theorem apply_eq_self_of_tendsto_approx_seq
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {V : E → E} (hcont : Continuous V) {uSeq : ℕ → E} {θSeq : ℕ → ℝ} {u : E}
    (hfp : ∀ k, uSeq k = θSeq k • V (uSeq k))
    (hθ_lim : Tendsto θSeq atTop (𝓝 1))
    (hu_lim : Tendsto uSeq atTop (𝓝 u)) :
    V u = u := by
  have hVu_lim : Tendsto (fun k ↦ θSeq k • V (uSeq k)) atTop (𝓝 ((1 : ℝ) • V u)) :=
    hθ_lim.smul ((hcont.tendsto u).comp hu_lim)
  rw [one_smul] at hVu_lim
  exact tendsto_nhds_unique (hVu_lim.congr fun k ↦ (hfp k).symm) hu_lim

/-- On a real seminormed space $E$, if $V : E \to E$ satisfies `SchaeferBounded V R` and
$u_k = \theta_k V(u_k) \to u$ with $\theta_k \in [0, 1]$ for all $k$, then $\|u\| \le R$. -/
theorem norm_le_of_schaeferBounded_of_tendsto_approx_seq
    {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {V : E → E} {R : ℝ} (hS : SchaeferBounded V R) {uSeq : ℕ → E} {θSeq : ℕ → ℝ} {u : E}
    (hθ0 : ∀ k, 0 ≤ θSeq k) (hθ1 : ∀ k, θSeq k ≤ 1)
    (hfp : ∀ k, uSeq k = θSeq k • V (uSeq k))
    (hu_lim : Tendsto uSeq atTop (𝓝 u)) :
    ‖u‖ ≤ R :=
  le_of_tendsto ((continuous_norm.tendsto u).comp hu_lim)
    (Eventually.of_forall fun k ↦ hS (uSeq k) (θSeq k) (hθ0 k) (hθ1 k) (hfp k))

/-- On a real normed space $E$, if a continuous map $V : E \to E$ satisfies `SchaeferBounded V R`,
maps $\overline{B}_R(0)$ into a compact set $K \subseteq E$, and admits an approximate Schaefer
sequence $u_k = \theta_k V(u_k)$ with $\theta_k \in [0, 1]$ and $\theta_k \to 1$, then $V$ has a
fixed point $u \in \overline{B}_R(0)$. -/
theorem exists_mem_closedBall_fixed_point_of_schaeferBounded_of_approx_seq
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {V : E → E} {R : ℝ} (hS : SchaeferBounded V R) (hcont : Continuous V)
    {K : Set E} (hK : IsCompact K) (hVK : ∀ v ∈ closedBall (0 : E) R, V v ∈ K)
    {uSeq : ℕ → E} {θSeq : ℕ → ℝ} (hθ0 : ∀ k, 0 ≤ θSeq k) (hθ1 : ∀ k, θSeq k ≤ 1)
    (hfp : ∀ k, uSeq k = θSeq k • V (uSeq k))
    (hθ_lim : Tendsto θSeq atTop (𝓝 1)) :
    ∃ u ∈ closedBall (0 : E) R, V u = u := by
  have h_mem : ∀ k : ℕ, V (uSeq k) ∈ K := fun k ↦
    hVK (uSeq k) (mem_closedBall_zero_iff.mpr (hS (uSeq k) (θSeq k) (hθ0 k) (hθ1 k) (hfp k)))
  obtain ⟨u, -, φ, hφ_mono, hV_sub⟩ := hK.tendsto_subseq h_mem
  have hθ_sub : Tendsto (fun k ↦ θSeq (φ k)) atTop (𝓝 1) :=
    hθ_lim.comp hφ_mono.tendsto_atTop
  have h_smul : Tendsto (fun k ↦ θSeq (φ k) • V (uSeq (φ k))) atTop (𝓝 ((1 : ℝ) • u)) :=
    hθ_sub.smul hV_sub
  rw [one_smul] at h_smul
  have hu_sub : Tendsto (fun k ↦ uSeq (φ k)) atTop (𝓝 u) :=
    h_smul.congr fun k ↦ (hfp (φ k)).symm
  refine ⟨u, mem_closedBall_zero_iff.mpr
    (norm_le_of_schaeferBounded_of_tendsto_approx_seq hS (fun k ↦ hθ0 (φ k)) (fun k ↦ hθ1 (φ k))
      (fun k ↦ hfp (φ k)) hu_sub),
    apply_eq_self_of_tendsto_approx_seq hcont (fun k ↦ hfp (φ k)) hθ_sub hu_sub⟩

/-- On a real normed space $E$, if a continuous map $V : E \to E$ satisfies `SchaeferBounded V R`,
maps $\overline{B}_R(0)$ into a compact set $K \subseteq E$, and admits an approximate Schaefer
sequence $u_k = \theta_k V(u_k)$ with $\theta_k \in [0, 1]$ and $\theta_k \to 1$, then $V$ has a
fixed point in $E$. -/
theorem exists_fixed_point_of_schaeferBounded_of_approx_seq
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {V : E → E} {R : ℝ} (hS : SchaeferBounded V R) (hcont : Continuous V)
    {K : Set E} (hK : IsCompact K) (hVK : ∀ v ∈ closedBall (0 : E) R, V v ∈ K)
    {uSeq : ℕ → E} {θSeq : ℕ → ℝ} (hθ0 : ∀ k, 0 ≤ θSeq k) (hθ1 : ∀ k, θSeq k ≤ 1)
    (hfp : ∀ k, uSeq k = θSeq k • V (uSeq k))
    (hθ_lim : Tendsto θSeq atTop (𝓝 1)) :
    ∃ u : E, V u = u := by
  obtain ⟨u, -, hu⟩ := exists_mem_closedBall_fixed_point_of_schaeferBounded_of_approx_seq
    hS hcont hK hVK hθ0 hθ1 hfp hθ_lim
  exact ⟨u, hu⟩

/-- Radial scaling coefficient $\min(1, R / \|w\|)$ on a seminormed additive commutative group $E$
associated with `TauCeti.radialRetraction`. At $\|w\| = 0$, real division yields $R / 0 = 0$ so the
coefficient evaluates to $\min(1, 0) = 0$. -/
noncomputable def radialRetractScale {E : Type*} [SeminormedAddCommGroup E]
    (R : ℝ) (w : E) : ℝ :=
  min 1 (R / ‖w‖)

/-- Evaluation formula `radialRetractScale R w = min 1 (R / ‖w‖)` on a seminormed additive
commutative group $E$. -/
@[simp, grind =]
lemma radialRetractScale_apply {E : Type*} [SeminormedAddCommGroup E] (R : ℝ) (w : E) :
    radialRetractScale R w = min 1 (R / ‖w‖) :=
  rfl

/-- The radial retraction `TauCeti.radialRetraction R` on a real seminormed space $E$ acts on
$w \in E$ by scalar multiplication with `radialRetractScale R w`. -/
lemma radialRetraction_eq_radialRetractScale_smul
    {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E] (R : ℝ) (w : E) :
    TauCeti.radialRetraction R w = radialRetractScale R w • w := by
  rw [TauCeti.radialRetraction_def, radialRetractScale_apply]

/-- On a seminormed additive commutative group $E$, for $R \ge 0$ and $w \in E$, the radial scaling
weight `radialRetractScale R w` lies in $[0, 1]$. -/
lemma radialRetractScale_mem_Icc {E : Type*} [SeminormedAddCommGroup E]
    {R : ℝ} (hR : 0 ≤ R) (w : E) :
    radialRetractScale R w ∈ Set.Icc (0 : ℝ) 1 := by
  rw [radialRetractScale_apply]
  exact ⟨le_min zero_le_one (div_nonneg hR (norm_nonneg w)), min_le_left 1 (R / ‖w‖)⟩

/-- On a seminormed additive commutative group $E$, if $0 < \|w\| \le R$, then
`radialRetractScale R w = 1`. -/
lemma radialRetractScale_of_norm_pos_of_le {E : Type*} [SeminormedAddCommGroup E]
    {R : ℝ} {w : E} (hw_pos : 0 < ‖w‖) (hw : ‖w‖ ≤ R) :
    radialRetractScale R w = 1 := by
  rw [radialRetractScale_apply]
  exact min_eq_left ((le_div_iff₀ hw_pos).mpr (by rw [one_mul]; exact hw))

/-- On a seminormed additive commutative group $E$, outside the closed ball ($R \le \|w\|$),
`radialRetractScale R w` equals $R / \|w\|$. -/
lemma radialRetractScale_of_le_norm {E : Type*} [SeminormedAddCommGroup E]
    {R : ℝ} {w : E} (hw : R ≤ ‖w‖) :
    radialRetractScale R w = R / ‖w‖ := by
  rw [radialRetractScale_apply]
  rcases eq_or_lt_of_le (norm_nonneg w) with hw0 | hw_pos
  · rw [← hw0, div_zero, min_eq_right zero_le_one]
  · exact min_eq_right ((div_le_one hw_pos).mpr hw)

/-- On a normed additive commutative group $E$, for $R > 0$ and $w \ne 0$, the radial scaling
coefficient `radialRetractScale R w` equals $R / \max(R, \|w\|)$. -/
lemma radialRetractScale_eq_div_max {E : Type*} [NormedAddCommGroup E]
    {R : ℝ} (hR : 0 < R) {w : E} (hw : w ≠ 0) :
    radialRetractScale R w = R / max R ‖w‖ := by
  have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw
  rcases le_total ‖w‖ R with hle | hge
  · rw [radialRetractScale_of_norm_pos_of_le hw_pos hle, max_eq_left hle, div_self hR.ne']
  · rw [radialRetractScale_of_le_norm hge, max_eq_right hge]

/-- Whenever $R \ge 0$, `TauCeti.radialRetraction R` on a real seminormed space $E$ satisfies
`SchaeferBounded (TauCeti.radialRetraction R) R`. -/
lemma schaeferBounded_radialRetraction {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {R : ℝ} (hR : 0 ≤ R) :
    SchaeferBounded (TauCeti.radialRetraction R : E → E) R :=
  schaeferBounded_of_norm_le fun u ↦
    (TauCeti.norm_radialRetraction hR u).trans_le (min_le_right ‖u‖ R)

/-- Non-vacuity witness on any nontrivial real normed space $E$: for $R > 0$, there exists a
non-constant continuous operator $V : E \to E$ satisfying `SchaeferBounded V R`. -/
lemma exists_schaeferBounded {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Nontrivial E]
    {R : ℝ} (hR : 0 < R) :
    ∃ (V : E → E) (x y : E), V x ≠ V y ∧ Continuous V ∧ SchaeferBounded V R := by
  obtain ⟨v₀, hv₀⟩ := exists_ne (0 : E)
  have hv₀_pos : 0 < ‖v₀‖ := norm_pos_iff.mpr hv₀
  let x : E := (R / ‖v₀‖) • v₀
  have hx_norm : ‖x‖ = R := by
    rw [norm_smul, Real.norm_of_nonneg (div_nonneg hR.le hv₀_pos.le),
      div_mul_cancel₀ R hv₀_pos.ne']
  have hx_ne : x ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hx_norm; exact hR.ne hx_norm
  refine ⟨TauCeti.radialRetraction R, x, 0, ?_,
    (TauCeti.lipschitzWith_radialRetraction hR.le).continuous,
    schaeferBounded_radialRetraction hR.le⟩
  rw [TauCeti.radialRetraction_of_norm_le hx_norm.le,
    TauCeti.radialRetraction_of_norm_eq_zero norm_zero]
  exact hx_ne

/-- Non-tautology witness on any nontrivial real normed space $E$: for every $R \in \mathbb{R}$,
there exists a continuous operator $V : E \to E$ that fails `SchaeferBounded V R`. -/
lemma exists_not_schaeferBounded {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Nontrivial E] (R : ℝ) :
    ∃ V : E → E, Continuous V ∧ ¬ SchaeferBounded V R := by
  obtain ⟨v₀, hv₀⟩ := exists_ne (0 : E)
  have hv₀_pos : 0 < ‖v₀‖ := norm_pos_iff.mpr hv₀
  let w : E := ((max R 0 + 1) / ‖v₀‖) • v₀
  have hw_nonneg : 0 ≤ (max R 0 + 1) / ‖v₀‖ := div_nonneg (by positivity) hv₀_pos.le
  have hw_norm : ‖w‖ = max R 0 + 1 := by
    rw [norm_smul, Real.norm_of_nonneg hw_nonneg, div_mul_cancel₀ _ hv₀_pos.ne']
  refine ⟨fun x ↦ x + w, continuous_id.add continuous_const, fun hS ↦ ?_⟩
  have hhalf : (2⁻¹ : ℝ) + 2⁻¹ = 1 := by norm_num
  have hfp : w = (2⁻¹ : ℝ) • (w + w) := by
    rw [smul_add, ← add_smul, hhalf, one_smul]
  have hle : ‖w‖ ≤ R := hS w 2⁻¹ (by norm_num) (by norm_num) hfp
  linarith [le_max_left R 0]

/-- Schaefer radial operator on a real seminormed space $E$, truncating $V(v)$ to the closed ball
$\overline{B}_{R+1}(0)$ via `TauCeti.radialRetraction (R + 1) (V v)`. -/
noncomputable def schaeferRadialMap {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (V : E → E) (R : ℝ) (v : E) : E :=
  TauCeti.radialRetraction (R + 1) (V v)

/-- Evaluation formula `schaeferRadialMap V R v = TauCeti.radialRetraction (R + 1) (V v)`. -/
@[simp, grind =]
lemma schaeferRadialMap_apply {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (V : E → E) (R : ℝ) (v : E) :
    schaeferRadialMap V R v = TauCeti.radialRetraction (R + 1) (V v) :=
  rfl

/-- On a real seminormed space $E$, if $R \ge 0$, $V : E \to E$ satisfies `SchaeferBounded V R`,
and $u \in E$ is a fixed point of `schaeferRadialMap V R`, then $\|u\| \le R$. -/
theorem norm_le_of_schaeferBounded_of_fixedPt_schaeferRadialMap
    {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {V : E → E} {R : ℝ} (hR : 0 ≤ R) (hS : SchaeferBounded V R)
    {u : E} (hfp : schaeferRadialMap V R u = u) :
    ‖u‖ ≤ R := by
  have hR1 : 0 ≤ R + 1 := by linarith
  have hcoeff := radialRetractScale_mem_Icc hR1 (V u)
  have hsmul : u = radialRetractScale (R + 1) (V u) • V u := by
    rw [← radialRetraction_eq_radialRetractScale_smul, ← schaeferRadialMap_apply, hfp]
  exact hS u (radialRetractScale (R + 1) (V u)) hcoeff.1 hcoeff.2 hsmul

/-- On a real normed space $E$, if $R \ge 0$, $V : E \to E$ satisfies `SchaeferBounded V R`, and
$u \in E$ is a fixed point of `schaeferRadialMap V R`, then $V(u) = u$. -/
theorem fixedPt_of_schaeferBounded_of_fixedPt_schaeferRadialMap
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {V : E → E} {R : ℝ} (hR : 0 ≤ R) (hS : SchaeferBounded V R)
    {u : E} (hfp : schaeferRadialMap V R u = u) :
    V u = u := by
  have hu_le : ‖u‖ ≤ R := norm_le_of_schaeferBounded_of_fixedPt_schaeferRadialMap hR hS hfp
  have hR1 : 0 ≤ R + 1 := by linarith
  have hVu_le : ‖V u‖ ≤ R + 1 := by
    by_contra! hgt
    have hnorm_eq : ‖u‖ = R + 1 := by
      rw [← hfp, schaeferRadialMap_apply, TauCeti.norm_radialRetraction hR1, min_eq_right hgt.le]
    linarith
  rw [schaeferRadialMap_apply, TauCeti.radialRetraction_of_norm_le hVu_le] at hfp
  exact hfp

/-- Schauder fixed-point property on closed balls of a seminormed additive commutative group $E$:
every continuous map $T : E \to E$ sending $\overline{B}_R(0)$ ($R \ge 0$) into both
$\overline{B}_R(0)$ and a compact set $K \subseteq E$ admits a fixed point in
$\overline{B}_R(0)$. -/
def HasSchauderFixedPointProperty (E : Type*) [SeminormedAddCommGroup E] : Prop :=
  ∀ R : ℝ, 0 ≤ R → ∀ T : E → E, Continuous T →
    (∀ v ∈ closedBall (0 : E) R, T v ∈ closedBall (0 : E) R) →
    ∀ K : Set E, IsCompact K → (∀ v ∈ closedBall (0 : E) R, T v ∈ K) →
      ∃ u ∈ closedBall (0 : E) R, T u = u

/-- Definitional equality expanding `HasSchauderFixedPointProperty E`. -/
lemma hasSchauderFixedPointProperty_def (E : Type*) [SeminormedAddCommGroup E] :
    HasSchauderFixedPointProperty E =
      (∀ R : ℝ, 0 ≤ R → ∀ T : E → E, Continuous T →
        (∀ v ∈ closedBall (0 : E) R, T v ∈ closedBall (0 : E) R) →
        ∀ K : Set E, IsCompact K → (∀ v ∈ closedBall (0 : E) R, T v ∈ K) →
          ∃ u ∈ closedBall (0 : E) R, T u = u) :=
  rfl

/-- Equivalence characterizing `HasSchauderFixedPointProperty E`. -/
@[simp, grind =]
lemma hasSchauderFixedPointProperty_iff (E : Type*) [SeminormedAddCommGroup E] :
    HasSchauderFixedPointProperty E ↔
      ∀ R : ℝ, 0 ≤ R → ∀ T : E → E, Continuous T →
        (∀ v ∈ closedBall (0 : E) R, T v ∈ closedBall (0 : E) R) →
        ∀ K : Set E, IsCompact K → (∀ v ∈ closedBall (0 : E) R, T v ∈ K) →
          ∃ u ∈ closedBall (0 : E) R, T u = u :=
  Iff.rfl

/-- Schauder fixed-point theorem on closed balls: in a real normed space $E$ with $R \ge 0$, every
continuous map $T : E \to E$ mapping $\overline{B}_R(0)$ into both $\overline{B}_R(0)$ and a
compact set $K \subseteq E$ admits a fixed point $u \in \overline{B}_R(0)$ with $T(u) = u$. -/
theorem exists_fixed_point_on_closedBall {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {R : ℝ} (hR : 0 ≤ R) {T : E → E} (hcont : Continuous T)
    (hball : ∀ v ∈ closedBall (0 : E) R, T v ∈ closedBall (0 : E) R)
    {K : Set E} (hK : IsCompact K) (hTK : ∀ v ∈ closedBall (0 : E) R, T v ∈ K) :
    ∃ u ∈ closedBall (0 : E) R, T u = u := by
  let C : Set E := closedBall (0 : E) R
  have hC_ne : C.Nonempty := ⟨0, mem_closedBall_self hR⟩
  have hTC_compact : IsCompact (closure (T '' C)) :=
    hK.of_isClosed_subset isClosed_closure
      (closure_minimal (Set.image_subset_iff.mpr hTK) hK.isClosed)
  obtain ⟨u, huC, hfp⟩ := TauCeti.schauderFixedPoint_closedConvex_continuousOn isClosed_closedBall
    (convex_closedBall 0 R) hC_ne hcont.continuousOn (fun v hv ↦ hball v hv) hTC_compact
  exact ⟨u, huC, hfp.eq⟩

/-- Noncomputable witness extractor for `exists_fixed_point_on_closedBall`. -/
noncomputable def fixedPointOnClosedBall {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {R : ℝ} (hR : 0 ≤ R) {T : E → E} (hcont : Continuous T)
    (hball : ∀ v ∈ closedBall (0 : E) R, T v ∈ closedBall (0 : E) R)
    {K : Set E} (hK : IsCompact K) (hTK : ∀ v ∈ closedBall (0 : E) R, T v ∈ K) : E :=
  Classical.choose (exists_fixed_point_on_closedBall hR hcont hball hK hTK)

/-- Definitional equality for the chosen fixed point `fixedPointOnClosedBall`. -/
lemma fixedPointOnClosedBall_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {R : ℝ} (hR : 0 ≤ R) {T : E → E} (hcont : Continuous T)
    (hball : ∀ v ∈ closedBall (0 : E) R, T v ∈ closedBall (0 : E) R)
    {K : Set E} (hK : IsCompact K) (hTK : ∀ v ∈ closedBall (0 : E) R, T v ∈ K) :
    fixedPointOnClosedBall hR hcont hball hK hTK =
      Classical.choose (exists_fixed_point_on_closedBall hR hcont hball hK hTK) :=
  rfl

/-- Membership $u \in \overline{B}_R(0)$ for `fixedPointOnClosedBall`. -/
lemma fixedPointOnClosedBall_mem {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {R : ℝ} (hR : 0 ≤ R) {T : E → E} (hcont : Continuous T)
    (hball : ∀ v ∈ closedBall (0 : E) R, T v ∈ closedBall (0 : E) R)
    {K : Set E} (hK : IsCompact K) (hTK : ∀ v ∈ closedBall (0 : E) R, T v ∈ K) :
    fixedPointOnClosedBall hR hcont hball hK hTK ∈ closedBall (0 : E) R :=
  (Classical.choose_spec (exists_fixed_point_on_closedBall hR hcont hball hK hTK)).1

/-- Fixed-point equation $T(u) = u$ for `fixedPointOnClosedBall`. -/
lemma fixedPointOnClosedBall_spec {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {R : ℝ} (hR : 0 ≤ R) {T : E → E} (hcont : Continuous T)
    (hball : ∀ v ∈ closedBall (0 : E) R, T v ∈ closedBall (0 : E) R)
    {K : Set E} (hK : IsCompact K) (hTK : ∀ v ∈ closedBall (0 : E) R, T v ∈ K) :
    T (fixedPointOnClosedBall hR hcont hball hK hTK) =
      fixedPointOnClosedBall hR hcont hball hK hTK :=
  (Classical.choose_spec (exists_fixed_point_on_closedBall hR hcont hball hK hTK)).2

/-- Every real normed space $E$ satisfies `HasSchauderFixedPointProperty E`. -/
theorem hasSchauderFixedPointProperty_of_normedSpace (E : Type*)
    [NormedAddCommGroup E] [NormedSpace ℝ E] :
    HasSchauderFixedPointProperty E :=
  fun _ hR _ hcont hball _ hK hTK ↦
    exists_fixed_point_on_closedBall hR hcont hball hK hTK

/-- Non-vacuity witness: $\mathbb{R}$ satisfies `HasSchauderFixedPointProperty`. -/
theorem hasSchauderFixedPointProperty_real : HasSchauderFixedPointProperty ℝ :=
  hasSchauderFixedPointProperty_of_normedSpace ℝ

/-- Non-tautology witness: the discrete normed group $\mathbb{Z}$ fails
`HasSchauderFixedPointProperty`. -/
theorem not_hasSchauderFixedPointProperty_int : ¬ HasSchauderFixedPointProperty ℤ := by
  intro h
  let T : ℤ → ℤ := fun n ↦ if n ≤ 0 then 1 else -1
  have hball : ∀ v ∈ closedBall (0 : ℤ) 1, T v ∈ closedBall (0 : ℤ) 1 := by
    rintro v -
    rw [mem_closedBall_zero_iff]
    dsimp only [T]
    split_ifs
    · exact norm_one.le
    · exact (norm_neg (1 : ℤ)).trans_le norm_one.le
  obtain ⟨u, -, hu⟩ := h 1 zero_le_one T continuous_of_discreteTopology hball
    (closedBall (0 : ℤ) 1) (isCompact_closedBall (0 : ℤ) 1) hball
  dsimp only [T] at hu
  split_ifs at hu <;> omega

/-- Localized Leray--Schauder and Schaefer fixed-point theorem on a real normed space $E$: for
$R \ge 0$, every continuous map $V : E \to E$ satisfying `SchaeferBounded V R` that maps
$\overline{B}_{R+1}(0)$ into a compact set $K \subseteq E$ admits a fixed point
$u \in \overline{B}_R(0)$ with $V(u) = u$. -/
theorem exists_fixed_point_of_schaeferBounded
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {V : E → E} {R : ℝ} (hR : 0 ≤ R) (hS : SchaeferBounded V R) (hcont : Continuous V)
    {K : Set E} (hK : IsCompact K) (hVK : ∀ v ∈ closedBall (0 : E) (R + 1), V v ∈ K) :
    ∃ u ∈ closedBall (0 : E) R, V u = u := by
  have hR1 : 0 < R + 1 := by linarith
  have hVK_compact : IsCompact (closure (V '' closedBall (0 : E) (R + 1))) :=
    hK.of_isClosed_subset isClosed_closure
      (closure_minimal (Set.image_subset_iff.mpr hVK) hK.isClosed)
  obtain ⟨u, -, hfp⟩ := TauCeti.leraySchauderFixedPoint_closedBall hR1 hcont.continuousOn
    hVK_compact fun u hu θ hθ hθu ↦ by
      have hle : ‖u‖ ≤ R := hS u θ hθ.1.le hθ.2.le hθu
      linarith
  exact ⟨u, mem_closedBall_zero_iff.mpr (hS u 1 zero_le_one le_rfl (by rw [one_smul, hfp.eq])),
    hfp.eq⟩

/-- Noncomputable witness extractor for `exists_fixed_point_of_schaeferBounded`. -/
noncomputable def fixedPointOfSchaeferBounded
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {V : E → E} {R : ℝ} (hR : 0 ≤ R) (hS : SchaeferBounded V R) (hcont : Continuous V)
    {K : Set E} (hK : IsCompact K) (hVK : ∀ v ∈ closedBall (0 : E) (R + 1), V v ∈ K) : E :=
  Classical.choose (exists_fixed_point_of_schaeferBounded hR hS hcont hK hVK)

/-- Definitional equality for the chosen fixed point `fixedPointOfSchaeferBounded`. -/
lemma fixedPointOfSchaeferBounded_def
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {V : E → E} {R : ℝ} (hR : 0 ≤ R) (hS : SchaeferBounded V R) (hcont : Continuous V)
    {K : Set E} (hK : IsCompact K) (hVK : ∀ v ∈ closedBall (0 : E) (R + 1), V v ∈ K) :
    fixedPointOfSchaeferBounded hR hS hcont hK hVK =
      Classical.choose (exists_fixed_point_of_schaeferBounded hR hS hcont hK hVK) :=
  rfl

/-- Membership $u \in \overline{B}_R(0)$ for `fixedPointOfSchaeferBounded`. -/
lemma fixedPointOfSchaeferBounded_mem
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {V : E → E} {R : ℝ} (hR : 0 ≤ R) (hS : SchaeferBounded V R) (hcont : Continuous V)
    {K : Set E} (hK : IsCompact K) (hVK : ∀ v ∈ closedBall (0 : E) (R + 1), V v ∈ K) :
    fixedPointOfSchaeferBounded hR hS hcont hK hVK ∈ closedBall (0 : E) R :=
  (Classical.choose_spec (exists_fixed_point_of_schaeferBounded hR hS hcont hK hVK)).1

/-- Fixed-point equation $V(u) = u$ for `fixedPointOfSchaeferBounded`. -/
lemma fixedPointOfSchaeferBounded_spec
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {V : E → E} {R : ℝ} (hR : 0 ≤ R) (hS : SchaeferBounded V R) (hcont : Continuous V)
    {K : Set E} (hK : IsCompact K) (hVK : ∀ v ∈ closedBall (0 : E) (R + 1), V v ∈ K) :
    V (fixedPointOfSchaeferBounded hR hS hcont hK hVK) =
      fixedPointOfSchaeferBounded hR hS hcont hK hVK :=
  (Classical.choose_spec (exists_fixed_point_of_schaeferBounded hR hS hcont hK hVK)).2

/-- On $\mathbb{R}$, for $R \ge 0$, every continuous map $V : \mathbb{R} \to \mathbb{R}$ satisfying
`SchaeferBounded V R` admits a fixed point $u \in \overline{B}_R(0)$ with $V(u) = u$. -/
theorem exists_fixed_point_real_of_schaeferBounded {V : ℝ → ℝ} {R : ℝ} (hR : 0 ≤ R)
    (hS : SchaeferBounded V R) (hcont : Continuous V) :
    ∃ u ∈ closedBall (0 : ℝ) R, V u = u :=
  exists_fixed_point_of_schaeferBounded hR hS hcont
    ((isCompact_closedBall (0 : ℝ) (R + 1)).image hcont)
    fun _ hv ↦ Set.mem_image_of_mem V hv

end SchaeferRetraction
