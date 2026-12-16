/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
import Mathlib.Analysis.Normed.Affine.AddTorsor
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import ReactionDiffusionLib.GilbargTrudinger.Internal.GT98.SmallWH

/-!
# From small balls to the radii of (9.52): chaining and covering

Gilbarg–Trudinger, proof of Theorem 9.22, last sentence (p. 249): "using a covering argument to
extend (9.61) to arbitrary `α < 1`". Abstract form: if
`∫_{B(z,ρ)} g ≤ c |B(z,ρ)| (g(x') + S)` for almost every `x' ∈ B(z, ρ)`, for every centre
`z ∈ B_R(y)`, with `ρ = R/L`, then `∫_{B_R(y)} g ≤ C' |B_R(y)| (g(x') + S)` for almost every
`x' ∈ B_R(y)`, with `C'` depending only on `n`, `c` and `L`.

## Main statements

* `ReactionDiffusionLib.GilbargTrudinger.Internal.GT98.large_of_small`
-/

public section

noncomputable section

open MeasureTheory Metric Set
open scoped ENNReal

namespace ReactionDiffusionLib.GilbargTrudinger.Internal.GT98

variable {n : ℕ}

/-- Two balls of radius `ρ` with centres at distance `≤ ρ` meet in a set of measure
`≥ 2⁻ⁿ |B_ρ|`. -/
theorem volume_ball_inter_ge (hn : 0 < n) {z z' : EuclideanSpace ℝ (Fin n)} {ρ : ℝ}
    (hρ : 0 < ρ) (hzz : dist z z' ≤ ρ) :
    ENNReal.ofReal ((1 / 2) ^ n) * volume (ball z ρ) ≤ volume (ball z ρ ∩ ball z' ρ) := by
  have : Nontrivial (EuclideanSpace ℝ (Fin n)) := by
    have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    infer_instance
  set m := midpoint ℝ z z'
  have hsub : ball m (ρ / 2) ⊆ ball z ρ ∩ ball z' ρ := by
    intro x hx
    rw [mem_ball] at hx
    have h1 : dist m z = dist z z' / 2 := by
      rw [dist_comm, dist_left_midpoint (𝕜 := ℝ)]; simp; ring
    have h2 : dist m z' = dist z z' / 2 := by
      rw [dist_comm, dist_right_midpoint (𝕜 := ℝ)]; simp; ring
    constructor
    · rw [mem_ball]; linarith [dist_triangle x m z]
    · rw [mem_ball]; linarith [dist_triangle x m z']
  refine le_trans (le_of_eq ?_) (measure_mono hsub)
  rw [Measure.addHaar_ball _ z hρ.le, Measure.addHaar_ball _ m (by positivity : (0 : ℝ) ≤ ρ / 2),
    finrank_euclideanSpace_fin, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
  congr 2
  rw [div_pow, div_pow, one_pow]; ring

/-- **One step of the chain.** If `A_z ≤ c |B| (g + S)` a.e. on `B(z, ρ)` then
`A_z ≤ 2ⁿ c (A_{z'} + S |B|)` for `dist z z' ≤ ρ`, where `A_w = ∫_{B(w,ρ)} g`. -/
theorem lintegral_ball_le_step (hn : 0 < n) {g : EuclideanSpace ℝ (Fin n) → ℝ≥0∞} {c S : ℝ≥0∞}
    (hc : c ≠ ∞) {z z' : EuclideanSpace ℝ (Fin n)} {ρ : ℝ} (hρ : 0 < ρ) (hzz : dist z z' ≤ ρ)
    (hz : ∀ᵐ x ∂(volume.restrict (ball z ρ)),
      ∫⁻ y in ball z ρ, g y ≤ c * volume (ball z ρ) * (g x + S)) :
    ∫⁻ y in ball z ρ, g y ≤
      ENNReal.ofReal (2 ^ n) * c * ((∫⁻ y in ball z' ρ, g y) + S * volume (ball z' ρ)) := by
  set A := ∫⁻ y in ball z ρ, g y
  set I := ball z ρ ∩ ball z' ρ
  set V := volume (ball z ρ)
  have hV0 : V ≠ 0 := (measure_ball_pos volume z hρ).ne'
  have hVt : V ≠ ∞ := measure_ball_lt_top.ne
  have : Nontrivial (EuclideanSpace ℝ (Fin n)) := by
    have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    infer_instance
  have hV' : volume (ball z' ρ) = V := by
    simp only [V]
    rw [Measure.addHaar_ball _ z' hρ.le, Measure.addHaar_ball _ z hρ.le]
  have hI := volume_ball_inter_ge hn hρ hzz
  have hint : A * volume I ≤ c * V * ((∫⁻ y in ball z' ρ, g y) + S * V) := by
    calc A * volume I = ∫⁻ _ in I, A := by rw [setLIntegral_const, mul_comm]
      _ ≤ ∫⁻ x in I, c * V * (g x + S) :=
          lintegral_mono_ae (ae_restrict_of_ae_restrict_of_subset inter_subset_left hz)
      _ = c * V * ((∫⁻ x in I, g x) + S * volume I) := by
          rw [lintegral_const_mul' _ _ (ENNReal.mul_ne_top hc hVt),
            lintegral_add_right _ measurable_const, setLIntegral_const]
      _ ≤ c * V * ((∫⁻ y in ball z' ρ, g y) + S * V) := by
          gcongr
          · exact inter_subset_right
          · exact (measure_mono inter_subset_left)
  -- Cancel `V`.
  have h1 : (A * ENNReal.ofReal ((1 / 2) ^ n)) * V ≤
      (c * ((∫⁻ y in ball z' ρ, g y) + S * V)) * V := by
    calc (A * ENNReal.ofReal ((1 / 2) ^ n)) * V = A * (ENNReal.ofReal ((1 / 2) ^ n) * V) := by
          ring
      _ ≤ A * volume I := by gcongr
      _ ≤ c * V * ((∫⁻ y in ball z' ρ, g y) + S * V) := hint
      _ = (c * ((∫⁻ y in ball z' ρ, g y) + S * V)) * V := by ring
  have h2 := (ENNReal.mul_le_mul_iff_left hV0 hVt).1 h1
  have h3 : A = ENNReal.ofReal (2 ^ n) * (A * ENNReal.ofReal ((1 / 2) ^ n)) := by
    rw [mul_comm A, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity), ← mul_pow]
    norm_num
  rw [hV']
  calc A = ENNReal.ofReal (2 ^ n) * (A * ENNReal.ofReal ((1 / 2) ^ n)) := h3
    _ ≤ ENNReal.ofReal (2 ^ n) * (c * ((∫⁻ y in ball z' ρ, g y) + S * V)) := by gcongr
    _ = _ := by ring


/-- **Lattice covering.** With `h = ρ / (2√n)` and `N₁ = 4 L n`, `ρ = R / L`, every point of
`B_R(y)` lies within `ρ / 2` of a lattice point `y − R + h (k + 1/2)`, `k ∈ {0, …, N₁ − 1}ⁿ`. -/
theorem exists_lattice_mem_ball (hn : 0 < n) {L : ℕ} (hL : 0 < L) {y x : EuclideanSpace ℝ (Fin n)}
    {R : ℝ} (hR : 0 < R) (hx : x ∈ ball y R) :
    ∃ k : Fin n → Fin (4 * L * n), x ∈ ball (WithLp.toLp 2 fun i ↦
      y i - R + R / L / (2 * √n) * ((k i : ℕ) + 1 / 2)) (R / L / 2) := by
  have hsn : 0 < √(n : ℝ) := Real.sqrt_pos.2 (Nat.cast_pos.2 hn)
  have hsnn : √(n : ℝ) ≤ n := by
    rw [Real.sqrt_le_left (Nat.cast_nonneg _)]
    have : (1 : ℝ) ≤ n := Nat.one_le_cast.2 hn
    nlinarith
  set h : ℝ := R / L / (2 * √n)
  have hh : 0 < h := by positivity
  have hxi : ∀ i, |x i - y i| < R := fun i =>
    (abs_sub_apply_le_norm x y i).trans_lt (by rwa [mem_ball, dist_eq_norm] at hx)
  have hX0 : ∀ i, 0 ≤ (x i - y i + R) / h := fun i => by
    have := (abs_lt.1 (hxi i)).1; exact div_nonneg (by linarith) hh.le
  have hXlt : ∀ i, (x i - y i + R) / h < 4 * L * n := by
    intro i
    rw [div_lt_iff₀ hh]
    have h1 := (abs_lt.1 (hxi i)).2
    have e : 4 * (L : ℝ) * n * h = 2 * R * (n / √n) := by
      simp only [h]; field_simp; ring
    have h2 : (1 : ℝ) ≤ n / √n := by rw [le_div_iff₀ hsn]; linarith
    nlinarith
  refine ⟨fun i => ⟨⌊(x i - y i + R) / h⌋₊, ?_⟩, ?_⟩
  · have h4 : (x i - y i + R) / h < ((4 * L * n : ℕ) : ℝ) := by
      push_cast; exact hXlt i
    exact (Nat.floor_lt (hX0 i)).2 h4
  · rw [mem_ball, dist_eq_norm]
    have hb : ∀ i, |x i - (y i - R + h * ((⌊(x i - y i + R) / h⌋₊ : ℕ) + 1 / 2))| ≤ h / 2 := by
      intro i
      have f1 := Nat.floor_le (hX0 i)
      have f2 := Nat.lt_floor_add_one ((x i - y i + R) / h)
      rw [le_div_iff₀ hh] at f1
      rw [div_lt_iff₀ hh] at f2
      rw [abs_le]
      constructor <;> nlinarith
    have := norm_le_of_mem_cube (by positivity : (0 : ℝ) ≤ h / 2)
      (x := x) (z := WithLp.toLp 2 fun i ↦
        y i - R + h * ((⌊(x i - y i + R) / h⌋₊ : ℕ) + 1 / 2)) fun i => by simpa using hb i
    calc ‖x - _‖ ≤ √n * (h / 2) := this
      _ = R / L / 4 := by simp only [h]; field_simp; ring
      _ < R / L / 2 := by
          have : 0 < R / L := by positivity
          linarith


/-- **Chain along a segment.** -/
theorem lintegral_ball_le_chain (hn : 0 < n) {g : EuclideanSpace ℝ (Fin n) → ℝ≥0∞}
    {c S : ℝ≥0∞} (hc : c ≠ ∞) {y : EuclideanSpace ℝ (Fin n)} {R : ℝ} {L : ℕ} (hL : 0 < L)
    (hR : 0 < R)
    (H : ∀ z ∈ ball y R, ∀ᵐ x ∂(volume.restrict (ball z (R / L))),
      ∫⁻ w in ball z (R / L), g w ≤ c * volume (ball z (R / L)) * (g x + S))
    {z d : EuclideanSpace ℝ (Fin n)} (hz : z ∈ ball y R) (hd : d ∈ ball y R) :
    ∫⁻ w in ball z (R / L), g w ≤ max (ENNReal.ofReal (2 ^ n) * c) 1 ^ (2 * L) *
      ((∫⁻ w in ball d (R / L), g w) + (2 * L : ℕ) * (S * volume (ball y (R / L)))) := by
  have : Nontrivial (EuclideanSpace ℝ (Fin n)) := by
    have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    infer_instance
  set ρ := R / L
  have hρ : 0 < ρ := by positivity
  set a := max (ENNReal.ofReal (2 ^ n) * c) 1
  have ha1 : 1 ≤ a := le_max_right _ _
  set N := 2 * L
  set V := volume (ball y ρ)
  have hV : ∀ w : EuclideanSpace ℝ (Fin n), volume (ball w ρ) = V := fun w => by
    simp only [V]; rw [Measure.addHaar_ball _ w hρ.le, Measure.addHaar_ball _ y hρ.le]
  let p : ℕ → EuclideanSpace ℝ (Fin n) := fun j => AffineMap.lineMap z d ((j : ℝ) / N)
  have hp_mem : ∀ j ≤ N, p j ∈ ball y R := by
    intro j hj
    refine (convex_ball y R).lineMap_mem hz hd ⟨by positivity, ?_⟩
    rw [div_le_one (by positivity)]
    exact_mod_cast hj
  have hzd : dist z d < 2 * R := by
    have := dist_triangle_right z d y
    rw [mem_ball] at hz hd
    linarith
  have hp_dist : ∀ j, dist (p j) (p (j + 1)) ≤ ρ := by
    intro j
    simp only [p, dist_lineMap_lineMap]
    rw [Real.dist_eq]
    push_cast
    have hN : (0 : ℝ) < N := by positivity
    rw [show (j : ℝ) / N - (j + 1) / N = -(1 / N) by field_simp; ring, abs_neg,
      abs_of_pos (by positivity)]
    have e : (1 : ℝ) / N * (2 * R) = ρ := by simp only [ρ, N]; push_cast; field_simp
    calc 1 / (N : ℝ) * dist z d ≤ 1 / N * (2 * R) := by gcongr
      _ = ρ := e
  have hstep : ∀ j, j < N → ∫⁻ w in ball (p j) ρ, g w ≤
      a * ((∫⁻ w in ball (p (j + 1)) ρ, g w) + S * V) := by
    intro j hj
    have h := lintegral_ball_le_step hn hc hρ (hp_dist j) (H _ (hp_mem j hj.le))
    rw [hV] at h
    exact h.trans (by gcongr; exact le_max_left _ _)
  have hind : ∀ j ≤ N, ∫⁻ w in ball z ρ, g w ≤
      a ^ j * ((∫⁻ w in ball (p j) ρ, g w) + (j : ℕ) * (S * V)) := by
    intro j
    induction j with
    | zero => intro _; simp [p]
    | succ j ih =>
      intro hj
      refine (ih (by omega)).trans ?_
      have h1 := hstep j (by omega)
      calc a ^ j * ((∫⁻ w in ball (p j) ρ, g w) + (j : ℕ) * (S * V))
          ≤ a ^ j * (a * ((∫⁻ w in ball (p (j + 1)) ρ, g w) + S * V) + (j : ℕ) * (S * V)) := by
            gcongr
        _ ≤ a ^ j * (a * ((∫⁻ w in ball (p (j + 1)) ρ, g w) + S * V) +
              a * ((j : ℕ) * (S * V))) := by
            exact mul_le_mul_of_nonneg_left
              (add_le_add le_rfl (le_mul_of_one_le_left zero_le ha1)) zero_le
        _ = a ^ (j + 1) * ((∫⁻ w in ball (p (j + 1)) ρ, g w) + ((j + 1 : ℕ) : ℝ≥0∞) * (S * V)) := by
            push_cast; ring
  have hpN : p N = d := by
    simp only [p]
    rw [div_self (by positivity), AffineMap.lineMap_apply_one]
  simpa [hpN] using hind N le_rfl

/-- **From small balls to `B_R(y)`.** -/
theorem large_of_small (hn : 0 < n) {c : ℝ≥0∞} (hc : c ≠ ∞) {L : ℕ} (hL : 0 < L) :
    ∃ C' : ℝ≥0∞, C' ≠ ∞ ∧ ∀ ⦃g : EuclideanSpace ℝ (Fin n) → ℝ≥0∞⦄ ⦃S : ℝ≥0∞⦄
      ⦃y : EuclideanSpace ℝ (Fin n)⦄ ⦃R : ℝ⦄, 0 < R →
      (∀ z ∈ ball y R, ∀ᵐ x ∂(volume.restrict (ball z (R / L))),
        ∫⁻ w in ball z (R / L), g w ≤ c * volume (ball z (R / L)) * (g x + S)) →
      ∀ᵐ x' ∂(volume.restrict (ball y R)),
        ∫⁻ w in ball y R, g w ≤ C' * volume (ball y R) * (g x' + S) := by
  set a := max (ENNReal.ofReal (2 ^ n) * c) 1
  have ha : a ≠ ∞ := max_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hc) ENNReal.one_ne_top
  set K := a ^ (2 * L) * (c + ((2 * L : ℕ) : ℝ≥0∞))
  have hK : K ≠ ∞ := ENNReal.mul_ne_top (ENNReal.pow_ne_top ha)
    (ENNReal.add_ne_top.2 ⟨hc, ENNReal.natCast_ne_top _⟩)
  refine ⟨((4 * L * n : ℕ) : ℝ≥0∞) ^ n * K, ENNReal.mul_ne_top
    (ENNReal.pow_ne_top (ENNReal.natCast_ne_top _)) hK, ?_⟩
  intro g S y R hR H
  have : Nontrivial (EuclideanSpace ℝ (Fin n)) := by
    have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    infer_instance
  set ρ := R / L
  have hρ : 0 < ρ := by positivity
  set V := volume (ball y ρ)
  have hV : ∀ w : EuclideanSpace ℝ (Fin n), volume (ball w ρ) = V := fun w => by
    simp only [V]; rw [Measure.addHaar_ball _ w hρ.le, Measure.addHaar_ball _ y hρ.le]
  have hVR : V ≤ volume (ball y R) := measure_mono (ball_subset_ball (by
    simp only [ρ]; rw [div_le_iff₀ (by positivity)]
    have : (1 : ℝ) ≤ L := Nat.one_le_cast.2 hL
    nlinarith))
  -- A countable dense set of centres.
  obtain ⟨D, hDsub, hDc, hDd⟩ :=
    (TopologicalSpace.IsSeparable.of_separableSpace (ball y R)).exists_countable_dense_subset
  have hgood : ∀ᵐ x' ∂(volume.restrict (ball y R)), ∀ d ∈ D, x' ∈ ball d ρ →
      ∫⁻ w in ball d ρ, g w ≤ c * V * (g x' + S) := by
    refine ae_restrict_of_ae ((eventually_countable_ball hDc).2 fun d hd => ?_)
    have h := H d (hDsub hd)
    rw [ae_restrict_iff' measurableSet_ball] at h
    filter_upwards [h] with x hx hxd
    rw [← hV d]; exact hx hxd
  filter_upwards [hgood, ae_restrict_mem measurableSet_ball] with x' hx' hx'B
  -- Every centre `w ∈ B_R(y)` has `A_w ≤ K V (g x' + S)`.
  have hA : ∀ w ∈ ball y R, ∫⁻ v in ball w ρ, g v ≤ K * V * (g x' + S) := by
    intro w hw
    obtain ⟨d, hdD, hxd⟩ := Metric.mem_closure_iff.1 (hDd hx'B) ρ hρ
    have hch := lintegral_ball_le_chain hn hc hL hR H hw (hDsub hdD)
    have hdb := hx' d hdD (by rw [mem_ball]; exact hxd)
    calc ∫⁻ v in ball w ρ, g v
        ≤ a ^ (2 * L) * ((∫⁻ v in ball d ρ, g v) + ((2 * L : ℕ) : ℝ≥0∞) * (S * V)) := hch
      _ ≤ a ^ (2 * L) * (c * V * (g x' + S) + ((2 * L : ℕ) : ℝ≥0∞) * (V * (g x' + S))) := by
          refine mul_le_mul_of_nonneg_left (add_le_add hdb ?_) zero_le
          refine mul_le_mul_of_nonneg_left ?_ zero_le
          rw [mul_comm S]
          exact mul_le_mul_of_nonneg_left le_add_self zero_le
      _ = K * V * (g x' + S) := by simp only [K]; ring
  -- The lattice covering.
  set h : ℝ := R / L / (2 * √n)
  let zk : (Fin n → Fin (4 * L * n)) → EuclideanSpace ℝ (Fin n) := fun k =>
    WithLp.toLp 2 fun i ↦ y i - R + h * ((k i : ℕ) + 1 / 2)
  have hcov : ball y R ⊆ ⋃ k, ball (zk k) (ρ / 2) ∩ ball y R := by
    intro x hx
    obtain ⟨k, hk⟩ := exists_lattice_mem_ball hn hL hR hx
    exact mem_iUnion.2 ⟨k, hk, hx⟩
  have hterm : ∀ k, ∫⁻ v in ball (zk k) (ρ / 2) ∩ ball y R, g v ≤ K * V * (g x' + S) := by
    intro k
    by_cases hne : (ball (zk k) (ρ / 2) ∩ ball y R).Nonempty
    · obtain ⟨w, hw1, hw2⟩ := hne
      refine (lintegral_mono_set ?_).trans (hA w hw2)
      intro v hv
      have h1 : dist v (zk k) < ρ / 2 := hv.1
      have h2 : dist w (zk k) < ρ / 2 := hw1
      rw [mem_ball]
      linarith [dist_triangle v (zk k) w, dist_comm w (zk k)]
    · rw [not_nonempty_iff_eq_empty.1 hne]; simp
  calc ∫⁻ w in ball y R, g w ≤ ∫⁻ w in ⋃ k, ball (zk k) (ρ / 2) ∩ ball y R, g w :=
        lintegral_mono_set hcov
    _ ≤ ∑' k, ∫⁻ w in ball (zk k) (ρ / 2) ∩ ball y R, g w := lintegral_iUnion_le _ _
    _ = ∑ k, ∫⁻ w in ball (zk k) (ρ / 2) ∩ ball y R, g w := tsum_fintype _
    _ ≤ ∑ _k : Fin n → Fin (4 * L * n), K * V * (g x' + S) := Finset.sum_le_sum fun k _ => hterm k
    _ = ((4 * L * n : ℕ) : ℝ≥0∞) ^ n * (K * V * (g x' + S)) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
          Fintype.card_fin, nsmul_eq_mul]
        push_cast; ring
    _ = ((4 * L * n : ℕ) : ℝ≥0∞) ^ n * K * V * (g x' + S) := by ring
    _ ≤ ((4 * L * n : ℕ) : ℝ≥0∞) ^ n * K * volume (ball y R) * (g x' + S) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hVR zero_le) zero_le

end ReactionDiffusionLib.GilbargTrudinger.Internal.GT98

end
