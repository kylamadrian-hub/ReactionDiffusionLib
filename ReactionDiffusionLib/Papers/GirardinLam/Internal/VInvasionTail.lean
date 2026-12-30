/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.Papers.GirardinLam.Internal.TerraceSub
public import ReactionDiffusionLib.Papers.GirardinLam.LambdaV
import ReactionDiffusionLib.Papers.GirardinLam.Internal.LVComparison
import ReactionDiffusionLib.Papers.GirardinLam.Internal.VTools
import ReactionDiffusionLib.Papers.GirardinLam.Internal.VInvasion
import ReactionDiffusionLib.Papers.GirardinLam.Internal.WaveSuperPair
import ReactionDiffusionLib.Papers.GirardinLam.Internal.Beta
import ReactionDiffusionLib.Papers.GirardinLam.Internal.LambdaU
import ReactionDiffusionLib.Foundations.ComPrinSuperSub.WeakMaxPrinUnboundedDomain

/-!
# Invasion by `v` up to a speed `S > 2√(rd)` set by a slow initial tail

L. Girardin, K.-Y. Lam, *Invasion of open space by two competitors*, Proc. London Math. Soc. 2019
(arXiv:1803.00454v5), §4.3 (the role of `v̲_δ` near `x = c₁t`, item 2 of Proposition 1.6).
Lean route: if `u ≤ Ae^{−Λ(x − σt)}` and `v₀ ≥ min(1, e^{−λ_v(S)x})`, `S > 2√(rd)`, then
`(u, v) → (0, 1)` on `(ν + ε)t < x < (S − ε)t` for every `ν ≥ max(σ, 2√(rd))`. On the moving
right half-line `{x > σt + B}`, `u ≤ θ`, and for every speed `s ∈ [s₀, s₁]`
(`2√(rd) < s₀`, `s₁ < S`) the function `A_w max(0, e^{−λξ} − Ke^{−(λ+η)ξ})`, `ξ = x − st − B`,
`λ = λ_v(s)` for the rate `r(1 − bθ)`, is a subsolution of the `v`-equation below `v₀`; its value
at `ξ̂ = (log K + 1)/η` is bounded below uniformly in `s`. This gives `v ≥ κ` on a cone, and
`tendsto_zero_one_of_cone` concludes.

## Main statements

* `GirardinLam.Internal.vTail_residual_le`
* `GirardinLam.Internal.v_invasion_tail`
-/

public section

namespace GirardinLam.Internal

open Set Filter Topology Real ReactionDiffusionLib ReactionDiffusionLib.Competition
  ReactionDiffusionLib.Comparison

/-- The residual of the `v`-subsolution (plain real algebra). -/
theorem vTail_residual_le {Aw e1 en K lm η s d r r₁ b u θ : ℝ} (hAw0 : 0 < Aw) (hAw1 : Aw ≤ 1)
    (he1 : 0 < e1) (hen : 0 < en) (he1en : e1 ≤ en) (hr : 0 < r) (hb : 0 ≤ b)
    (hr₁ : r₁ = r * (1 - b * θ)) (huθ : u ≤ θ) (hg0 : 0 < e1 - K * (e1 * en))
    (hchar : d * lm ^ 2 - s * lm + r₁ = 0) (hKp : r ≤ K * (η * (s - 2 * d * lm - d * η)))
    (hK0 : 0 ≤ K) :
    Aw * (-lm * e1 + K * (lm + η) * (e1 * en)) * -s -
        d * (Aw * (lm ^ 2 * e1 - K * (lm + η) ^ 2 * (e1 * en))) -
        r * (Aw * (e1 - K * (e1 * en))) * (1 - Aw * (e1 - K * (e1 * en)) - b * u) ≤ 0 := by
  set g := e1 - K * (e1 * en) with hg
  have hres : Aw * (-lm * e1 + K * (lm + η) * (e1 * en)) * -s -
      d * (Aw * (lm ^ 2 * e1 - K * (lm + η) ^ 2 * (e1 * en))) -
      r * (Aw * g) * (1 - Aw * g - b * u) =
      -(Aw * (K * (η * (s - 2 * d * lm - d * η))) * (e1 * en)) +
        Aw * g * (r * (Aw * g) + r * b * (u - θ)) := by
    rw [hg, hr₁] at *
    linear_combination (Aw * (K * (e1 * en) - e1)) * hchar
  rw [hres]
  have hgle : g ≤ e1 := by
    have : 0 ≤ K * (e1 * en) := by positivity
    rw [hg]; linarith
  have h1 : Aw * g * (r * b * (u - θ)) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (by positivity)
      (mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith))
  have h2 : Aw * g * (r * (Aw * g)) ≤ r * (Aw * (e1 * en)) := by
    have h3 : Aw * g ≤ Aw * e1 := mul_le_mul_of_nonneg_left hgle hAw0.le
    have h4 : (Aw * g) * (Aw * g) ≤ Aw * (e1 * en) := by
      have h5 : (Aw * g) * (Aw * g) ≤ (Aw * e1) * (Aw * e1) :=
        mul_le_mul h3 h3 (by positivity) (by positivity)
      have h6 : (Aw * e1) * (Aw * e1) ≤ Aw * (e1 * en) := by
        have : Aw * e1 * (Aw * e1) = Aw * (Aw * (e1 * e1)) := by ring
        rw [this]
        refine mul_le_mul_of_nonneg_left ?_ hAw0.le
        have : Aw * (e1 * e1) ≤ 1 * (e1 * en) :=
          mul_le_mul hAw1 (mul_le_mul_of_nonneg_left he1en he1.le) (by positivity) zero_le_one
        linarith
      linarith
    nlinarith
  have h7 : r * (Aw * (e1 * en)) ≤ Aw * (K * (η * (s - 2 * d * lm - d * η))) * (e1 * en) := by
    have := mul_le_mul_of_nonneg_right hKp (show 0 ≤ Aw * (e1 * en) by positivity)
    nlinarith
  nlinarith

theorem expG_le_one {lm η K y : ℝ} (hlm : 0 ≤ lm) (hK : 0 ≤ K) (hy : 0 ≤ y) :
    expG lm η K y ≤ 1 := by
  unfold expG
  have h1 : exp (-(lm * y)) ≤ 1 := exp_le_one_iff.2 (by nlinarith)
  have h2 : 0 ≤ K * exp (-((lm + η) * y)) := by positivity
  linarith

theorem pos_of_expG_pos {lm η K y : ℝ} (hη : 0 < η) (hK0 : 0 < K) (h : 0 < expG lm η K y) :
    Real.log K / η < y := by
  by_contra hcon; push Not at hcon
  exact absurd (expG_nonpos (Λ := lm) hη hK0 hcon) (not_le.2 h)

variable {d r a b : ℝ} {u₀ v₀ : ℝ → ℝ} {u v : ℝ → ℝ → ℝ}

/-- **Comparison of `v` with one exponential subsolution** on `{x ≥ σt + B}`, where `u ≤ θ`. -/
theorem v_ge_tailSub (hd : 0 < d) (hr : 0 < r) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hu₀I : ∀ x, u₀ x ∈ Icc (0 : ℝ) 1) (hv₀I : ∀ x, v₀ x ∈ Icc (0 : ℝ) 1)
    (hsol : IsLVClassicalSolution d r a b u₀ v₀ u v) {θ σ B s lm η K Aw : ℝ}
    (hθu : ∀ t, 0 ≤ t → ∀ x, σ * t + B ≤ x → u t x ≤ θ)
    (hchar : d * lm ^ 2 - s * lm + r * (1 - b * θ) = 0) (hlm : 0 < lm) (hη : 0 < η)
    (hηlm : η ≤ lm) (hK1 : 1 ≤ K) (hKp : r ≤ K * (η * (s - 2 * d * lm - d * η)))
    (hAw0 : 0 < Aw) (hAw1 : Aw ≤ 1) (hσs : σ ≤ s)
    (hinit : ∀ x, B ≤ x → max 0 (Aw * expG lm η K (x - B)) ≤ v₀ x) :
    ∀ t, 0 ≤ t → ∀ x, σ * t + B ≤ x → max 0 (Aw * expG lm η K (x - s * t - B)) ≤ v t x := by
  have hmem := lvClassical_mem_Icc hd hr ha hb hu₀I hv₀I hsol
  have hK0 : 0 < K := by linarith
  have hlogK : 0 ≤ Real.log K / η := div_nonneg (Real.log_nonneg hK1) hη.le
  set ℓ : ℝ → ℝ := fun t => σ * t + B with hℓ
  have hℓc : Continuous ℓ := by fun_prop
  set w₁ : ℝ × ℝ → ℝ := fun q => max 0 (Aw * expG lm η K (q.2 - s * q.1 - B)) with hw₁
  have hw₁c : Continuous w₁ := by
    have := continuous_expG lm η K; fun_prop
  set f : ℝ × ℝ → ℝ → ℝ := fun p z => r * z * (1 - z - b * u p.1 p.2) with hf
  set D := openRightHalf 0 ℓ with hD
  have hDo : IsOpen D := isOpen_openRightHalf hℓc.continuousOn
  have hDs : D ⊆ Ioi 0 ×ˢ univ := fun p hp => ⟨hp.1, trivial⟩
  have hw0 : ∀ q, 0 ≤ w₁ q := fun q => le_max_left _ _
  have hw1 : ∀ q, w₁ q ≤ 1 := by
    intro q
    refine max_le zero_le_one ?_
    by_cases h : 0 < expG lm η K (q.2 - s * q.1 - B)
    · have hy := pos_of_expG_pos hη hK0 h
      have := expG_le_one (η := η) hlm.le hK0.le (hlogK.trans hy.le) (K := K)
      nlinarith
    · push Not at h
      nlinarith
  have hF : ∀ y, HasDerivAt (fun y => Aw * expG lm η K y) (Aw * expG1 lm η K y) y :=
    fun y => (hasDerivAt_expG lm η K y).const_mul Aw
  have hG : ∀ y, HasDerivAt (fun y => Aw * expG1 lm η K y) (Aw * expG2 lm η K y) y :=
    fun y => (hasDerivAt_expG1 lm η K y).const_mul Aw
  have hGc : Continuous fun y => Aw * expG1 lm η K y := by
    have := continuous_expG1 lm η K; fun_prop
  have hHc : Continuous fun y => Aw * expG2 lm η K y := by
    have := continuous_expG2 lm η K; fun_prop
  have hsub : IsGenSubD d (fun _ => 0) f w₁ D := by
    refine ⟨hw₁c.continuousOn, fun q hq => ?_⟩
    by_cases hpos : 0 < expG lm η K (q.2 - s * q.1 - B)
    · have hy := pos_of_expG_pos hη hK0 hpos
      set O := D ∩ {q | Real.log K / η < q.2 - s * q.1 - B} with hO
      have hOo : IsOpen O := hDo.inter (isOpen_lt continuous_const (by fun_prop))
      refine ⟨O, hOo, ⟨hq, hy⟩, inter_subset_left,
        fun q => Aw * expG lm η K (q.2 - s * q.1 - B), _, _, _,
        hasC21_travel (c := s) (Y := B) hF hG hGc hHc, fun q' _ => le_max_right _ _,
        (max_eq_right (mul_pos hAw0 hpos).le).symm, ?_⟩
      simp only [parabolicOpD, hf]
      set ξ := q.2 - s * q.1 - B with hξ
      have hξ0 : 0 ≤ ξ := hlogK.trans hy.le
      have he2 : exp (-((lm + η) * ξ)) = exp (-(lm * ξ)) * exp (-(η * ξ)) := by
        rw [← exp_add]; ring_nf
      have he1en : exp (-(lm * ξ)) ≤ exp (-(η * ξ)) := exp_le_exp.2 (by nlinarith)
      have hg0 : 0 < exp (-(lm * ξ)) - K * (exp (-(lm * ξ)) * exp (-(η * ξ))) := by
        have := hpos; unfold expG at this; rwa [he2] at this
      have huq : u q.1 q.2 ≤ θ := hθu q.1 hq.1.le q.2 hq.2.le
      have key := vTail_residual_le (Aw := Aw) (K := K) (lm := lm) (η := η) (s := s) (d := d)
        (r := r) (b := b) hAw0 hAw1 (exp_pos _) (exp_pos _) he1en hr hb rfl huq hg0 hchar hKp
        hK0.le
      refine le_trans (le_of_eq ?_) key
      unfold expG expG1 expG2
      rw [he2]
      ring
    · push Not at hpos
      have hq0 : w₁ q = 0 := max_eq_left (mul_nonpos_of_nonneg_of_nonpos hAw0.le hpos)
      refine ⟨D, hDo, hq, subset_rfl, fun _ => 0, _, _, _, hasC21_const 0 D,
        fun q' _ => hw0 q', hq0.symm, ?_⟩
      simp [parabolicOpD, hf]
  obtain ⟨-, hV, -, hVeq⟩ := lvClassical_hasC21 hsol
  have hsup : IsGenSuperD d (fun _ => 0) f (Function.uncurry v) D :=
    (isGenSubD_superD_of_eq hDo (hV.mono hDs) fun p hp => by rw [hVeq p (hDs hp)]; rfl).2
  have hlip : ∀ M' > (0 : ℝ), ∃ L : ℝ, ∀ p ∈ D, ∀ z z' : ℝ, |z| ≤ M' → |z'| ≤ M' →
      |f p z - f p z'| ≤ L * |z - z'| := by
    intro M' _
    refine ⟨r * (1 + 2 * M' + b), fun p hp z z' hz hz' => ?_⟩
    have hu := hmem p.1 hp.1.le p.2
    have e1 : f p z - f p z' = r * ((z - z') * (1 - z - z' - b * u p.1 p.2)) := by
      simp only [hf]; ring
    rw [e1, abs_mul, abs_of_pos hr, abs_mul, mul_assoc, mul_comm |z - z'|]
    refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)) hr.le
    have h1 := abs_le.1 hz
    have h2 := abs_le.1 hz'
    have h3 : 0 ≤ b * u p.1 p.2 := mul_nonneg hb hu.1.1
    have h4 : b * u p.1 p.2 ≤ b := by nlinarith [hu.1.2]
    rw [abs_le]; constructor <;> linarith
  intro t ht x hx
  have hI0 : closedRightHalf 0 ℓ ∩ {p | p.1 ≤ t} ⊆ Ici 0 ×ˢ univ :=
    fun p hp => ⟨hp.1.1, trivial⟩
  have key := scalar_comparisonD_rightHalf (t₀ := 0) (T₁ := t) hd.le hℓc.continuousOn hlip
    hw₁c.continuousOn (hsol.2.1.mono hI0)
    ⟨1, fun p hp => ⟨abs_le.2 ⟨by linarith [hw0 p], hw1 p⟩, by
      have h1 := hmem p.1 hp.1.1 p.2
      exact abs_le.2 ⟨by change -1 ≤ v p.1 p.2; linarith [h1.2.1], h1.2.2⟩⟩⟩
    hsub hsup (fun y hy => by
      have := hinit y (by simpa [hℓ] using hy)
      simpa [hw₁, (hsol.2.2.2.2.2.1 y).2] using this)
    (fun t' ht' => by
      have hξ : (σ * t' + B) - s * t' - B ≤ Real.log K / η := by
        have : (σ - s) * t' ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by linarith) ht'.1
        linarith
      have h0 : w₁ (t', ℓ t') = 0 :=
        max_eq_left (mul_nonpos_of_nonneg_of_nonpos hAw0.le (expG_nonpos hη hK0 hξ))
      rw [h0]; exact (hmem t' ht'.1 _).2.1) (t, x) ⟨ht, hx⟩ le_rfl
  exact key

/-- The parameters of the exponential subsolutions of `v_invasion_tail`. -/
theorem exists_vTail_params (hd : 0 < d) (hr : 0 < r) (hb : 0 < b) {s₀ s₁ S : ℝ}
    (hs₀ : 2 * Real.sqrt (r * d) < s₀) (hs₀₁ : s₀ < s₁) (hs₁ : s₁ < S) :
    ∃ θ : ℝ, 0 < θ ∧ 0 < r * (1 - b * θ) ∧ r * (1 - b * θ) ≤ r ∧
      lambdaV d r S ≤ lambdaV d (r * (1 - b * θ)) s₁ := by
  have hsr : 0 ≤ 2 * Real.sqrt (r * d) := by positivity
  have hcont : Continuous fun θ : ℝ => lambdaV d (r * (1 - b * θ)) s₁ := by
    unfold lambdaV; fun_prop
  have hlt : lambdaV d r S < lambdaV d r s₁ :=
    lambdaV_strictAntiOn hd hr (Set.mem_Ici.2 (by linarith)) (Set.mem_Ici.2 (by linarith)) hs₁
  have h1 : ∀ᶠ θ in 𝓝 (0 : ℝ), lambdaV d r S < lambdaV d (r * (1 - b * θ)) s₁ :=
    hcont.continuousAt.eventually (lt_mem_nhds (by simpa using hlt))
  have h2 : ∀ᶠ θ in 𝓝 (0 : ℝ), θ < 1 / (2 * b) := gt_mem_nhds (by positivity)
  have h3 : ∀ᶠ θ in 𝓝[>] (0 : ℝ), lambdaV d r S < lambdaV d (r * (1 - b * θ)) s₁ ∧
      θ < 1 / (2 * b) := nhdsWithin_le_nhds (h1.and h2)
  have h4 : ∀ᶠ θ in 𝓝[>] (0 : ℝ), 0 < θ := self_mem_nhdsWithin
  obtain ⟨θ, ⟨hθ1, hθ2⟩, hθ0⟩ := (h3.and h4).exists
  have hbθ : b * θ < 1 / 2 := by
    rw [lt_div_iff₀ (by positivity)] at hθ2; linarith
  refine ⟨θ, hθ0, by nlinarith, ?_, hθ1.le⟩
  have : 0 ≤ b * θ := by positivity
  nlinarith

/-- One exponential subsolution evaluated at `ξ̂ = (log K + 1)/η`. -/
theorem vTail_point (hd : 0 < d) (hr : 0 < r) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hu₀I : ∀ x, u₀ x ∈ Icc (0 : ℝ) 1) (hv₀I : ∀ x, v₀ x ∈ Icc (0 : ℝ) 1)
    (hsol : IsLVClassicalSolution d r a b u₀ v₀ u v) {θ σ B₀ s lmS lm₀ η K lv : ℝ}
    (hθu : ∀ t, 0 ≤ t → ∀ x, σ * t + B₀ ≤ x → u t x ≤ θ)
    (hchar : d * lmS ^ 2 - s * lmS + r * (1 - b * θ) = 0) (hlmS0 : 0 < lmS) (hη0 : 0 < η)
    (hηs : η ≤ lmS) (hK1 : 1 ≤ K) (hKp : r ≤ K * (η * (s - 2 * d * lmS - d * η)))
    (hB₀ : 0 ≤ B₀) (hlmup : lmS ≤ lm₀) (hlv : lv ≤ lmS) (hσs : σ ≤ s)
    (hv₀ : ∀ x, min 1 (exp (-(lv * x))) ≤ v₀ x) :
    ∀ t, 0 ≤ t → exp (-(lm₀ * B₀)) * exp (-(lm₀ * ((Real.log K + 1) / η))) * (1 - exp (-1)) ≤
      v t (s * t + B₀ + (Real.log K + 1) / η) := by
  intro t ht
  set ξh := (Real.log K + 1) / η with hξh
  have hξh0 : 0 ≤ ξh := div_nonneg (by linarith [Real.log_nonneg hK1]) hη0.le
  set Aw := exp (-(lm₀ * B₀)) with hAw
  have hAw0 : 0 < Aw := exp_pos _
  have hAw1 : Aw ≤ 1 := exp_le_one_iff.2 (by nlinarith)
  have key := v_ge_tailSub hd hr ha hb hu₀I hv₀I hsol (θ := θ) (σ := σ) (B := B₀) (s := s)
    (lm := lmS) (η := η) (K := K) (Aw := Aw) hθu hchar hlmS0 hη0 hηs hK1 hKp hAw0 hAw1 hσs
    (fun x hx => by
      refine max_le ((hv₀I x).1) (le_trans ?_ (hv₀ x))
      have hx0 : 0 ≤ x := by linarith
      have h1 : expG lmS η K (x - B₀) ≤ exp (-(lmS * (x - B₀))) := by
        unfold expG
        have : 0 ≤ K * exp (-((lmS + η) * (x - B₀))) := by positivity
        linarith
      refine le_min ?_ ?_
      · have h2 := expG_le_one (η := η) hlmS0.le (by linarith : (0 : ℝ) ≤ K)
          (show 0 ≤ x - B₀ by linarith)
        nlinarith
      · have h2 : Aw * exp (-(lmS * (x - B₀))) ≤ exp (-(lv * x)) := by
          rw [hAw, ← exp_add]
          apply exp_le_exp.2
          have h3 : lmS * B₀ ≤ lm₀ * B₀ := mul_le_mul_of_nonneg_right hlmup hB₀
          have h4 : lv * x ≤ lmS * x := mul_le_mul_of_nonneg_right hlv hx0
          linarith
        have := mul_le_mul_of_nonneg_left h1 hAw0.le
        linarith) t ht (s * t + B₀ + ξh) (by nlinarith)
  have e : s * t + B₀ + ξh - s * t - B₀ = ξh := by ring
  rw [e] at key
  have hKe : K * exp (-(η * ξh)) = exp (-1) := by
    have : η * ξh = Real.log K + 1 := by rw [hξh]; field_simp
    rw [this, neg_add, exp_add, exp_neg (Real.log K), exp_log (by linarith)]
    field_simp
  have hval : expG lmS η K ξh = exp (-(lmS * ξh)) * (1 - exp (-1)) := by
    unfold expG
    have e2 : exp (-((lmS + η) * ξh)) = exp (-(lmS * ξh)) * exp (-(η * ξh)) := by
      rw [← exp_add]; ring_nf
    rw [e2, ← hKe]; ring
  rw [hval] at key
  have h1 : exp (-(lm₀ * ξh)) ≤ exp (-(lmS * ξh)) := exp_le_exp.2 (by nlinarith)
  have h2 : 0 ≤ 1 - exp (-1) := by
    have : exp (-1) < 1 := by rw [← exp_zero]; exact exp_lt_exp.2 (by norm_num)
    linarith
  have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 hAw0.le) h2
  exact (le_trans (by linarith) (le_max_right _ _)).trans key

/-- From pointwise lower bounds along all speeds `s ∈ [s₀, s₁]` to convergence to `(0, 1)`. -/
theorem v_invasion_of_points (hd : 0 < d) (hr : 0 < r) (ha : 0 ≤ a) (hb : 0 < b)
    (hu₀I : ∀ x, u₀ x ∈ Icc (0 : ℝ) 1) (hv₀I : ∀ x, v₀ x ∈ Icc (0 : ℝ) 1)
    (hsol : IsLVClassicalSolution d r a b u₀ v₀ u v) {A' Λ σ κ s₀ s₁ B₀ ξh ε : ℝ}
    (hΛ : 0 < Λ) (hA' : 0 ≤ A') (hu' : ∀ t, 0 ≤ t → ∀ x, u t x ≤ A' * exp (-(Λ * (x - σ * t))))
    (hκ0 : 0 < κ) (hσs₀ : σ < s₀) (hBξ : 0 ≤ B₀ + ξh) (hε : 0 < ε)
    (hpoint : ∀ s, s₀ ≤ s → s ≤ s₁ → ∀ t, 0 ≤ t → κ ≤ v t (s * t + B₀ + ξh)) :
    ∀ η' : ℝ, 0 < η' → ∀ᶠ t in atTop, ∀ x, (s₀ + ε / 8 + ε / 8) * t ≤ x →
      x ≤ (s₁ - ε / 8 - ε / 8) * t → |u t x| + |v t x - 1| ≤ η' := by
  intro η' hη'
  -- the cone
  set T := max 1 (8 * (B₀ + ξh) / ε) with hT
  have hconeV : ∀ t, T ≤ t → ∀ x, (s₀ + ε / 8) * t - 0 ≤ x → x ≤ (s₁ - ε / 8) * t - 0 →
      κ ≤ v t x := by
    intro t ht x h1 h2
    have ht1 : 1 ≤ t := (le_max_left _ _).trans ht
    have ht8 : 8 * (B₀ + ξh) / ε ≤ t := (le_max_right _ _).trans ht
    rw [div_le_iff₀ hε] at ht8
    have ht0 : 0 < t := by linarith
    set s := (x - B₀ - ξh) / t with hs
    have hxs : x = s * t + B₀ + ξh := by rw [hs]; field_simp; ring
    have hs0 : s₀ ≤ s := by rw [hs, le_div_iff₀ ht0]; nlinarith
    have hs1 : s ≤ s₁ := by rw [hs, div_le_iff₀ ht0]; nlinarith
    rw [hxs]
    exact hpoint s hs0 hs1 t ht0.le
  have hconeU : ∀ η'' > (0 : ℝ), ∀ᶠ t in atTop, ∀ x, (s₀ + ε / 8) * t - 0 ≤ x →
      x ≤ (s₁ - ε / 8) * t - 0 → u t x ≤ η'' := by
    intro η'' hη''
    have hlim : Tendsto (fun t : ℝ => A' * exp (-(Λ * ((s₀ - σ) * t)))) atTop (𝓝 0) := by
      have h1 : Tendsto (fun t : ℝ => Λ * ((s₀ - σ) * t)) atTop atTop :=
        (tendsto_id.const_mul_atTop (by linarith)).const_mul_atTop hΛ
      simpa using (tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp h1)).const_mul A'
    filter_upwards [hlim.eventually (gt_mem_nhds hη''), eventually_ge_atTop 0] with t h ht x
      hx _
    refine (hu' t ht x).trans (le_trans ?_ h.le)
    refine mul_le_mul_of_nonneg_left (exp_le_exp.2 ?_) hA'
    have : (s₀ - σ) * t ≤ x - σ * t := by nlinarith
    nlinarith
  exact tendsto_zero_one_of_cone hd hr ha hb.le hu₀I hv₀I hsol hκ0 hconeV hconeU
    (ε / 8) (by positivity) η' hη'


/-- **`v` invades up to `S`**: with `u ≤ Ae^{−Λ(x − σt)}` and
`v₀ ≥ min(1, e^{−λ_v(S)x})`, `(u, v) → (0, 1)` on `(ν + ε)t < x < (S − ε)t` for
`ν ≥ max(σ, 2√(rd))` (the range is empty unless `S > ν + 2ε`). -/
theorem v_invasion_tail (hd : 0 < d) (hr : 0 < r) (ha : 0 ≤ a) (hb : 0 < b)
    (hu₀I : ∀ x, u₀ x ∈ Icc (0 : ℝ) 1) (hv₀I : ∀ x, v₀ x ∈ Icc (0 : ℝ) 1)
    (hsol : IsLVClassicalSolution d r a b u₀ v₀ u v) {A Λ σ S ν : ℝ} (hΛ : 0 < Λ)
    (hu : ∀ t, 0 ≤ t → ∀ x, u t x ≤ A * exp (-(Λ * (x - σ * t))))
    (hv₀ : ∀ x, min 1 (exp (-(lambdaV d r S * x))) ≤ v₀ x) (hνσ : σ ≤ ν)
    (hνrd : 2 * Real.sqrt (r * d) ≤ ν) :
    ∀ ε > (0 : ℝ), ∀ η > (0 : ℝ), ∀ᶠ t in atTop, ∀ x, (ν + ε) * t < x →
      x < (S - ε) * t → |u t x| + |v t x - 1| ≤ η := by
  intro ε hε η' hη'
  have hmem := lvClassical_mem_Icc hd hr ha hb.le hu₀I hv₀I hsol
  by_cases hemp : S - ν ≤ 2 * ε
  · filter_upwards [eventually_ge_atTop 0] with t ht x h1 h2
    exfalso
    have : (S - ε) * t ≤ (ν + ε) * t := mul_le_mul_of_nonneg_right (by linarith) ht
    linarith
  push Not at hemp
  set s₀ := ν + ε / 2 with hs₀
  set s₁ := S - ε / 2 with hs₁
  have hsr0 : 0 ≤ 2 * Real.sqrt (r * d) := by positivity
  obtain ⟨θ, hθ0, hr₁0, hr₁r, hlvθ⟩ := exists_vTail_params hd hr hb
    (show 2 * Real.sqrt (r * d) < s₀ by linarith) (show s₀ < s₁ by linarith)
    (show s₁ < S by linarith)
  set r₁ := r * (1 - b * θ) with hr₁
  set lv := lambdaV d r S with hlv
  have hlv0 : 0 < lv := lambdaV_pos hd hr (by linarith)
  -- the rates `λ(s)`
  have hsq : ∀ s, s₀ ≤ s → 4 * r₁ * d ≤ s ^ 2 := by
    intro s hs
    have h1 : (2 * Real.sqrt (r * d)) ^ 2 = 4 * (r * d) := by
      rw [mul_pow, Real.sq_sqrt (by positivity)]; norm_num
    have h2 : 2 * Real.sqrt (r * d) < s := by linarith
    have h3 : r₁ * d ≤ r * d := mul_le_mul_of_nonneg_right hr₁r hd.le
    nlinarith
  have hsr₁ : 2 * Real.sqrt (r₁ * d) ≤ s₀ := by
    have : Real.sqrt (r₁ * d) ≤ Real.sqrt (r * d) :=
      Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right hr₁r hd.le)
    linarith
  have hanti := lambdaV_strictAntiOn (r := r₁) hd hr₁0
  have hlmlow : ∀ s, s₀ ≤ s → s ≤ s₁ → lambdaV d r₁ s₁ ≤ lambdaV d r₁ s := fun s h1 h2 =>
    hanti.antitoneOn (Set.mem_Ici.2 (by linarith)) (Set.mem_Ici.2 (by linarith)) h2
  have hlmup : ∀ s, s₀ ≤ s → lambdaV d r₁ s ≤ lambdaV d r₁ s₀ := fun s h1 =>
    hanti.antitoneOn (Set.mem_Ici.2 hsr₁) (Set.mem_Ici.2 (by linarith)) h1
  set p₀ := Real.sqrt (s₀ ^ 2 - 4 * r₁ * d) with hp₀
  have hp₀0 : 0 < p₀ := by
    apply Real.sqrt_pos.2
    have h1 : (2 * Real.sqrt (r * d)) ^ 2 = 4 * (r * d) := by
      rw [mul_pow, Real.sq_sqrt (by positivity)]; norm_num
    have h2 : 2 * Real.sqrt (r * d) < s₀ := by linarith
    have h3 : r₁ * d ≤ r * d := mul_le_mul_of_nonneg_right hr₁r hd.le
    nlinarith
  have hgap : ∀ s, s₀ ≤ s → p₀ ≤ s - 2 * d * lambdaV d r₁ s := by
    intro s hs
    rw [two_mul_lambdaV hd]
    have : p₀ ≤ Real.sqrt (s ^ 2 - 4 * r₁ * d) := by
      apply Real.sqrt_le_sqrt
      have : s₀ ^ 2 ≤ s ^ 2 := by nlinarith
      linarith
    linarith
  set lm₁ := lambdaV d r₁ s₁ with hlm₁
  have hlm₁0 : 0 < lm₁ := lambdaV_pos hd hr₁0 (by linarith)
  set η := min lm₁ (p₀ / (2 * d)) with hη
  have hη0 : 0 < η := lt_min hlm₁0 (by positivity)
  have hηd : d * η ≤ p₀ / 2 := by
    have := min_le_right lm₁ (p₀ / (2 * d))
    rw [le_div_iff₀ (by positivity)] at this; linarith
  set K := max 1 (r / (η * (p₀ / 2))) with hK
  have hK1 : 1 ≤ K := le_max_left _ _
  have hKp : ∀ s, s₀ ≤ s → r ≤ K * (η * (s - 2 * d * lambdaV d r₁ s - d * η)) := by
    intro s hs
    have h1 : p₀ / 2 ≤ s - 2 * d * lambdaV d r₁ s - d * η := by linarith [hgap s hs]
    have h2 : r ≤ K * (η * (p₀ / 2)) := by
      have := le_max_right 1 (r / (η * (p₀ / 2)))
      rw [div_le_iff₀ (by positivity)] at this; linarith
    have h3 : K * (η * (p₀ / 2)) ≤ K * (η * (s - 2 * d * lambdaV d r₁ s - d * η)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1 hη0.le) (by linarith)
    linarith
  -- `u ≤ θ` on `{x ≥ σt + B}`
  set A' := max A 0 with hA'
  have hu' : ∀ t, 0 ≤ t → ∀ x, u t x ≤ A' * exp (-(Λ * (x - σ * t))) := fun t ht x =>
    (hu t ht x).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (exp_pos _).le)
  obtain ⟨B, hB⟩ := eventually_atTop.1 (((tendsto_exp_atBot.comp
    (tendsto_neg_atTop_atBot.comp (tendsto_id.const_mul_atTop hΛ))).const_mul A').eventually
    (gt_mem_nhds (show A' * 0 < θ by simpa using hθ0)))
  set B₀ := max B 0 with hB₀
  have hB₀0 : 0 ≤ B₀ := le_max_right _ _
  have hθu : ∀ t, 0 ≤ t → ∀ x, σ * t + B₀ ≤ x → u t x ≤ θ := by
    intro t ht x hx
    refine (hu' t ht x).trans ?_
    have h1 := hB B₀ (le_max_left _ _)
    simp only [Function.comp, id] at h1
    have h2 : exp (-(Λ * (x - σ * t))) ≤ exp (-(Λ * B₀)) :=
      exp_le_exp.2 (by nlinarith)
    have := mul_le_mul_of_nonneg_left h2 (le_max_right A 0)
    linarith
  -- the uniform lower bound
  set lm₀ := lambdaV d r₁ s₀ with hlm₀
  set Aw := exp (-(lm₀ * B₀)) with hAw
  have hAw0 : 0 < Aw := exp_pos _
  have hlm₀0 : 0 < lm₀ := lambdaV_pos hd hr₁0 (by linarith)
  have hAw1 : Aw ≤ 1 := exp_le_one_iff.2 (by nlinarith)
  set ξh := (Real.log K + 1) / η with hξh
  have hξh0 : 0 ≤ ξh := div_nonneg (by linarith [Real.log_nonneg hK1]) hη0.le
  set κ := Aw * exp (-(lm₀ * ξh)) * (1 - exp (-1)) with hκ
  have hκ0 : 0 < κ := by
    have : exp (-1) < 1 := by rw [← exp_zero]; exact exp_lt_exp.2 (by norm_num)
    have := exp_pos (-(lm₀ * ξh))
    positivity
  have hpoint : ∀ s, s₀ ≤ s → s ≤ s₁ → ∀ t, 0 ≤ t → κ ≤ v t (s * t + B₀ + ξh) := by
    intro s hs0 hs1 t ht
    have hls := hlmlow s hs0 hs1
    have hls0 : 0 < lambdaV d r₁ s := lt_of_lt_of_le hlm₁0 hls
    exact vTail_point hd hr ha hb.le hu₀I hv₀I hsol hθu (lambdaV_char (r := r₁) hd (hsq s hs0))
      hls0 hη0 ((min_le_left _ _).trans hls) hK1 (hKp s hs0) hB₀0 (hlmup s hs0)
      (hlvθ.trans hls) (by linarith) hv₀ t ht
  have hκB : 0 ≤ B₀ + ξh := by linarith
  have := v_invasion_of_points hd hr ha hb hu₀I hv₀I hsol hΛ (le_max_right A 0) hu' hκ0
    (show σ < s₀ by linarith) hκB hε hpoint η'
  filter_upwards [this hη', eventually_ge_atTop 0] with t h ht x hx1 hx2
  refine h x ?_ ?_
  · have : (s₀ + ε / 8 + ε / 8) * t ≤ (ν + ε) * t :=
      mul_le_mul_of_nonneg_right (by rw [hs₀]; linarith) ht
    linarith
  · have : (S - ε) * t ≤ (s₁ - ε / 8 - ε / 8) * t :=
      mul_le_mul_of_nonneg_right (by rw [hs₁]; linarith) ht
    linarith

end GirardinLam.Internal

end
