/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.LamLou.Internal.Ch01KS.KSUnit
public import PaperLib.Analysis.NonlinearParabolicRegularity.ParabolicInkSpots
public import PaperLib.Analysis.NonlinearParabolicRegularity.EvansKrylov.ParabolicCovering

/-!
# From a dense dyadic box to positivity on its time-shifted parent (internal)

Towards Lam–Lou, Theorem 1.2.5. In rescaled coordinates `X = (x₀ + ρ y, τ + ρ² s)`, let
`Q = Q(k, m) × [j h_k, (j + 1) h_k)` be a parabolic dyadic box (`h_k = h₀ 4^k`, `k ≤ 0`). If
`u ≥ 0` is a continuous strong supersolution of `L₀ u ≥ 0` and `{u ≥ M s}` fills a fraction
`> 1 − μ` of `Q`, then `u ≥ s` on `B̄_{2 · 2^k √n}(centre) × [(j + 1) h_k, (j + 12) h_k]`, which
contains the time-shifted parent box of `Q`.

Proof: Chen, Ch. 7, Lemma 3.1 (`density_positivity_ks`) on a cylinder inside `Q` gives
`u ≥ M s / 2` on a small ball at a time just below the top of `Q`; finitely many applications of
Chen, Ch. 7, Lemma 3.2 (`expansion_ks`) carry this positivity, with a factor `γ` each time, over
the whole forward region.

## Main statements

* `ReactionDiffusionLib.LamLou.Internal.Ch01KS.measure_lt_of_dense`
* `ReactionDiffusionLib.LamLou.Internal.Ch01KS.box_lower`

## References

* Y.-Z. Chen, *Second Order Parabolic Partial Differential Equations* (in Chinese), Peking
  University Press, 2003, Ch. 7, Lemmas 3.1, 3.2, pp. 164–165.
-/

public section

noncomputable section

namespace ReactionDiffusionLib.LamLou.Internal.Ch01KS

open MeasureTheory Set Filter TauCeti TauCeti.PDE Metric ReactionDiffusionLib.ParabolicEmbedding
open scoped ENNReal Topology

variable {n : ℕ}

local notation "𝔼" => EuclideanSpace ℝ (Fin n)

/-- The identification `(Fin n → ℝ) × ℝ → ℝⁿ × ℝ`. -/
@[expose] def toE (z : (Fin n → ℝ) × ℝ) : 𝔼 × ℝ := (WithLp.toLp 2 z.1, z.2)

theorem measurePreserving_toE : MeasurePreserving (toE (n := n)) volume volume := by
  have e : (toE (n := n)) = Prod.map (WithLp.toLp 2) id := rfl
  rw [e, Measure.volume_eq_prod, Measure.volume_eq_prod]
  exact (PiLp.volume_preserving_toLp (Fin n)).prod (MeasurePreserving.id volume)

theorem continuous_toE : Continuous (toE (n := n)) := by
  unfold toE
  exact ((PiLp.continuous_toLp 2 _).comp continuous_fst).prodMk continuous_snd

theorem dist_pscale_fst (x₀ : 𝔼) {ρ : ℝ} (hρ : 0 < ρ) (y c : 𝔼) :
    dist (x₀ + ρ • y) (x₀ + ρ • c) = ρ * dist y c := by
  rw [dist_add_left, dist_smul₀, Real.norm_eq_abs, abs_of_pos hρ]

/-- **The measure transfer.** If `{u ≥ ℓ}` fills a fraction `> 1 − μ` of the box `Q` (in
rescaled coordinates), then `{u < ℓ}` has measure `≤ ρ^{n+2} μ |Q|` in the open cylinder
inscribed in the image of `Q`. -/
theorem measure_lt_of_dense {h₀ μ ρ ℓ τ : ℝ} (hμ : 0 < μ) (hμ1 : μ < 1) (hρ : 0 < ρ) (x₀ : 𝔼)
    {U : Set (𝔼 × ℝ)} {u : 𝔼 × ℝ → ℝ} (hc : ContinuousOn u U) (q : ℤ × (Fin n → ℤ) × ℤ)
    (hQdU : ball (x₀ + ρ • eCenter q.1 q.2.1) (ρ * (2 : ℝ) ^ q.1 / 2) ×ˢ
      Ioo (τ + ρ ^ 2 * (q.2.2 * parabolicStep h₀ q.1))
        (τ + ρ ^ 2 * ((q.2.2 + 1) * parabolicStep h₀ q.1)) ⊆ U)
    (hd : ENNReal.ofReal (1 - μ) * volume (parabolicBox h₀ q) <
      volume ({z | ℓ ≤ u (pscale x₀ τ ρ (toE z))} ∩ parabolicBox h₀ q)) :
    volume ((ball (x₀ + ρ • eCenter q.1 q.2.1) (ρ * (2 : ℝ) ^ q.1 / 2) ×ˢ
      Ioo (τ + ρ ^ 2 * (q.2.2 * parabolicStep h₀ q.1))
        (τ + ρ ^ 2 * ((q.2.2 + 1) * parabolicStep h₀ q.1))) ∩ {X | u X < ℓ}) ≤
      ENNReal.ofReal (ρ ^ (n + 2) * (μ * (h₀ * ((2 : ℝ) ^ q.1) ^ (n + 2)))) := by
  set Qd := ball (x₀ + ρ • eCenter q.1 q.2.1) (ρ * (2 : ℝ) ^ q.1 / 2) ×ˢ
      Ioo (τ + ρ ^ 2 * (q.2.2 * parabolicStep h₀ q.1))
        (τ + ρ ^ 2 * ((q.2.2 + 1) * parabolicStep h₀ q.1)) with hQd
  have hQdo : IsOpen Qd := isOpen_ball.prod isOpen_Ioo
  set B := Qd ∩ {X | u X < ℓ} with hB
  have hBo : IsOpen B := (hc.mono hQdU).isOpen_inter_preimage hQdo isOpen_Iio
  set A' := toE ⁻¹' (pscale x₀ τ ρ ⁻¹' B) with hA'
  have hA'o : IsOpen A' := (hBo.preimage (continuous_pscale x₀ τ ρ)).preimage continuous_toE
  have hvol : volume B = ENNReal.ofReal (ρ ^ (n + 2)) * volume A' := by
    rw [hA', measurePreserving_toE.measure_preimage
      (hBo.preimage (continuous_pscale x₀ τ ρ)).measurableSet.nullMeasurableSet,
      volume_preimage_pscale x₀ τ hρ, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
      mul_inv_cancel₀ (by positivity), ENNReal.ofReal_one, one_mul]
  set E := {z | ℓ ≤ u (pscale x₀ τ ρ (toE z))} ∩ parabolicBox h₀ q with hE
  have hA'box : A' ⊆ parabolicBox h₀ q := by
    intro z hz
    obtain ⟨⟨hz1, hz2⟩, -⟩ := hz
    simp only [pscale, toE, mem_ball] at hz1
    simp only [pscale, toE, mem_Ioo] at hz2
    rw [dist_pscale_fst x₀ hρ] at hz1
    have hd1 : dist (WithLp.toLp 2 z.1) (eCenter q.1 q.2.1) < (2 : ℝ) ^ q.1 / 2 := by
      have : ρ * dist (WithLp.toLp 2 z.1) (eCenter q.1 q.2.1) < ρ * ((2 : ℝ) ^ q.1 / 2) := by
        linarith
      exact lt_of_mul_lt_mul_left this hρ.le
    have hmem := ball_subset_eCube q.1 q.2.1 (mem_ball.mpr hd1)
    have hρ2 : 0 < ρ ^ 2 := by positivity
    refine mem_parabolicBox.mpr ⟨hmem, mem_parabolicTimeInterval.mpr ⟨?_, ?_⟩⟩
    · exact (lt_of_mul_lt_mul_left (by linarith [hz2.1]) hρ2.le).le
    · exact lt_of_mul_lt_mul_left (by linarith [hz2.2]) hρ2.le
  have hdisj : Disjoint E A' := by
    rw [Set.disjoint_left]
    intro z hzE hzA
    have h1 : ℓ ≤ u (pscale x₀ τ ρ (toE z)) := hzE.1
    have h2 : u (pscale x₀ τ ρ (toE z)) < ℓ := hzA.2
    linarith
  have hsum : volume E + volume A' ≤ volume (parabolicBox h₀ q) := by
    rw [← measure_union hdisj hA'o.measurableSet]
    exact measure_mono (union_subset inter_subset_right hA'box)
  have hfin := volume_parabolicBox_ne_top (n := n) h₀ q
  have haf : volume A' ≠ ⊤ := ne_top_of_le_ne_top hfin
    (le_trans le_add_self hsum)
  have hX : ENNReal.ofReal (1 - μ) * volume (parabolicBox h₀ q) ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin
  have hsplit : volume (parabolicBox h₀ q) = ENNReal.ofReal μ * volume (parabolicBox h₀ q) +
      ENNReal.ofReal (1 - μ) * volume (parabolicBox h₀ q) := by
    rw [← add_mul, ← ENNReal.ofReal_add hμ.le (by linarith)]
    simp
  have hlt : volume A' < ENNReal.ofReal μ * volume (parabolicBox h₀ q) := by
    have h1 : volume A' + ENNReal.ofReal (1 - μ) * volume (parabolicBox h₀ q) <
        ENNReal.ofReal μ * volume (parabolicBox h₀ q) +
          ENNReal.ofReal (1 - μ) * volume (parabolicBox h₀ q) := by
      calc volume A' + ENNReal.ofReal (1 - μ) * volume (parabolicBox h₀ q)
          < volume A' + volume E := ENNReal.add_lt_add_left haf hd
        _ = volume E + volume A' := add_comm _ _
        _ ≤ _ := hsum.trans_eq hsplit
    exact (ENNReal.add_lt_add_iff_right hX).mp h1
  rw [hvol, ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ ρ ^ (n + 2))]
  refine mul_le_mul_right (hlt.le.trans ?_) _
  rw [volume_parabolicBox, ← ENNReal.ofReal_mul hμ.le]

/-- **From a dense box to positivity on its forward region.** -/
theorem box_lower (hn : 0 < n) {lam Λ : ℝ} (hlam : 0 < lam) (hΛ : 0 ≤ Λ) :
    ∃ h₀ M μ : ℝ, 1 ≤ h₀ ∧ 1 < M ∧ 0 < μ ∧ μ ≤ 1 / 2 ∧
      ∀ (x₀ : 𝔼) (τ ρ : ℝ) (U : Set (𝔼 × ℝ)) (u : 𝔼 × ℝ → ℝ) (s : ℝ)
        (q : ℤ × (Fin n → ℤ) × ℤ) (y : 𝔼) (t T₁ : ℝ),
      KSSuper lam Λ U u → 0 < ρ → ρ ≤ 1 → 0 < s → q.1 ≤ 0 →
      ball (x₀ + ρ • eCenter q.1 q.2.1) (ρ * (8 * √(n : ℝ) + 1) * (2 : ℝ) ^ q.1) ×ˢ
        Ioo (τ + ρ ^ 2 * (q.2.2 * parabolicStep h₀ q.1)) T₁ ⊆ U →
      τ + ρ ^ 2 * t < T₁ →
      ENNReal.ofReal (1 - μ) * volume (parabolicBox h₀ q) <
        volume ({z | M * s ≤ u (pscale x₀ τ ρ (toE z))} ∩ parabolicBox h₀ q) →
      dist y (eCenter q.1 q.2.1) ≤ 2 * (2 : ℝ) ^ q.1 * √(n : ℝ) →
      (q.2.2 + 1) * parabolicStep h₀ q.1 ≤ t → t ≤ (q.2.2 + 12) * parabolicStep h₀ q.1 →
      s ≤ u (pscale x₀ τ ρ (y, t)) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hsn : 0 < √(n : ℝ) := Real.sqrt_pos.2 hn'
  have hsn1 : 1 ≤ √(n : ℝ) := Real.one_le_sqrt.mpr (by exact_mod_cast hn)
  have hsq : √(n : ℝ) ^ 2 = n := Real.sq_sqrt hn'.le
  set ε : ℝ := 1 / (32 * √(n : ℝ)) with hεdef
  have hε : 0 < ε := by positivity
  have hε32 : ε ≤ 1 / 32 := by
    rw [hεdef]; exact one_div_le_one_div_of_le (by norm_num) (by linarith)
  have hε2 : ε ^ 2 ≤ 1 / 1024 := by
    have := pow_le_pow_left₀ hε.le hε32 2; norm_num at this ⊢; linarith
  have hε1 : ε ^ 2 < 1 / 2 := by linarith
  obtain ⟨N, hN, γ, hγ, hexp⟩ :=
    expansion_ks (R₀ := 4 * √(n : ℝ)) hn hlam hΛ (by positivity) hε hε1
  obtain ⟨μd, hμd, hdp⟩ := density_positivity_ks (Λ := Λ) (R₀ := 1) (r' := 1 / 2) hn hlam
    one_pos (by norm_num) (by norm_num)
  set g : ℝ := min γ 1 with hgdef
  have hg0 : 0 < g := lt_min hγ one_pos
  have hg1 : g ≤ 1 := min_le_right _ _
  have hgγ : g ≤ γ := min_le_left _ _
  set h₀ : ℝ := max 1 (32 * n / N) with hh₀def
  have hh₀1 : 1 ≤ h₀ := le_max_left _ _
  have hh₀N : 32 * n ≤ h₀ * N := by
    have := le_max_right 1 (32 * (n : ℝ) / N)
    rwa [div_le_iff₀ hN] at this
  set m : ℕ := ⌈11 * N * h₀ / (8 * n)⌉₊ with hmdef
  have hm : 11 * N * h₀ ≤ (m : ℝ) * (8 * n) := by
    have := Nat.le_ceil (11 * N * h₀ / (8 * n))
    rwa [div_le_iff₀ (by positivity)] at this
  have hgm0 : 0 < g ^ (m + 1) := pow_pos hg0 _
  have hgm1 : g ^ (m + 1) ≤ 1 := pow_le_one₀ hg0.le hg1
  set M : ℝ := 2 / g ^ (m + 1) with hMdef
  set μ : ℝ := min (μd / (h₀ * 4 ^ (n + 2))) (1 / 2) with hμdef
  have hμ0 : 0 < μ := lt_min (by positivity) (by norm_num)
  have hμ2 : μ ≤ 1 / 2 := min_le_right _ _
  refine ⟨h₀, M, μ, hh₀1, ?_, hμ0, hμ2, ?_⟩
  · rw [hMdef, lt_div_iff₀ hgm0]; linarith
  intro x₀ τ ρ U u s q y t T₁ hU hρ hρ1 hs hk hdom ht1 hd hy ht_lo ht_hi
  have hsk0 : (0 : ℝ) < (2 : ℝ) ^ q.1 := zpow_pos two_pos _
  have hsk1 : (2 : ℝ) ^ q.1 ≤ 1 := zpow_le_one_of_nonpos₀ one_le_two hk
  have hρs1 : ρ * (2 : ℝ) ^ q.1 ≤ 1 := by
    have := mul_le_mul hρ1 hsk1 hsk0.le zero_le_one
    linarith
  set sk : ℝ := (2 : ℝ) ^ q.1 with hskdef
  set c : 𝔼 := eCenter q.1 q.2.1 with hcdef
  set j : ℝ := (q.2.2 : ℝ) with hjdef
  set xc : 𝔼 := x₀ + ρ • c with hxcdef
  set h : ℝ := parabolicStep h₀ q.1 with hhdef
  have hh : h = h₀ * sk ^ 2 := parabolicStep_eq h₀ q.1
  have hh₀0 : 0 < h₀ := by linarith
  have hh0 : 0 < h := by rw [hh]; positivity
  set P : ℝ := ρ ^ 2 * sk ^ 2 with hPdef
  have hP : 0 < P := by positivity
  have hρh : ρ ^ 2 * h = h₀ * P := by rw [hh, hPdef]; ring
  have hPh : P ≤ ρ ^ 2 * h := by rw [hρh]; exact le_mul_of_one_le_left hP.le hh₀1
  set R : ℝ := ρ * sk / 4 with hRdef
  have hR : 0 < R := by positivity
  set R' : ℝ := 4 * √(n : ℝ) * (ρ * sk) with hR'def
  have hR' : 0 < R' := by positivity
  have hR'le : R' ≤ 4 * √(n : ℝ) := by
    rw [hR'def]
    exact mul_le_of_le_one_right (by positivity) hρs1
  have hRR : R' ^ 2 = 16 * n * P := by rw [hR'def, hPdef]; ring_nf; rw [hsq]; ring
  set L : ℝ := R' ^ 2 / (2 * N) with hLdef
  set L' : ℝ := R' ^ 2 * (1 / 2 - ε ^ 2) / N with hL'def
  have hL0 : 0 < L' := div_pos (mul_pos (by positivity) (by linarith)) hN
  have hLL : L' ≤ L := by
    rw [hL'def, hLdef, show R' ^ 2 / (2 * N) = R' ^ 2 * (1 / 2) / N by ring]
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (by linarith [sq_nonneg ε]) (sq_nonneg R')) hN.le
  have hLh : L ≤ ρ ^ 2 * h / 4 := by
    rw [hLdef, hRR, hρh, div_le_div_iff₀ (by positivity) (by norm_num)]
    have := mul_le_mul_of_nonneg_right hh₀N (by positivity : (0 : ℝ) ≤ 2 * P)
    linarith
  have hsum : R' ^ 2 * (1 - ε ^ 2) / N = L' + L := by
    rw [hL'def, hLdef]; field_simp; ring
  have hlow : ε ^ 2 * R' ^ 2 / (2 * N) ≤ L := by
    rw [hLdef, mul_div_assoc]
    have : 0 ≤ R' ^ 2 / (2 * N) := by positivity
    exact mul_le_of_le_one_left this (by linarith)
  have hρs : 0 < ρ * sk := mul_pos hρ hsk0
  have hbig : ρ * sk ≤ ρ * (8 * √(n : ℝ) + 1) * sk - 8 * √(n : ℝ) * (ρ * sk) := by
    ring_nf; exact le_rfl
  have hball2 : ∀ r₁, r₁ ≤ ρ * (8 * √(n : ℝ) + 1) * sk → ball xc r₁ ⊆
      ball (x₀ + ρ • eCenter q.1 q.2.1) (ρ * (8 * √(n : ℝ) + 1) * (2 : ℝ) ^ q.1) :=
    fun r₁ hr₁ => ball_subset_ball hr₁
  set t₀ : ℝ := τ + ρ ^ 2 * ((j + 1) * h) - L' with ht₀def
  -- positivity at time `t₀` from the density
  have hQdU : ball xc (ρ * sk / 2) ×ˢ Ioo (τ + ρ ^ 2 * (j * h)) (τ + ρ ^ 2 * ((j + 1) * h)) ⊆
      U := by
    have h8 := mul_nonneg (by positivity : (0 : ℝ) ≤ 8 * √(n : ℝ)) hρs.le
    refine (Set.prod_mono (hball2 _ (by linarith)) (Ioo_subset_Ioo_right ?_)).trans hdom
    have : ρ ^ 2 * ((j + 1) * h) ≤ ρ ^ 2 * t := mul_le_mul_of_nonneg_left ht_lo (by positivity)
    linarith
  have hdens := measure_lt_of_dense (ℓ := M * s) hμ0 (by linarith) hρ x₀ hU.2.1 q hQdU hd
  have hcyl : closedBall xc R ×ˢ Icc (t₀ - R ^ 2) (t₀ - R ^ 2 + R ^ 2) ⊆
      ball xc (ρ * sk / 2) ×ˢ Ioo (τ + ρ ^ 2 * (j * h)) (τ + ρ ^ 2 * ((j + 1) * h)) := by
    have hR2 : R ^ 2 ≤ ρ ^ 2 * h / 16 := by
      have : R ^ 2 = P / 16 := by rw [hRdef, hPdef]; ring
      rw [this]; linarith
    refine prod_mono (closedBall_subset_ball (by rw [hRdef]; linarith)) ?_
    intro r hr
    refine ⟨?_, ?_⟩
    · have := hr.1
      have e : ρ ^ 2 * ((j + 1) * h) = ρ ^ 2 * (j * h) + ρ ^ 2 * h := by ring
      have : 0 < ρ ^ 2 * h := by positivity
      linarith
    · have := hr.2
      linarith
  have hfin : volume (ball xc (ρ * sk / 2) ×ˢ
      Ioo (τ + ρ ^ 2 * (j * h)) (τ + ρ ^ 2 * ((j + 1) * h))) ≠ ⊤ :=
    (isBounded_ball.prod (isBounded_Ioo _ _)).measure_lt_top.ne
  have hdens' : volume ((ball xc (ρ * sk / 2) ×ˢ
      Ioo (τ + ρ ^ 2 * (j * h)) (τ + ρ ^ 2 * ((j + 1) * h))) ∩ {X | u X < M * s}) ≤
      ENNReal.ofReal (μd * R ^ (n + 2)) := by
    refine hdens.trans (ENNReal.ofReal_le_ofReal ?_)
    have hμh : μ * h₀ ≤ μd / 4 ^ (n + 2) := by
      have h1 : μ ≤ μd / (h₀ * 4 ^ (n + 2)) := min_le_left _ _
      rw [le_div_iff₀ (by positivity)] at h1
      rw [le_div_iff₀ (by positivity)]; linarith
    have e1 : μd * R ^ (n + 2) = μd / 4 ^ (n + 2) * (ρ ^ (n + 2) * sk ^ (n + 2)) := by
      rw [hRdef, div_pow, mul_pow]; ring
    rw [e1]
    have e2 : ρ ^ (n + 2) * (μ * (h₀ * sk ^ (n + 2))) =
        μ * h₀ * (ρ ^ (n + 2) * sk ^ (n + 2)) := by ring
    rw [e2]
    exact mul_le_mul_of_nonneg_right hμh (by positivity)
  have hMs : 0 < M * s := mul_pos (by rw [hMdef]; positivity) hs
  have hpos0 := hdp R (t₀ - R ^ 2) (M * s) xc U _ u hU hR (by rw [hRdef]; linarith [hρs1]) hMs
    (isOpen_ball.prod isOpen_Ioo) hQdU hfin hcyl hdens'
  rw [sub_add_cancel] at hpos0
  have hεR : ε * R' = 1 / 2 * R := by
    rw [hεdef, hR'def, hRdef]; field_simp; ring
  -- one expansion step
  have hstep : ∀ b k', t₀ ≤ b → 0 ≤ k' → (∀ y' ∈ ball xc (ε * R'), k' ≤ u (y', b)) →
      ∀ t', b + L' ≤ t' → t' ≤ b + L' + L → t' ≤ τ + ρ ^ 2 * t →
      ∀ x ∈ closedBall xc (R' / 2), γ * k' ≤ u (x, t') := by
    intro b k' hb hk' hpos t' ht'1 ht'2 ht'3 x hx
    have hR'N : 0 < R' ^ 2 / N := by positivity
    refine hexp R' b t' (min T₁ (b + R' ^ 2 * (2 - ε ^ 2) / N)) k' xc U u hU hR' hR'le hk'
      (by linarith) (by rw [hsum]; linarith) (lt_min (by linarith) ?_) (min_le_right _ _) ?_
      hpos x hx t' ⟨by rw [← hL'def]; linarith, le_rfl⟩
    · have : R' ^ 2 * (2 - ε ^ 2) / N = R' ^ 2 * (1 - ε ^ 2) / N + R' ^ 2 / N := by ring
      rw [this, hsum]; linarith
    · refine (Set.prod_mono (hball2 _ ?_) (Ioo_subset_Ioo ?_ (min_le_left _ _))).trans hdom
      · rw [hR'def]; linarith
      · have e : ρ ^ 2 * ((j + 1) * h) = ρ ^ 2 * (j * h) + ρ ^ 2 * h := by ring
        linarith
  -- the induction over the windows
  have key : ∀ i : ℕ, ∀ t', t₀ + L' ≤ t' → t' ≤ t₀ + L' + (i + 1) * L → t' ≤ τ + ρ ^ 2 * t →
      ∀ x ∈ closedBall xc (R' / 2), g ^ (i + 1) * (M * s / 2) ≤ u (x, t') := by
    have hk0 : 0 ≤ M * s / 2 := by positivity
    intro i
    induction i with
    | zero =>
      intro t' h1 h2 h3 x hx
      have := hstep t₀ (M * s / 2) le_rfl hk0 (by rw [hεR]; exact hpos0) t' h1
        (by simpa using h2) h3 x hx
      calc g ^ (0 + 1) * (M * s / 2) = g * (M * s / 2) := by ring
        _ ≤ γ * (M * s / 2) := mul_le_mul_of_nonneg_right hgγ hk0
        _ ≤ _ := this
    | succ i ih =>
      intro t' h1 h2 h3 x hx
      have hmono : g ^ (i + 1 + 1) * (M * s / 2) ≤ g ^ (i + 1) * (M * s / 2) :=
        mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hg0.le hg1 (by omega)) hk0
      by_cases hc : t' ≤ t₀ + L' + (i + 1) * L
      · exact hmono.trans (ih t' h1 hc h3 x hx)
      · push Not at hc
        set b : ℝ := t₀ + (i + 1) * L with hb
        have hi : (0 : ℝ) ≤ i := Nat.cast_nonneg i
        have hL0' : 0 < L := hL0.trans_le hLL
        have hkb : 0 ≤ g ^ (i + 1) * (M * s / 2) := by positivity
        have hiL : 0 ≤ (i : ℝ) * L := mul_nonneg hi hL0'.le
        push_cast at h2 ⊢
        have hposb : ∀ y' ∈ ball xc (ε * R'), g ^ (i + 1) * (M * s / 2) ≤ u (y', b) := by
          intro y' hy'
          refine ih b (by linarith) (by linarith) (by linarith) y' ?_
          have h1 := mem_ball.mp hy'
          have : ε * R' ≤ R' / 2 := by
            have := mul_le_mul_of_nonneg_right hε32 hR'.le; linarith
          exact mem_closedBall.mpr (by linarith)
        have := hstep b _ (by linarith) hkb hposb t' (by linarith) (by linarith)
          h3 x hx
        calc g ^ (i + 1 + 1) * (M * s / 2) = g * (g ^ (i + 1) * (M * s / 2)) := by ring
          _ ≤ γ * (g ^ (i + 1) * (M * s / 2)) := mul_le_mul_of_nonneg_right hgγ hkb
          _ ≤ _ := this
  -- conclusion at `(y, t)`
  have hmL : 11 * (ρ ^ 2 * h) ≤ (m : ℝ) * L := by
    rw [hρh, hLdef, hRR]
    have e : (m : ℝ) * (16 * n * P / (2 * N)) = (m * (8 * n)) * P / N := by
      field_simp; ring
    rw [e, le_div_iff₀ hN]
    have := mul_le_mul_of_nonneg_right hm hP.le
    linarith
  have hfin' := key m (τ + ρ ^ 2 * t) ?_ ?_ le_rfl (x₀ + ρ • y) ?_
  · have e : g ^ (m + 1) * (M * s / 2) = s := by rw [hMdef]; field_simp
    rw [e] at hfin'
    exact hfin'
  · have : ρ ^ 2 * ((j + 1) * h) ≤ ρ ^ 2 * t := mul_le_mul_of_nonneg_left ht_lo (by positivity)
    linarith
  · have : ρ ^ 2 * t ≤ ρ ^ 2 * ((j + 12) * h) := mul_le_mul_of_nonneg_left ht_hi (by positivity)
    have hL0' : 0 < L := hL0.trans_le hLL
    linarith
  · rw [mem_closedBall, hxcdef, dist_pscale_fst x₀ hρ]
    have : ρ * dist y c ≤ ρ * (2 * sk * √(n : ℝ)) := mul_le_mul_of_nonneg_left hy hρ.le
    rw [hR'def]; linarith

end ReactionDiffusionLib.LamLou.Internal.Ch01KS
