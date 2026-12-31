/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.LamLou.Internal.Ch01Huska.P36Cell

/-!
# The Whitney sum over the layers (internal)

* `layer_bound`: on the layer `S_k`, summing `cell_bound` over the lattice of cells of size
  `ρ_k` (`lintegral_le_of_partition`) gives
  `∫_{S_k} v^q ≤ M_k^q (h₀ + C)/h₀ · |{dist(x, Ωᶜ) ≤ 2r/2^k} ∩ B(x₀, 2r)| · 3r²`.
* `layers_cover`, `layers_disjoint`: the layers `S_k`, `k ≥ 0`, partition `Q_r(X₁)`.

## Main statements

* `ReactionDiffusionLib.LamLou.Internal.Ch01Huska.layer_bound`
* `ReactionDiffusionLib.LamLou.Internal.Ch01Huska.layers_cover`
-/

public section

noncomputable section

namespace ReactionDiffusionLib.LamLou.Internal.Ch01Huska

open MeasureTheory Set Filter TauCeti TauCeti.PDE Metric ReactionDiffusionLib.ParabolicEmbedding
open ReactionDiffusionLib.LamLou.Internal.Ch01KS
open scoped ENNReal Topology RealInnerProductSpace

variable {n : ℕ}

local notation "𝔼" => EuclideanSpace ℝ (Fin n)

/-- **The bound on one layer.** -/
theorem layer_bound {Ω : Set 𝔼} {κ lam Λ : ℝ} {ω : ℝ → ℝ} {r r₀ K L : ℝ} {X₀ : 𝔼 × ℝ}
    {a : 𝔼 × ℝ → Matrix (Fin n) (Fin n) ℝ} {b p : 𝔼 × ℝ → 𝔼} {c p0 v : 𝔼 × ℝ → ℝ}
    (hs : P36Scale Ω r₀ K L r X₀.1) (h : P36Hyp Ω κ lam Λ ω r X₀ a b p c p0 v)
    {g g' c₀ h₀ C q : ℝ} {A : ℕ} (hg0 : 0 < g) (hg1 : g ≤ 1) (hg'0 : 0 < g')
    (hc₀ : 0 < c₀) (hh₀ : 1 ≤ h₀) (hC : 0 < C) {Y : 𝔼 × ℝ} (hY0 : 0 ≤ v Y)
    (htrans : ∀ (w : 𝔼) (ts m ρ₀ : ℝ), w ∈ Ω → ‖w - X₀.1‖ ≤ 5 * r / 4 →
      X₀.2 - 4 * r ^ 2 ≤ ts → ts + (infDist w Ωᶜ / 16) ^ 2 ≤ X₀.2 - 19 / 10 * r ^ 2 →
      0 ≤ m → infDist w Ωᶜ / 16 ≤ ρ₀ * 4 ^ A →
      (∀ x ∈ ball w (ρ₀ / 8), m ≤ v (x, ts)) →
      c₀ * g ^ ⌈45 * |Real.log (r / 64 / infDist w Ωᶜ)|⌉₊ * (g' ^ A * m) ≤ v Y)
    (hce : ∀ (x₀c : 𝔼) (τ ρ : ℝ) (y_top : 𝔼) (t_top : ℝ) (B : Set (𝔼 × ℝ)) (M : ℝ),
      0 < ρ → ρ ≤ 1 →
      closedBall x₀c (ρ * (9 * √(n : ℝ) + 1)) ×ˢ Icc (τ - ρ ^ 2) (τ + ρ ^ 2 * (13 * h₀)) ⊆
        (Ω ∩ ball X₀.1 (4 * r)) ×ˢ Ioo (X₀.2 - (4 * r) ^ 2) X₀.2 →
      dist y_top (eCenter (0 : ℤ) (0 : Fin n → ℤ)) ≤ 2 * √(n : ℝ) → 5 * h₀ ≤ t_top →
      t_top ≤ 12 * h₀ → MeasurableSet B →
      (fun z => pscale x₀c τ ρ (toE z)) ⁻¹' B ⊆
        dyadicCube (0 : ℤ) (0 : Fin n → ℤ) ×ˢ Ico 0 h₀ →
      0 < M → 0 ≤ v (pscale x₀c τ ρ (y_top, t_top)) →
      v (pscale x₀c τ ρ (y_top, t_top)) ≤ M →
      B ⊆ (Ω ∩ ball X₀.1 (4 * r)) ×ˢ Ioo (X₀.2 - (4 * r) ^ 2) X₀.2 →
      ∫⁻ X in B, ENNReal.ofReal (v X ^ q) ≤ ENNReal.ofReal (M ^ q * (h₀ + C) * ρ ^ (n + 2)))
    (k : ℕ) {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1) (hρd : 11 * √(n : ℝ) * ρ ≤ r / 2 ^ k / 4)
    (hρA : r / 2 ^ k / 8 ≤ ρ * 4 ^ A) (hρt : h₀ * ρ ^ 2 ≤ r ^ 2 / 64) {ε : ℝ} (hε : 0 < ε) :
    ∫⁻ z in p36Layer Ω r X₀ k, ENNReal.ofReal (v z ^ q) ≤
      ENNReal.ofReal (((v Y + ε) / (c₀ * g ^ (32 * k + 219) * g' ^ A)) ^ q * (h₀ + C) / h₀) *
        volume (bdryLayer Ω X₀.1 (2 * r) (2 * r / 2 ^ k) ×ˢ
          Icc (X₀.2 - 4 * r ^ 2) (X₀.2 - r ^ 2)) := by
  have hr := hs.hr
  have hsqn := one_le_sqrt_of_frontier hs.hx₀
  have e11 : 11 * √(n : ℝ) * ρ = 11 * (√(n : ℝ) * ρ) := by ring
  have hρn : √(n : ℝ) * ρ ≤ r / 2 ^ k / 44 := by rw [e11] at hρd; linarith
  have hh₀0 : 0 < h₀ := by linarith
  exact lintegral_le_of_partition (c := pcell X₀.1 (X₀.2 - 3 * r ^ 2) ρ h₀)
    (fun ij => measurableSet_pcell _ _ _ _ _) (pcell_pairwise_disjoint _ _ hρ0 hh₀0)
    ((subset_univ _).trans (pcell_cover _ _ hρ0 hh₀0)) (measurableSet_p36Layer hs.hΩo r X₀ k)
    ((measurableSet_bdryLayer hs.hΩo _ _ _).prod measurableSet_Icc)
    (fun ij hne => cell_bound hs h hg0 hg1 hg'0 hc₀ hh₀ hC hY0 htrans hce k hρ0 hρ1 hρd hρA hρt
      hε ij hne)
    (fun ij hne => by
      obtain ⟨z, hz⟩ := hne
      exact (CellPt.of_mem hz).sub_layer hr hρ0 hρn hρt)

/-- **The layers cover `Q_r(X₁)`.** -/
theorem layers_cover {Ω : Set 𝔼} {r r₀ K L : ℝ} {X₀ : 𝔼 × ℝ}
    (hs : P36Scale Ω r₀ K L r X₀.1) :
    (Ω ∩ ball X₀.1 r) ×ˢ Ioo (X₀.2 - 3 * r ^ 2) (X₀.2 - 2 * r ^ 2) =
      ⋃ k, p36Layer Ω r X₀ k := by
  have hr := hs.hr
  ext ⟨x, t⟩
  simp only [mem_iUnion, p36Layer, mem_prod, mem_ofPred_eq]
  constructor
  · rintro ⟨hx, ht⟩
    obtain ⟨-, -, -, -, hd⟩ := hs.foot hx.1
    have hdr : infDist x Ωᶜ < r := by
      have : X₀.1 ∈ Ωᶜ := fun h' => by
        have := hs.hx₀; rw [hs.hΩo.frontier_eq] at this; exact this.2 h'
      have h1 := infDist_le_dist_of_mem (x := x) this
      have h2 := hx.2; rw [mem_ball] at h2
      linarith
    have hex : ∃ k : ℕ, r / 2 ^ (k + 1) < infDist x Ωᶜ := by
      obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (r / infDist x Ωᶜ) (by norm_num : (1 : ℝ) < 2)
      refine ⟨k, ?_⟩
      rw [div_lt_iff₀ (by positivity)]
      rw [div_lt_iff₀ hd] at hk
      have : (2 : ℝ) ^ k ≤ 2 ^ (k + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
      nlinarith
    classical
    refine ⟨Nat.find hex, ⟨hx, Nat.find_spec hex, ?_⟩, ht⟩
    rcases Nat.eq_zero_or_pos (Nat.find hex) with h0 | h0
    · rw [h0, pow_zero, div_one]; exact hdr.le
    · have := Nat.find_min hex (Nat.sub_lt h0 one_pos)
      push Not at this
      have e : Nat.find hex - 1 + 1 = Nat.find hex := Nat.sub_add_cancel h0
      rwa [e] at this
  · rintro ⟨k, ⟨hx, -, -⟩, ht⟩
    exact ⟨hx, ht⟩

/-- **The layers are pairwise disjoint.** -/
theorem layers_disjoint (Ω : Set 𝔼) {r : ℝ} (hr : 0 < r) (X₀ : 𝔼 × ℝ) :
    Pairwise (Function.onFun Disjoint (p36Layer Ω r X₀)) := by
  intro k k' hkk
  rw [Function.onFun, Set.disjoint_left]
  rintro ⟨x, t⟩ ⟨⟨-, h1, h2⟩, -⟩ ⟨⟨-, h1', h2'⟩, -⟩
  simp only at h1 h2 h1' h2'
  rcases lt_or_gt_of_ne hkk with hlt | hlt
  · have : r / 2 ^ k' ≤ r / 2 ^ (k + 1) :=
      div_le_div_of_nonneg_left hr.le (by positivity) (pow_le_pow_right₀ (by norm_num) hlt)
    linarith
  · have : r / 2 ^ k ≤ r / 2 ^ (k' + 1) :=
      div_le_div_of_nonneg_left hr.le (by positivity) (pow_le_pow_right₀ (by norm_num) hlt)
    linarith

/-- `M_k^q = X^q ((g^{−32})^q)^k` for `M_k = X/(g^{32})^k`. -/
theorem rpow_layer {X g q : ℝ} (hX : 0 ≤ X) (hg : 0 < g) (k : ℕ) :
    (X / (g ^ 32) ^ k) ^ q = X ^ q * ((g⁻¹ ^ 32) ^ q) ^ k := by
  have h1 : X / (g ^ 32) ^ k = X * (g⁻¹ ^ 32) ^ k := by
    rw [inv_pow, inv_pow, div_eq_mul_inv]
  have h2 : ((g⁻¹ ^ 32) ^ k) ^ q = ((g⁻¹ ^ 32) ^ q) ^ k := by
    rw [← Real.rpow_natCast (g⁻¹ ^ 32) k, ← Real.rpow_mul (by positivity), mul_comm,
      Real.rpow_mul (by positivity), Real.rpow_natCast]
  rw [h1, Real.mul_rpow hX (by positivity), h2]

/-- **The Whitney sum.** -/
theorem total_bound {Ω : Set 𝔼} {κ lam Λ : ℝ} {ω : ℝ → ℝ} {r r₀ K L : ℝ} {X₀ : 𝔼 × ℝ}
    {a : 𝔼 × ℝ → Matrix (Fin n) (Fin n) ℝ} {b p : 𝔼 × ℝ → 𝔼} {c p0 v : 𝔼 × ℝ → ℝ}
    (hs : P36Scale Ω r₀ K L r X₀.1) (h : P36Hyp Ω κ lam Λ ω r X₀ a b p c p0 v)
    {g g' c₀ h₀ C q CL Ap : ℝ} {A : ℕ} (hg0 : 0 < g) (hg1 : g ≤ 1) (hg'0 : 0 < g')
    (hc₀ : 0 < c₀) (hh₀ : 1 ≤ h₀) (hC : 0 < C) (hCL : 0 ≤ CL)
    (hratio : (g⁻¹ ^ 32) ^ q ≤ 3 / 2) {Y : 𝔼 × ℝ} (hY0 : 0 ≤ v Y)
    (hlayer : ∀ δ : ℝ, 0 < δ →
      volume (bdryLayer Ω X₀.1 (2 * r) δ) ≤ ENNReal.ofReal (CL * (δ / r) * r ^ n))
    (htrans : ∀ (w : 𝔼) (ts m ρ₀ : ℝ), w ∈ Ω → ‖w - X₀.1‖ ≤ 5 * r / 4 →
      X₀.2 - 4 * r ^ 2 ≤ ts → ts + (infDist w Ωᶜ / 16) ^ 2 ≤ X₀.2 - 19 / 10 * r ^ 2 →
      0 ≤ m → infDist w Ωᶜ / 16 ≤ ρ₀ * 4 ^ A →
      (∀ x ∈ ball w (ρ₀ / 8), m ≤ v (x, ts)) →
      c₀ * g ^ ⌈45 * |Real.log (r / 64 / infDist w Ωᶜ)|⌉₊ * (g' ^ A * m) ≤ v Y)
    (hce : ∀ (x₀c : 𝔼) (τ ρ : ℝ) (y_top : 𝔼) (t_top : ℝ) (B : Set (𝔼 × ℝ)) (M : ℝ),
      0 < ρ → ρ ≤ 1 →
      closedBall x₀c (ρ * (9 * √(n : ℝ) + 1)) ×ˢ Icc (τ - ρ ^ 2) (τ + ρ ^ 2 * (13 * h₀)) ⊆
        (Ω ∩ ball X₀.1 (4 * r)) ×ˢ Ioo (X₀.2 - (4 * r) ^ 2) X₀.2 →
      dist y_top (eCenter (0 : ℤ) (0 : Fin n → ℤ)) ≤ 2 * √(n : ℝ) → 5 * h₀ ≤ t_top →
      t_top ≤ 12 * h₀ → MeasurableSet B →
      (fun z => pscale x₀c τ ρ (toE z)) ⁻¹' B ⊆
        dyadicCube (0 : ℤ) (0 : Fin n → ℤ) ×ˢ Ico 0 h₀ →
      0 < M → 0 ≤ v (pscale x₀c τ ρ (y_top, t_top)) →
      v (pscale x₀c τ ρ (y_top, t_top)) ≤ M →
      B ⊆ (Ω ∩ ball X₀.1 (4 * r)) ×ˢ Ioo (X₀.2 - (4 * r) ^ 2) X₀.2 →
      ∫⁻ X in B, ENNReal.ofReal (v X ^ q) ≤ ENNReal.ofReal (M ^ q * (h₀ + C) * ρ ^ (n + 2)))
    (hAp : 0 < Ap) (hAp1 : 1 ≤ Ap) (hAp2 : 44 * √(n : ℝ) ≤ Ap) (hAp3 : Ap ≤ 8 * 4 ^ A)
    (hAp4 : 64 * h₀ ≤ Ap ^ 2) {ε : ℝ} (hε : 0 < ε) :
    ∫⁻ z in (Ω ∩ ball X₀.1 r) ×ˢ Ioo (X₀.2 - 3 * r ^ 2) (X₀.2 - 2 * r ^ 2),
        ENNReal.ofReal (v z ^ q) ≤
      ENNReal.ofReal (4 * (((v Y + ε) / (c₀ * g ^ 219 * g' ^ A)) ^ q * (h₀ + C) / h₀ *
        (6 * CL * r ^ (n + 2)))) := by
  have hr := hs.hr
  have hr1 := hs.hr1
  have hh₀0 : 0 < h₀ := by linarith
  set X := (v Y + ε) / (c₀ * g ^ 219 * g' ^ A) with hXdef
  have hX0 : 0 ≤ X := by rw [hXdef]; positivity
  set R := (g⁻¹ ^ 32) ^ q / 2 with hR
  have hR0 : 0 ≤ R := by rw [hR]; positivity
  have hR1 : R ≤ 3 / 4 := by rw [hR]; linarith
  set B0 := X ^ q * (h₀ + C) / h₀ * (6 * CL * r ^ (n + 2)) with hB0
  have hB00 : 0 ≤ B0 := by
    rw [hB0]; have := Real.rpow_nonneg hX0 q; positivity
  -- per-layer bound in geometric form
  have hk : ∀ k : ℕ, ∫⁻ z in p36Layer Ω r X₀ k, ENNReal.ofReal (v z ^ q) ≤
      ENNReal.ofReal B0 * ENNReal.ofReal R ^ k := by
    intro k
    set ρ : ℝ := r / 2 ^ k / Ap with hρ
    have h2k : (0 : ℝ) < 2 ^ k := by positivity
    have hρ0 : 0 < ρ := by positivity
    have hrk0 : r / 2 ^ k ≤ r := div_le_self hr.le (one_le_pow₀ (by norm_num))
    have hρ1 : ρ ≤ 1 := by
      rw [hρ, div_le_one hAp]; linarith
    have hρd : 11 * √(n : ℝ) * ρ ≤ r / 2 ^ k / 4 := by
      rw [hρ, mul_div_assoc']
      rw [div_le_div_iff₀ hAp (by norm_num)]
      have : 0 < r / 2 ^ k := by positivity
      nlinarith
    have hρA : r / 2 ^ k / 8 ≤ ρ * 4 ^ A := by
      rw [hρ, div_mul_eq_mul_div, le_div_iff₀ hAp]
      have : 0 < r / 2 ^ k := by positivity
      nlinarith
    have hρt : h₀ * ρ ^ 2 ≤ r ^ 2 / 64 := by
      rw [hρ, div_pow, mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
      have h1 : (r / 2 ^ k) ^ 2 ≤ r ^ 2 := pow_le_pow_left₀ (by positivity) hrk0 2
      have : 0 ≤ (r / 2 ^ k) ^ 2 := sq_nonneg _
      nlinarith
    have hlb := layer_bound hs h hg0 hg1 hg'0 hc₀ hh₀ hC hY0 htrans hce k hρ0 hρ1 hρd hρA hρt hε
    refine hlb.trans ?_
    -- the measure of the enlarged layer
    have hvol : volume (bdryLayer Ω X₀.1 (2 * r) (2 * r / 2 ^ k) ×ˢ
        Icc (X₀.2 - 4 * r ^ 2) (X₀.2 - r ^ 2)) ≤
        ENNReal.ofReal (CL * (2 / 2 ^ k) * r ^ n) * ENNReal.ofReal (3 * r ^ 2) := by
      rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc]
      gcongr
      · have := hlayer (2 * r / 2 ^ k) (by positivity)
        refine this.trans (le_of_eq ?_)
        congr 1; field_simp
      · exact le_of_eq (by ring_nf)
    refine (mul_le_mul' le_rfl hvol).trans (le_of_eq ?_)
    -- algebra
    have hMk : (v Y + ε) / (c₀ * g ^ (32 * k + 219) * g' ^ A) = X / (g ^ 32) ^ k := by
      rw [hXdef, div_div, pow_add, pow_mul]; ring
    rw [hMk, rpow_layer hX0 hg0 k]
    have hRk : ENNReal.ofReal R ^ k = ENNReal.ofReal (R ^ k) := (ENNReal.ofReal_pow hR0 k).symm
    rw [hRk, ← ENNReal.ofReal_mul (by
      have := Real.rpow_nonneg hX0 q
      have : 0 ≤ ((g⁻¹ ^ 32) ^ q) ^ k := by positivity
      positivity), ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul hB00]
    congr 1
    rw [hB0, hR, div_pow]
    field_simp
    ring
  -- sum over the layers
  rw [layers_cover hs, lintegral_iUnion (fun k => measurableSet_p36Layer hs.hΩo r X₀ k)
    (layers_disjoint Ω hr X₀)]
  calc ∑' k, ∫⁻ z in p36Layer Ω r X₀ k, ENNReal.ofReal (v z ^ q)
      ≤ ∑' k : ℕ, ENNReal.ofReal B0 * ENNReal.ofReal R ^ k := tsum_le_tsum hk
    _ = ENNReal.ofReal B0 * (1 - ENNReal.ofReal R)⁻¹ := by
        rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric]
    _ ≤ ENNReal.ofReal B0 * ENNReal.ofReal 4 := by
        gcongr
        have h1 : ENNReal.ofReal R ≤ ENNReal.ofReal (3 / 4) := ENNReal.ofReal_le_ofReal hR1
        have h2 : 1 - ENNReal.ofReal (3 / 4) ≤ 1 - ENNReal.ofReal R := tsub_le_tsub_left h1 _
        have h3 : (1 : ℝ≥0∞) - ENNReal.ofReal (3 / 4) = ENNReal.ofReal (1 / 4) := by
          rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ (by norm_num)]; norm_num
        calc (1 - ENNReal.ofReal R)⁻¹ ≤ (1 - ENNReal.ofReal (3 / 4))⁻¹ := ENNReal.inv_le_inv.2 h2
          _ = ENNReal.ofReal 4 := by
              rw [h3, ← ENNReal.ofReal_inv_of_pos (by norm_num)]; norm_num
    _ = ENNReal.ofReal (4 * B0) := by
        rw [← ENNReal.ofReal_mul hB00, mul_comm]

end ReactionDiffusionLib.LamLou.Internal.Ch01Huska

end
