/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.ParabolicOblique.Internal.HalfSpaceOblique.SymWitness

/-!
# The averaged boundary condition for (anti-)symmetric functions

Our own lemmas (Step 2 (b) of the oblique model), generalising `tendsto_strip_dir_of_invariant`:
let `M` be an involution of `ℝ^{d+1}` with `|det M| = 1` fixing `{x^k = 0}` pointwise, `ε = ±1`,
`M ℓ = −ε ℓ`, and `u ∈ W^{1,2}_p` with `u ∘ M = ε u` a.e. Then `D_ℓ u` satisfies the averaged
boundary condition (`tendsto_strip_dir_of_sym`). Special cases: `R_ℓ`-invariant `u`, `D_ℓ u`
(`ε = 1`); `σ_k`-odd `u`, tangential `D_j u`, `j ≠ k` (`ε = −1`, `tendsto_strip_tan_of_odd`).
-/

@[expose] public section

namespace ReactionDiffusionLib.ParabolicOblique.HalfSpaceOblique

open MeasureTheory Filter Topology Set ReactionDiffusionLib.Krylov
open ReactionDiffusionLib.ParabolicOblique.HalfSpaceNeumann
open scoped ENNReal

variable {d : ℕ}

/-- `D_ℓ (v + ε v ∘ M) = 0` on `{x^k = 0}`. -/
theorem dir_sym_eq_zero_gen {k : Fin d} {ℓ : Fin d → ℝ} {M : Matrix (Fin d) (Fin d) ℝ}
    {ε : ℝ} (hε : ε * ε = 1) (hfix : ∀ x : Fin d → ℝ, x k = 0 → M.mulVec x = x)
    (hdir : ∀ i, ∑ j, M i j * ℓ j = -(ε * ℓ i))
    (vx : Fin d → ℝ × (Fin d → ℝ) → ℂ) {x : ℝ × (Fin d → ℝ)} (hx : x.2 k = 0) :
    ∑ j, (ℓ j : ℂ) * (vx j x + (ε : ℂ) * ∑ i, (M i j : ℂ) * vx i (linX M x)) = 0 := by
  have hR : linX M x = x := by
    ext
    · rfl
    · simp [linX, hfix x.2 hx]
  rw [hR]
  have e : ∑ j, (ℓ j : ℂ) * ((ε : ℂ) * ∑ i, (M i j : ℂ) * vx i x) =
      ∑ i, vx i x * (-((ε * ε * ℓ i : ℝ) : ℂ)) := by
    calc ∑ j, (ℓ j : ℂ) * ((ε : ℂ) * ∑ i, (M i j : ℂ) * vx i x)
        = ∑ j, ∑ i, (ε : ℂ) * ((ℓ j : ℂ) * ((M i j : ℂ) * vx i x)) := by
          simp_rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring
      _ = ∑ i, ∑ j, (ε : ℂ) * ((ℓ j : ℂ) * ((M i j : ℂ) * vx i x)) := Finset.sum_comm
      _ = ∑ i, vx i x * ((ε : ℂ) * ((∑ j, M i j * ℓ j : ℝ) : ℂ)) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          push_cast
          rw [Finset.mul_sum, Finset.mul_sum]
          exact Finset.sum_congr rfl fun j _ => by ring
      _ = ∑ i, vx i x * (-((ε * ε * ℓ i : ℝ) : ℂ)) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [hdir i]; push_cast; ring
  simp only [mul_add, Finset.sum_add_distrib, e, hε, one_mul, mul_neg, Finset.sum_neg_distrib]
  rw [show ∑ i, vx i x * ((ℓ i : ℝ) : ℂ) = ∑ i, (ℓ i : ℂ) * vx i x from
    Finset.sum_congr rfl fun _ _ => mul_comm _ _]
  ring

/-- **`D_ℓ u = 0` on `{x^k = 0}` in the averaged sense** for `u ∘ M = ε u`. -/
theorem tendsto_strip_dir_of_sym (k : Fin (d + 1)) {p : ℝ≥0∞} (hp : 1 ≤ p)
    {ℓ : Fin (d + 1) → ℝ} {M : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ} {ε : ℝ}
    (hε : ε * ε = 1) (hMM : M * M = 1) (hdet : |M.det| = 1)
    (hfix : ∀ x : Fin (d + 1) → ℝ, x k = 0 → M.mulVec x = x)
    (hdir : ∀ i, ∑ j, M i j * ℓ j = -(ε * ℓ i))
    {u ut : ℝ × (Fin (d + 1) → ℝ) → ℂ}
    {ux : Fin (d + 1) → ℝ × (Fin (d + 1) → ℝ) → ℂ}
    {uxx : Fin (d + 1) → Fin (d + 1) → ℝ × (Fin (d + 1) → ℝ) → ℂ}
    (hu : IsW12pSobolev p univ u ut ux uxx)
    (hinv : (fun z => u (linX M z)) =ᵐ[volume] (ε : ℂ) • u)
    (K : Set (ℝ × (Fin (d + 1) → ℝ))) (hK : IsCompact K) :
    Tendsto (fun δ : ℝ => δ⁻¹ * ∫ x in {x | 0 < x.2 k} ∩ (K ∩ {x | x.2 k ≤ 2 * δ}),
      ‖∑ i, (ℓ i : ℂ) * ux i x‖) (𝓝[>] 0) (𝓝 0) := by
  set R := M
  set Q : Set (ℝ × (Fin (d + 1) → ℝ)) := {x | 0 < x.2 k}
  have hRR : R * R = 1 := hMM
  have hεc : (ε : ℂ) * (ε : ℂ) = 1 := by exact_mod_cast hε
  have hRu := IsW12pSobolev.comp_linX isOpen_univ hu hRR hRR hdet
  rw [preimage_univ] at hRu
  -- the derivatives of `u ∘ R` are those of `u`
  have hRu' := IsW12pSobolev.congr_ae (u' := u) (hRu.const_smul (ε : ℂ)) (by
    rw [Measure.restrict_univ]
    filter_upwards [hinv] with z hz
    simp only [Pi.smul_apply, smul_eq_mul] at hz ⊢
    rw [hz, ← mul_assoc, hεc, one_mul])
  obtain ⟨-, hxe, hxxe⟩ := IsW12pSobolev.ae_eq hp isOpen_univ hu hRu'
  set uxR : Fin (d + 1) → ℝ × (Fin (d + 1) → ℝ) → ℂ :=
    (ε : ℂ) • fun j z => ∑ i, (R i j : ℂ) * ux i (linX R z)
  set uxxR : Fin (d + 1) → Fin (d + 1) → ℝ × (Fin (d + 1) → ℝ) → ℂ :=
    (ε : ℂ) • fun j m z => ∑ i, (R i j : ℂ) * ∑ n, (R n m : ℂ) * uxx i n (linX R z)
  obtain ⟨hu1, hu2, hu3, hu4, v, vt, vx, vxx, hv, hvL, hc1, hc2, hc3, hc4⟩ := hu
  obtain ⟨-, -, hR3, hR4, -⟩ := hRu.const_smul (ε : ℂ)
  simp only [Measure.restrict_univ] at hu3 hu4 hR3 hR4 hc3 hc4 hxe hxxe
  have hQle : volume.restrict Q ≤ volume := Measure.restrict_le_self
  have hmono : ∀ {f : ℕ → ℝ × (Fin (d + 1) → ℝ) → ℂ} {F : ℝ × (Fin (d + 1) → ℝ) → ℂ},
      Tendsto (fun m => eLpNorm (f m - F) p volume) atTop (𝓝 0) →
      Tendsto (fun m => eLpNorm (f m - F) p (volume.restrict Q)) atTop (𝓝 0) :=
    fun h => tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h
      (fun _ => zero_le) fun _ => eLpNorm_mono_measure _ hQle
  have ht : ∀ (g : ℕ → ℝ × (Fin (d + 1) → ℝ) → ℂ) (G : ℝ × (Fin (d + 1) → ℝ) → ℂ),
      Tendsto (fun n => eLpNorm (g n - G) p volume) atTop (𝓝 0) →
      Tendsto (fun n => eLpNorm ((fun z => g n (linX R z)) - fun z => G (linX R z)) p
        volume) atTop (𝓝 0) := fun g G h => by
    refine h.congr fun n => ?_
    have := eLpNorm_comp_linX hRR hRR hdet univ (g n - G) p
    simp only [preimage_univ, Measure.restrict_univ] at this
    rw [← this]
    rfl
  -- the symmetrised witnesses
  have hw : ∀ m, IsC12BarWitness univ (v m + (ε : ℂ) • fun z => v m (linX R z))
      (vt m + (ε : ℂ) • fun z => vt m (linX R z))
      (vx m + (ε : ℂ) • fun j z => ∑ i, (R i j : ℂ) * vx m i (linX R z))
      (vxx m + (ε : ℂ) • fun j n z => ∑ i, (R i j : ℂ) * ∑ a, (R a n : ℂ) *
        vxx m i a (linX R z)) :=
    fun m => by
      have h := IsC12BarWitness.comp_linX isOpen_univ (hv m) hRR hRR
      rw [preimage_univ] at h
      exact (hv m).add (h.const_smul _)
  have key := tendsto_strip_dir_of_witness k hp ℓ (ux := ux + uxR) (uxx := uxx + uxxR)
    (fun i => ((hu3 i).add (hR3 i)).restrict Q)
    (fun i => ((hu4 i k).add (hR4 i k)).restrict Q)
    (fun m => v m + (ε : ℂ) • fun z => v m (linX R z))
    (fun m => vt m + (ε : ℂ) • fun z => vt m (linX R z))
    (fun m => vx m + (ε : ℂ) • fun j z => ∑ i, (R i j : ℂ) * vx m i (linX R z))
    (fun m => vxx m + (ε : ℂ) • fun j n z => ∑ i, (R i j : ℂ) * ∑ a, (R a n : ℂ) *
      vxx m i a (linX R z))
    hw
    (fun i => hmono (tendsto_eLpNorm_add_sub_add (hc3 i)
      (tendsto_eLpNorm_smul_sub_smul
      (tendsto_eLpNorm_sum_mul (f := fun n a z => vx n a (linX R z))
        (F := fun a z => ux a (linX R z)) _ _ fun a _ => ht _ _ (hc3 a)) _)))
    (fun i => hmono (tendsto_eLpNorm_add_sub_add (hc4 i k)
      (tendsto_eLpNorm_smul_sub_smul
      (tendsto_eLpNorm_sum_mul (f := fun n a z => ∑ b, (R b k : ℂ) * vxx n a b (linX R z))
        (F := fun a z => ∑ b, (R b k : ℂ) * uxx a b (linX R z)) _ _ fun a _ =>
          tendsto_eLpNorm_sum_mul (f := fun n b z => vxx n a b (linX R z))
            (F := fun b z => uxx a b (linX R z)) _ _ fun b _ => ht _ _ (hc4 a b)) _)))
    (fun m x hx => dir_sym_eq_zero_gen hε hfix hdir (vx m) hx) K hK
  -- `ux + uxR = 2 ux` a.e.
  have hae : ∀ᵐ x ∂volume, ‖∑ i, (ℓ i : ℂ) * (ux + uxR) i x‖ =
      2 * ‖∑ i, (ℓ i : ℂ) * ux i x‖ := by
    filter_upwards [ae_all_iff.2 hxe] with x hx
    have e : ∑ i, (ℓ i : ℂ) * (ux + uxR) i x = 2 * ∑ i, (ℓ i : ℂ) * ux i x := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      have h2 : (ux + uxR) i x = ux i x + ux i x :=
        congrArg (ux i x + ·) (hx i).symm
      rw [h2]
      ring
    rw [e, norm_mul]
    simp
  have heq : ∀ δ : ℝ, δ⁻¹ * ∫ x in Q ∩ (K ∩ {x | x.2 k ≤ 2 * δ}),
      ‖∑ i, (ℓ i : ℂ) * ux i x‖ = (1 / 2) * (δ⁻¹ * ∫ x in Q ∩ (K ∩ {x | x.2 k ≤ 2 * δ}),
      ‖∑ i, (ℓ i : ℂ) * (ux + uxR) i x‖) := fun δ => by
    rw [integral_congr_ae (ae_restrict_of_ae hae), integral_const_mul]
    ring
  simp_rw [heq]
  simpa using key.const_mul (1 / 2 : ℝ)


/-- **Tangential derivatives of `σ_k`-odd functions vanish on `{x^k = 0}`** in the averaged
sense. -/
theorem tendsto_strip_tan_of_odd (k : Fin (d + 1)) {p : ℝ≥0∞} (hp : 1 ≤ p)
    {ℓ : Fin (d + 1) → ℝ} (hℓ : ℓ k = 0) {u ut : ℝ × (Fin (d + 1) → ℝ) → ℂ}
    {ux : Fin (d + 1) → ℝ × (Fin (d + 1) → ℝ) → ℂ}
    {uxx : Fin (d + 1) → Fin (d + 1) → ℝ × (Fin (d + 1) → ℝ) → ℂ}
    (hu : IsW12pSobolev p univ u ut ux uxx)
    (hodd : (fun z => u (linX (obliqueRefl k (Pi.single k 1)) z)) =ᵐ[volume] -u)
    (K : Set (ℝ × (Fin (d + 1) → ℝ))) (hK : IsCompact K) :
    Tendsto (fun δ : ℝ => δ⁻¹ * ∫ x in {x | 0 < x.2 k} ∩ (K ∩ {x | x.2 k ≤ 2 * δ}),
      ‖∑ i, (ℓ i : ℂ) * ux i x‖) (𝓝[>] 0) (𝓝 0) := by
  have he : (Pi.single k 1 : Fin (d + 1) → ℝ) k ≠ 0 := by simp
  refine tendsto_strip_dir_of_sym k hp (ε := -1) (by norm_num) (obliqueRefl_mul_self he)
    (abs_det_obliqueRefl he) (fun x hx => obliqueRefl_mulVec_of_zero _ hx) (fun i => ?_) hu
    (by filter_upwards [hodd] with z hz; simp [hz]) K hK
  simp only [obliqueRefl_apply, sub_mul, Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true, hℓ, mul_zero,
    sub_zero]
  ring

end ReactionDiffusionLib.ParabolicOblique.HalfSpaceOblique

end
