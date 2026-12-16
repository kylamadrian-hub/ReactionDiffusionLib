/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.Krylov.Internal.Ch02.HigherKSolvLimit
public import ReactionDiffusionLib.Krylov.Internal.Ch02.HigherKThm2212Est

/-!
# Krylov, Theorem 2.2.12 (p. 56) for every `k ≥ 0`: solvability

N. V. Krylov, *Lectures on Elliptic and Parabolic Equations in Sobolev Spaces*, GSM 96,
Chapter 2, §2, p. 56:

"**12. Theorem.** Let `λ > 0` and let `L` be the operator from Section 1, `k ≥ 0`,
`f ∈ W^{0,k}_2(ℝ^{d+1}_T)`. Then there exists a unique solution `u ∈ W^{1,k+2}_2(ℝ^{d+1}_T)` of
equation (1.1). Furthermore, for any `u ∈ W^{1,k+2}_2(ℝ^{d+1}_T)` and `λ ≥ 0` we have
`‖u_t‖_{W^{0,k}_2} + ‖u_xx‖_{W^{0,k}_2} + λ‖u‖_{W^{0,k}_2}`
`≤ N(d, κ, k) ‖u_t + Lu − λu‖_{W^{0,k}_2}`."

Krylov proves the existence by Lemma 2.2.11 and the method of continuity. Here (Lean route):
take the `W^{1,2}_2` solution `u` (`krylov_thm_2_2_12_solvability`) and mollify it in `x`,
`u_n = xmol u ρ_n`. Each `u_n` is in `W^{1,k+2}_2` with `D^β u_n = xmol u (D^β ρ_n)`, and
solves the equation with right-hand side `xmol f ρ_n`, because `a = a(t)`. For `|α| ≤ k`,
`D^α (u_n − u_m)` solves the equation with right-hand side `xmol (D^α f) (ρ_n − ρ_m)` (derivatives
of the kernel move to `f ∈ W^{0,k}_2`), so the `k = 0` estimate makes `(u_n)` Cauchy in every
derivative; the limit is in `W^{1,k+2}_2` (closedness) and equals `u`.

`krylov_thm_2_2_12_all_k` has the statement of `krylov_thm_2_2_12`, with the
definitions `MemW0kp`, `IsW1k2pSobolev`, `w0kNorm`.
-/

@[expose] public section

namespace ReactionDiffusionLib.Krylov.HigherK

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

variable {d : ℕ}

/-- A nonzero multi-index is `γ + e_i` with `|γ| = |β| − 1`. -/
theorem exists_eq_add_single {β : Fin d → ℕ} (hβ : ∑ i, β i ≠ 0) :
    ∃ (i : Fin d) (γ : Fin d → ℕ), β = γ + Pi.single i 1 ∧ ∑ l, γ l + 1 = ∑ l, β l := by
  obtain ⟨i, -, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero hβ
  refine ⟨i, β - Pi.single i 1, funext fun l => ?_, ?_⟩
  · by_cases hl : l = i
    · subst hl; simp; omega
    · simp [hl]
  · have e : β - Pi.single i 1 + Pi.single i 1 = β := funext fun l => by
      by_cases hl : l = i
      · subst hl; simp; omega
      · simp [hl]
    have := sum_add_single (β - Pi.single i 1) i
    rw [e] at this; omega

/-- **Krylov, Theorem 2.2.12 (p. 56), existence, every `k ≥ 0`.** -/
theorem krylov_thm_2_2_12_exists_all_k (d : ℕ) {κ : ℝ} (hκ : 0 < κ) (k : ℕ)
    {a : ℝ → Matrix (Fin d) (Fin d) ℝ} (ha : IsCh4Coeff κ a) {lam : ℝ} (hlam : 0 < lam)
    (T : WithBot ℝ) {f : ℝ × (Fin d → ℝ) → ℂ} (hf : MemW0kp 2 k (halfSpace d T) f) :
    ∃ D Dt : (Fin d → ℕ) → ℝ × (Fin d → ℝ) → ℂ,
      IsW1k2pSobolev 2 k (halfSpace d T) D Dt ∧
      ∀ᵐ z ∂(volume.restrict (halfSpace d T)),
        Dt 0 z + ∑ i, ∑ j, (a z.1 i j : ℂ) * D (Pi.single i 1 + Pi.single j 1) z -
          (lam : ℂ) * D 0 z = f z := by
  set ν := volume.restrict (halfSpace d T)
  obtain ⟨F, hF, rfl⟩ := hf
  obtain ⟨⟨u, ut, ux, uxx, hu, hequ⟩, -⟩ :=
    ReactionDiffusionLib.Krylov.krylov_thm_2_2_12_solvability d hκ ha hlam T (hF.1 0 (by simp))
  obtain ⟨N, hN⟩ := ReactionDiffusionLib.Krylov.krylov_thm_2_2_12_estimate d hκ
  have hK := isKernelFamily_molKernel (d := d)
  set K := molKernel (d := d)
  set G : ℕ → (Fin d → ℕ) → ℝ × (Fin d → ℝ) → ℂ := fun n β => xmol u (K n β)
  set Gt : ℕ → (Fin d → ℕ) → ℝ × (Fin d → ℝ) → ℂ := fun n β => xmol ut (K n β)
  have hG : ∀ n, IsW1k2pSobolev 2 k (halfSpace d T) (G n) (Gt n) := fun n =>
    isW1k2pSobolev_xmol hu (hK n) k
  have hA : ∀ {g}, MemLp g 2 ν → Tendsto (fun n => eLpNorm (xmol g (K n 0) - g) 2 ν) atTop
      (𝓝 0) := fun hg => tendsto_eLpNorm_xmol_molKernel hg
  have hdiff : ∀ {g : ℝ × (Fin d → ℝ) → ℂ} (G' : ℕ → ℝ × (Fin d → ℝ) → ℂ),
      (∀ n, G' n =ᵐ[ν] xmol g (K n 0)) → ∀ n m, eLpNorm (G' n - G' m) 2 ν ≤
        eLpNorm (xmol g (K n 0) - g) 2 ν + eLpNorm (xmol g (K m 0) - g) 2 ν := by
    intro g G' hG' n m
    rw [eLpNorm_congr_ae ((hG' n).sub (hG' m))]
    refine (eLpNorm_sub_le_add _ g _).trans (add_le_add le_rfl ?_)
    rw [eLpNorm_sub_comm]
  have hbN : ∀ {g}, MemLp g 2 ν → Tendsto (fun n => (N : ℝ≥0∞) *
      eLpNorm (xmol g (K n 0) - g) 2 ν) atTop (𝓝 0) := fun hg => by
    simpa using ENNReal.Tendsto.const_mul (hA hg) (Or.inr ENNReal.coe_ne_top)
  -- the key estimate for the differences
  have key : ∀ α : Fin d → ℕ, ∑ i, α i ≤ k → ∀ n m,
      eLpNorm (xmol ut (fun x => K n α x - K m α x)) 2 ν +
        eLpNorm (hessNorm fun i j => xmol u (fun x => K n (α + Pi.single i 1 + Pi.single j 1) x
          - K m (α + Pi.single i 1 + Pi.single j 1) x)) 2 ν +
        ENNReal.ofReal lam * eLpNorm (xmol u (fun x => K n α x - K m α x)) 2 ν ≤
      (N : ℝ≥0∞) * eLpNorm (xmol (F α) (K n 0) - F α) 2 ν +
        (N : ℝ≥0∞) * eLpNorm (xmol (F α) (K m 0) - F α) 2 ν := by
    intro α hα n m
    set Kd : (Fin d → ℕ) → (Fin d → ℝ) → ℝ := fun β x => K n β x - K m β x
    have hKd : IsKernelFamily Kd := (hK n).sub (hK m)
    have hE := hN a ha lam hlam.le T _ _ _ _ ((isW1k2pSobolev_xmol hu hKd k).isW12pSobolev hα)
    refine hE.trans ?_
    rw [← mul_add]
    refine mul_le_mul_right ?_ _
    have hij : ∀ᵐ z ∂ν, ∀ p : Fin d × Fin d,
        xmol u (Kd (α + Pi.single p.1 1 + Pi.single p.2 1)) z = xmol (uxx p.1 p.2) (Kd α) z :=
      ae_all_iff.2 fun p => by
        rw [show α + Pi.single p.1 1 + Pi.single p.2 1 = α + Pi.single p.2 1 + Pi.single p.1 1
          from add_right_comm _ _ _]
        exact (IsW12pSobolev.xmol_kernel_deriv hu hKd (α + Pi.single p.2 1) p.1 p.2).1.trans
          (IsW12pSobolev.xmol_kernel_deriv hu hKd α p.1 p.2).2
    have hR : (fun z => xmol ut (Kd α) z + modelOp a (fun i j =>
        xmol u (Kd (α + Pi.single i 1 + Pi.single j 1))) z - (lam : ℂ) * xmol u (Kd α) z)
        =ᵐ[ν] xmol (F α) (K n 0) - xmol (F α) (K m 0) := by
      filter_upwards [hij, xmol_parabolic_ae a lam hu.1 hu.2.1 hu.2.2.2.1 (hKd α).1 (hKd α).2.1,
        xmol_congr_ae hequ (Kd α), hF.xmol_kernel_deriv hKd hα,
        xmol_kernel_sub_ae (hF.1 α hα) (hK n 0).1 (hK n 0).2.1 (hK m 0).1 (hK m 0).2.1]
        with z h1 h2 h3 h4 h5
      have h1' : ∀ i j, xmol u (Kd (α + Pi.single i 1 + Pi.single j 1)) z =
          xmol (uxx i j) (Kd α) z := fun i j => h1 (i, j)
      have e : xmol ut (Kd α) z + modelOp a (fun i j =>
          xmol u (Kd (α + Pi.single i 1 + Pi.single j 1))) z - (lam : ℂ) * xmol u (Kd α) z =
          xmol ut (Kd α) z + modelOp a (fun i j => xmol (uxx i j) (Kd α)) z -
            (lam : ℂ) * xmol u (Kd α) z := by
        simp only [modelOp, h1']
      exact e.trans (h2.symm.trans (h3.trans (h4.trans h5)))
    rw [eLpNorm_congr_ae hR]
    refine (eLpNorm_sub_le_add _ (F α) _).trans (add_le_add le_rfl ?_)
    rw [eLpNorm_sub_comm]
  -- Cauchy bounds for every derivative
  have hBt : ∀ α : Fin d → ℕ, ∑ i, α i ≤ k → ∃ b : ℕ → ℝ≥0∞, Tendsto b atTop (𝓝 0) ∧
      ∀ n m, eLpNorm (Gt n α - Gt m α) 2 ν ≤ b n + b m := by
    intro α hα
    refine ⟨_, hbN (hF.1 α hα), fun n m => ?_⟩
    rw [← eLpNorm_congr_ae (xmol_kernel_sub_ae hu.2.1 (hK n α).1 (hK n α).2.1 (hK m α).1
      (hK m α).2.1)]
    exact (le_self_add.trans le_self_add).trans (key α hα n m)
  have hB : ∀ β : Fin d → ℕ, ∑ i, β i ≤ k + 2 → ∃ b : ℕ → ℝ≥0∞, Tendsto b atTop (𝓝 0) ∧
      ∀ n m, eLpNorm (G n β - G m β) 2 ν ≤ b n + b m := by
    intro β hβ
    rcases Nat.lt_or_ge (∑ i, β i) 2 with h2 | h2
    · rcases Nat.lt_or_ge (∑ i, β i) 1 with h1 | h1
      · have : β = 0 := funext fun i => by
          have := (Finset.sum_eq_zero_iff.1 (by omega : ∑ i, β i = 0)) i (Finset.mem_univ i)
          simpa using this
        subst this
        exact ⟨_, hA hu.1, hdiff (g := u) (fun n => G n 0) fun n => EventuallyEq.refl _ _⟩
      · obtain ⟨i, γ, rfl, hγ⟩ := exists_eq_add_single (by omega : ∑ l, β l ≠ 0)
        have hγ0 : γ = 0 := funext fun l => by
          have := (Finset.sum_eq_zero_iff.1 (by omega : ∑ l, γ l = 0)) l (Finset.mem_univ l)
          simpa using this
        subst hγ0
        exact ⟨_, hA (hu.2.2.1 i), hdiff (g := ux i) (fun n => G n (0 + Pi.single i 1))
          fun n => (IsW12pSobolev.xmol_kernel_deriv hu (hK n) 0 i i).1⟩
    · obtain ⟨i, β₁, rfl, hβ₁⟩ := exists_eq_add_single (by omega : ∑ l, β l ≠ 0)
      obtain ⟨j, α, rfl, hα⟩ := exists_eq_add_single (by omega : ∑ l, β₁ l ≠ 0)
      have hαk : ∑ l, α l ≤ k := by omega
      refine ⟨_, hbN (hF.1 α hαk), fun n m => ?_⟩
      set β := α + Pi.single j 1 + Pi.single i 1
      have hc := ((hK n β).1.sub (hK m β).1)
      rw [← eLpNorm_congr_ae (xmol_kernel_sub_ae hu.1 (hK n β).1 (hK n β).2.1 (hK m β).1
        (hK m β).2.1)]
      refine le_trans ?_ ((le_add_self.trans le_self_add).trans (key α hαk n m))
      have hent := fun z => norm_entry_le_hessNorm (fun i' j' => xmol u
        (fun x => K n (α + Pi.single i' 1 + Pi.single j' 1) x -
          K m (α + Pi.single i' 1 + Pi.single j' 1) x)) z j i
      exact eLpNorm_mono_real (aestronglyMeasurable_xmol hu.1.aestronglyMeasurable
        hc.measurable) hent
  -- the limits
  have hlimD : ∀ β : Fin d → ℕ, ∑ i, β i ≤ k + 2 → ∃ g, MemLp g 2 ν ∧
      Tendsto (fun n => eLpNorm (G n β - g) 2 ν) atTop (𝓝 0) := fun β hβ => by
    obtain ⟨b, hb, hbd⟩ := hB β hβ
    exact exists_limit_of_bound (fun n => (hG n).1 β hβ) hb hbd
  have hlimDt : ∀ α : Fin d → ℕ, ∑ i, α i ≤ k → ∃ g, MemLp g 2 ν ∧
      Tendsto (fun n => eLpNorm (Gt n α - g) 2 ν) atTop (𝓝 0) := fun α hα => by
    obtain ⟨b, hb, hbd⟩ := hBt α hα
    exact exists_limit_of_bound (fun n => (hG n).2.1 α hα) hb hbd
  choose! D hD1 hD2 using hlimD
  choose! Dt hDt1 hDt2 using hlimDt
  refine ⟨D, Dt, IsW1k2pSobolev.of_tendsto hG hD1 hDt1 hD2 hDt2, ?_⟩
  -- identification of `D 0`, `Dt 0`, `D (e_i + e_j)`
  have hD0 : D 0 =ᵐ[ν] u := ae_eq_of_tendsto_eLpNorm (hD2 0 (by simp)) (hA hu.1)
  have hDt0 : Dt 0 =ᵐ[ν] ut := ae_eq_of_tendsto_eLpNorm (hDt2 0 (by simp)) (hA hu.2.1)
  have hDij : ∀ᵐ z ∂ν, ∀ p : Fin d × Fin d,
      D (Pi.single p.1 1 + Pi.single p.2 1) z = uxx p.1 p.2 z := ae_all_iff.2 fun p => by
    have hs : ∑ l, (Pi.single p.1 1 + Pi.single p.2 1 : Fin d → ℕ) l ≤ k + 2 := by
      have := sum_add_single (Pi.single p.1 1) p.2
      rw [this]; simp
    have e : (Pi.single p.1 1 + Pi.single p.2 1 : Fin d → ℕ) =
        0 + Pi.single p.2 1 + Pi.single p.1 1 := by rw [zero_add, add_comm]
    refine ae_eq_of_tendsto_eLpNorm (hD2 _ hs) ((hA (hu.2.2.2.1 p.1 p.2)).congr fun n => ?_)
    have hx : xmol u (K n (Pi.single p.1 1 + Pi.single p.2 1)) =ᵐ[ν]
        xmol (uxx p.1 p.2) (K n 0) := by
      rw [e]
      exact (IsW12pSobolev.xmol_kernel_deriv hu (hK n) (0 + Pi.single p.2 1) p.1 p.2).1.trans
        (by simpa using (IsW12pSobolev.xmol_kernel_deriv hu (hK n) 0 p.1 p.2).2)
    exact (eLpNorm_congr_ae (EventuallyEq.sub hx (EventuallyEq.refl _ _))).symm
  filter_upwards [hD0, hDt0, hDij, hequ] with z h0 ht hij he
  rw [h0, ht, ← he]
  simp only [modelOp]
  congr 2
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [hij (i, j)]

/-- **Krylov, Theorem 2.2.12 (p. 56), every `k ≥ 0`** (the statement of
`krylov_thm_2_2_12`). (i) For every coefficient `a = a(t)` as in §2.1, `λ > 0`,
`T ∈ [−∞,∞)` and `f ∈ W^{0,k}_2(ℝ^{d+1}_T)` the equation `u_t + Lu − λu = f` has a unique
solution `u ∈ W^{1,k+2}_2(ℝ^{d+1}_T)`. (ii) There is `N = N(d,κ,k)` such that (10) holds for
every such `a`, every `λ ≥ 0`, `T ∈ [−∞,∞)` and `u ∈ W^{1,k+2}_2(ℝ^{d+1}_T)`. -/
theorem krylov_thm_2_2_12_all_k (d : ℕ) {κ : ℝ} (hκ : 0 < κ) (k : ℕ) :
    (∀ a : ℝ → Matrix (Fin d) (Fin d) ℝ, IsCh4Coeff κ a → ∀ lam : ℝ, 0 < lam →
      ∀ (T : WithBot ℝ) (f : ℝ × (Fin d → ℝ) → ℂ), MemW0kp 2 k (halfSpace d T) f →
      (∃ D Dt : (Fin d → ℕ) → ℝ × (Fin d → ℝ) → ℂ,
          IsW1k2pSobolev 2 k (halfSpace d T) D Dt ∧
          ∀ᵐ z ∂(volume.restrict (halfSpace d T)),
            Dt 0 z + ∑ i, ∑ j, (a z.1 i j : ℂ) * D (Pi.single i 1 + Pi.single j 1) z -
              (lam : ℂ) * D 0 z = f z) ∧
      ∀ D Dt D' Dt' : (Fin d → ℕ) → ℝ × (Fin d → ℝ) → ℂ,
        IsW1k2pSobolev 2 k (halfSpace d T) D Dt →
        IsW1k2pSobolev 2 k (halfSpace d T) D' Dt' →
        (∀ᵐ z ∂(volume.restrict (halfSpace d T)),
          Dt 0 z + ∑ i, ∑ j, (a z.1 i j : ℂ) * D (Pi.single i 1 + Pi.single j 1) z -
            (lam : ℂ) * D 0 z = f z) →
        (∀ᵐ z ∂(volume.restrict (halfSpace d T)),
          Dt' 0 z + ∑ i, ∑ j, (a z.1 i j : ℂ) * D' (Pi.single i 1 + Pi.single j 1) z -
            (lam : ℂ) * D' 0 z = f z) →
        D' 0 =ᵐ[volume.restrict (halfSpace d T)] D 0) ∧
    ∃ N : ℝ≥0, ∀ a : ℝ → Matrix (Fin d) (Fin d) ℝ, IsCh4Coeff κ a → ∀ lam : ℝ, 0 ≤ lam →
      ∀ (T : WithBot ℝ) (D Dt : (Fin d → ℕ) → ℝ × (Fin d → ℝ) → ℂ),
        IsW1k2pSobolev 2 k (halfSpace d T) D Dt →
        w0kNorm 2 k (volume.restrict (halfSpace d T)) (fun α (_ : Unit) => Dt α) +
            w0kNorm 2 k (volume.restrict (halfSpace d T)) (fun α (c : Fin d × Fin d) =>
              D (α + Pi.single c.1 1 + Pi.single c.2 1)) +
            ENNReal.ofReal lam *
              w0kNorm 2 k (volume.restrict (halfSpace d T)) (fun α (_ : Unit) => D α) ≤
          (N : ℝ≥0∞) * w0kNorm 2 k (volume.restrict (halfSpace d T)) (fun α (_ : Unit) z =>
            Dt α z + ∑ i, ∑ j, (a z.1 i j : ℂ) * D (α + Pi.single i 1 + Pi.single j 1) z -
              (lam : ℂ) * D α z) :=
  ⟨fun _ ha _ hlam T _ hf => ⟨krylov_thm_2_2_12_exists_all_k d hκ k ha hlam T hf,
    fun D Dt D' Dt' hU hU' h1 h2 =>
      krylov_thm_2_2_12_unique_all_k hκ k ha hlam D Dt D' Dt' hU hU' h1 h2⟩,
    krylov_thm_2_2_12_estimate_all_k d hκ k⟩

end ReactionDiffusionLib.Krylov.HigherK

end
