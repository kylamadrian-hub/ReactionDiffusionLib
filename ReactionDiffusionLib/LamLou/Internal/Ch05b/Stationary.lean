/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.LamLou.Internal.Ch05b.Prop516
public import ReactionDiffusionLib.LamLou.Ch01.IsObliqueClassicalSubequilibrium
public import ReactionDiffusionLib.LamLou.Ch01.IsObliqueClassicalSuperequilibrium
import ReactionDiffusionLib.LamLou.Ch01.Rem1_2_3

/-!
# Comparison of solutions of (5.1) with stationary sub- and superequilibria

For `F` with (5.4) only, a nonnegative classical (resp. generalized) subequilibrium `θ̲ ∈ C(Ω̄)`
below `u(·, 0)` stays below a nonnegative classical solution `u` of (5.1) on `Ω̄ × [0, T]`, and
symmetrically for superequilibria. Route: the comparison core of `Ch05b.Compare` for the truncated
nonlinearity `truncF`; classical equilibria enter through Remark 1.2.3.

## Main statements

* `ReactionDiffusionLib.LamLou.Internal.Ch05b.le_of_subequilibrium_of_supersolution`
* `ReactionDiffusionLib.LamLou.Internal.Ch05b.le_of_subsolution_of_superequilibrium`
-/

public section

namespace ReactionDiffusionLib.LamLou.Internal.Ch05b

open Set Filter Topology TauCeti.PDE ReactionDiffusionLib.LamLou
open ReactionDiffusionLib.LamLou.Internal.Ch01Cmp

variable {N : ℕ}

set_option hygiene false in
local notation "E" => EuclideanSpace ℝ (Fin N)

variable {Ω : Set E} {a : E → Matrix (Fin N) (Fin N) ℝ} {b p : E → E} {c p0 : E → ℝ}
  {F : E → ℝ → ℝ} {g : E → ℝ}

theorem isObliqueClassicalSubequilibrium_truncF (hg : ∀ x ∈ closure Ω, 0 ≤ g x)
    (h : IsObliqueClassicalSubequilibrium Ω a b c p p0 (fun x s _ => F x s) g) :
    IsObliqueClassicalSubequilibrium Ω a b c p p0 (truncF Ω F) g := by
  obtain ⟨h1, h2, Dθ, h3, h4, h5, h6⟩ := h
  refine ⟨h1, h2, Dθ, h3, h4, fun x hx => ?_, h6⟩
  have := h5 x hx
  rw [truncF_of_mem hx (hg x (subset_closure hx))]
  exact this

theorem isObliqueClassicalSuperequilibrium_truncF (hg : ∀ x ∈ closure Ω, 0 ≤ g x)
    (h : IsObliqueClassicalSuperequilibrium Ω a b c p p0 (fun x s _ => F x s) g) :
    IsObliqueClassicalSuperequilibrium Ω a b c p p0 (truncF Ω F) g := by
  obtain ⟨h1, h2, Dθ, h3, h4, h5, h6⟩ := h
  refine ⟨h1, h2, Dθ, h3, h4, fun x hx => ?_, h6⟩
  have := h5 x hx
  rw [truncF_of_mem hx (hg x (subset_closure hx))]
  exact this

theorem isParabolicClassicalBoundarySubsolution_mono {I J : Set ℝ} {pp : E × ℝ → E}
    {pp0 g' u : E × ℝ → ℝ} (hJI : J ⊆ I)
    (h : IsParabolicClassicalBoundarySubsolution Ω I J pp pp0 g' u) :
    IsParabolicClassicalBoundarySubsolution Ω J J pp pp0 g' u := by
  obtain ⟨h1, Du, h2, h3, h4⟩ := h
  exact ⟨h1.mono (prod_mono subset_rfl hJI), Du, h2.mono (prod_mono subset_rfl hJI),
    fun X hX => h3 X ⟨hX.1, hJI hX.2⟩, h4⟩

theorem isParabolicClassicalBoundarySupersolution_mono {I J : Set ℝ} {pp : E × ℝ → E}
    {pp0 g' u : E × ℝ → ℝ} (hJI : J ⊆ I)
    (h : IsParabolicClassicalBoundarySupersolution Ω I J pp pp0 g' u) :
    IsParabolicClassicalBoundarySupersolution Ω J J pp pp0 g' u := by
  obtain ⟨h1, Du, h2, h3, h4⟩ := h
  exact ⟨h1.mono (prod_mono subset_rfl hJI), Du, h2.mono (prod_mono subset_rfl hJI),
    fun X hX => h3 X ⟨hX.1, hJI hX.2⟩, h4⟩

/-- Interior and boundary subsolution data of a nonnegative (classical or generalized)
subequilibrium, for the truncated nonlinearity. -/
theorem subequilibrium_data (hΩo : IsOpen Ω) {T : ℝ}
    (hg_nn : ∀ x ∈ closure Ω, 0 ≤ g x)
    (hg : IsObliqueClassicalSubequilibrium Ω a b c p p0 (fun x s _ => F x s) g ∨
      IsObliqueGenSubequilibrium Ω a b c p p0 (fun x s _ => F x s) g) :
    (∀ X₀ ∈ Ω ×ˢ Ioc 0 T, ∀ R : ℝ, IsIntSub (Ω ×ˢ Ioc 0 T) (fun X => a X.1) (fun X => b X.1)
      (fun X => c X.1) (fun X s q => truncF Ω F X.1 s q) (fun X => g X.1) X₀ False R) ∧
    ∀ z ∈ frontier Ω, ∀ s ∈ Ioc 0 T, IsBdrySub Ω (p z) (p0 z) (fun x => g x) z := by
  rcases hg with hcl | hgen
  · obtain ⟨hsub, hbsub⟩ :=
      (lamlou_rem_1_2_3 hΩo T).1 (isObliqueClassicalSubequilibrium_truncF hg_nn hcl)
    have hb := isParabolicClassicalBoundarySubsolution_mono Ioc_subset_Icc_self hbsub
    obtain ⟨-, Dg, -, hDg, -⟩ := id hb
    refine ⟨fun X₀ hX₀ R => ?_, fun z hz s hs => ?_⟩
    · exact isIntSub_of_classical hΩo le_rfl (by simp) hsub hDg hX₀ False False.elim
    · exact isBdrySub_of_classical hb hz hs
  · have h' := isObliqueGenSubequilibrium_truncF hg_nn hgen
    exact ⟨fun X₀ hX₀ R => isIntSub_of_subequilibrium h' hX₀ R,
      fun z hz _ _ => isBdrySub_of_subequilibrium h' hz⟩

/-- Interior and boundary supersolution data of a nonnegative (classical or generalized)
superequilibrium, for the truncated nonlinearity. -/
theorem superequilibrium_data (hΩo : IsOpen Ω) {T : ℝ}
    (hg_nn : ∀ x ∈ closure Ω, 0 ≤ g x)
    (hg : IsObliqueClassicalSuperequilibrium Ω a b c p p0 (fun x s _ => F x s) g ∨
      IsObliqueGenSuperequilibrium Ω a b c p p0 (fun x s _ => F x s) g) :
    (∀ X₀ ∈ Ω ×ˢ Ioc 0 T, ∀ R : ℝ, IsIntSuper (Ω ×ˢ Ioc 0 T) (fun X => a X.1) (fun X => b X.1)
      (fun X => c X.1) (fun X s q => truncF Ω F X.1 s q) (fun X => g X.1) X₀ False R) ∧
    ∀ z ∈ frontier Ω, ∀ s ∈ Ioc 0 T, IsBdrySuper Ω (p z) (p0 z) (fun x => g x) z := by
  rcases hg with hcl | hgen
  · obtain ⟨hsup, hbsup⟩ :=
      (lamlou_rem_1_2_3 hΩo T).2.1 (isObliqueClassicalSuperequilibrium_truncF hg_nn hcl)
    have hb := isParabolicClassicalBoundarySupersolution_mono Ioc_subset_Icc_self hbsup
    obtain ⟨-, Dg, -, hDg, -⟩ := id hb
    refine ⟨fun X₀ hX₀ R => ?_, fun z hz s hs => ?_⟩
    · exact isIntSuper_of_classical hΩo le_rfl (by simp) hsup hDg hX₀ False False.elim
    · exact isBdrySuper_of_classical hb hz hs
  · have h' := isObliqueGenSuperequilibrium_truncF hg_nn hgen
    exact ⟨fun X₀ hX₀ R => isIntSuper_of_superequilibrium h' hX₀ R,
      fun z hz _ _ => isBdrySuper_of_superequilibrium h' hz⟩

variable {β : ℝ} {T : ℝ} {u : E × ℝ → ℝ}

/-- A nonnegative subequilibrium below `u(·, 0)` stays below a nonnegative classical
supersolution `u` of (5.1). -/
theorem le_of_subequilibrium_of_supersolution (hset : IsObliqueEllipticSetting Ω a b c p p0)
    (hβ : 0 < β)
    (hF : ∀ R : ℝ, ∃ C₁ : ℝ, ∀ x₁ ∈ Ω, ∀ x₂ ∈ Ω, ∀ s₁ ∈ Icc 0 R, ∀ s₂ ∈ Icc 0 R,
      |F x₁ s₁ - F x₂ s₂| ≤ C₁ * (‖x₁ - x₂‖ ^ β + |s₁ - s₂|))
    (hT : 0 < T) (hu_nn : ∀ X ∈ Ω ×ˢ Ioc 0 T, 0 ≤ u X)
    (hu_cont : ContinuousOn u (closure Ω ×ˢ Icc 0 T))
    (hsup : IsParabolicClassicalSupersolution (Ω ×ˢ Ioc 0 T) (fun X => a X.1) (fun X => b X.1)
      (fun X => c X.1) (fun X s _ => F X.1 s) u)
    (hBsup : IsParabolicClassicalBoundarySupersolution Ω (Ioc 0 T) (Ioc 0 T) (fun X => p X.1)
      (fun X => p0 X.1) (fun _ => 0) u)
    (hg_cont : ContinuousOn g (closure Ω)) (hg_nn : ∀ x ∈ closure Ω, 0 ≤ g x)
    (hg : IsObliqueClassicalSubequilibrium Ω a b c p p0 (fun x s _ => F x s) g ∨
      IsObliqueGenSubequilibrium Ω a b c p p0 (fun x s _ => F x s) g)
    (h0 : ∀ x ∈ Ω, g x ≤ u (x, 0)) :
    ∀ X ∈ closure Ω ×ˢ Icc 0 T, g X.1 ≤ u X := by
  have hΩ := hset.1
  have hΩo : IsOpen Ω := (isSmoothConnectedDomain_iff.mp hΩ).1.isOpen
  have hsup' := isParabolicClassicalSupersolution_truncF
    (fun X (hX : X ∈ Ω ×ˢ Ioc 0 T) => hX.1) hu_nn hsup
  obtain ⟨-, Du, hDuc, hDu, -⟩ := id hBsup
  obtain ⟨hint, hbd⟩ := subequilibrium_data (T := T) hΩo hg_nn hg
  have key := le_of_data_autonomous_indep hset (truncF_indep Ω F) (truncF_lip hβ hF) hT.le
    (w₁ := fun X => g X.1) (w₂ := fun X => u (X.1, X.2 + 0))
    (hg_cont.comp continuousOn_fst fun X hX => hX.1)
    (continuousOn_shift hu_cont le_rfl (by simp)) (fun x hx => by simpa using h0 x hx)
    (fun t₁ ht₁ => by
      obtain ⟨R, hR⟩ := exists_norm_le_of_continuousOn hΩ hDuc ht₁
      exact ⟨R, fun X₀ hX₀ ht => ⟨False, True, Or.inr trivial, hint X₀ hX₀ R,
        isIntSuper_of_classical hΩo le_rfl (by simp) hsup' hDu hX₀ True
          fun _ => hR _ ⟨subset_closure hX₀.1, by simpa using ht, by simpa using hX₀.2.2⟩⟩⟩)
    (fun X₀ hX₀ => ⟨hbd X₀.1 hX₀.1 X₀.2 hX₀.2,
      isBdrySuper_of_classical hBsup hX₀.1 (s := X₀.2 + 0) (by simpa using hX₀.2)⟩)
  intro X hX
  simpa using key X hX

/-- A nonnegative classical subsolution `u` of (5.1) below a nonnegative superequilibrium at
`t = 0` stays below it. -/
theorem le_of_subsolution_of_superequilibrium (hset : IsObliqueEllipticSetting Ω a b c p p0)
    (hβ : 0 < β)
    (hF : ∀ R : ℝ, ∃ C₁ : ℝ, ∀ x₁ ∈ Ω, ∀ x₂ ∈ Ω, ∀ s₁ ∈ Icc 0 R, ∀ s₂ ∈ Icc 0 R,
      |F x₁ s₁ - F x₂ s₂| ≤ C₁ * (‖x₁ - x₂‖ ^ β + |s₁ - s₂|))
    (hT : 0 < T) (hu_nn : ∀ X ∈ Ω ×ˢ Ioc 0 T, 0 ≤ u X)
    (hu_cont : ContinuousOn u (closure Ω ×ˢ Icc 0 T))
    (hsub : IsParabolicClassicalSubsolution (Ω ×ˢ Ioc 0 T) (fun X => a X.1) (fun X => b X.1)
      (fun X => c X.1) (fun X s _ => F X.1 s) u)
    (hBsub : IsParabolicClassicalBoundarySubsolution Ω (Ioc 0 T) (Ioc 0 T) (fun X => p X.1)
      (fun X => p0 X.1) (fun _ => 0) u)
    (hg_cont : ContinuousOn g (closure Ω)) (hg_nn : ∀ x ∈ closure Ω, 0 ≤ g x)
    (hg : IsObliqueClassicalSuperequilibrium Ω a b c p p0 (fun x s _ => F x s) g ∨
      IsObliqueGenSuperequilibrium Ω a b c p p0 (fun x s _ => F x s) g)
    (h0 : ∀ x ∈ Ω, u (x, 0) ≤ g x) :
    ∀ X ∈ closure Ω ×ˢ Icc 0 T, u X ≤ g X.1 := by
  have hΩ := hset.1
  have hΩo : IsOpen Ω := (isSmoothConnectedDomain_iff.mp hΩ).1.isOpen
  have hsub' := isParabolicClassicalSubsolution_truncF
    (fun X (hX : X ∈ Ω ×ˢ Ioc 0 T) => hX.1) hu_nn hsub
  obtain ⟨-, Du, hDuc, hDu, -⟩ := id hBsub
  obtain ⟨hint, hbd⟩ := superequilibrium_data (T := T) hΩo hg_nn hg
  have key := le_of_data_autonomous_indep hset (truncF_indep Ω F) (truncF_lip hβ hF) hT.le
    (w₁ := fun X => u (X.1, X.2 + 0)) (w₂ := fun X => g X.1)
    (continuousOn_shift hu_cont le_rfl (by simp))
    (hg_cont.comp continuousOn_fst fun X hX => hX.1) (fun x hx => by simpa using h0 x hx)
    (fun t₁ ht₁ => by
      obtain ⟨R, hR⟩ := exists_norm_le_of_continuousOn hΩ hDuc ht₁
      exact ⟨R, fun X₀ hX₀ ht => ⟨True, False, Or.inl trivial,
        isIntSub_of_classical hΩo le_rfl (by simp) hsub' hDu hX₀ True
          (fun _ => hR _ ⟨subset_closure hX₀.1, by simpa using ht, by simpa using hX₀.2.2⟩),
        hint X₀ hX₀ R⟩⟩)
    (fun X₀ hX₀ => ⟨isBdrySub_of_classical hBsub hX₀.1 (s := X₀.2 + 0) (by simpa using hX₀.2),
      hbd X₀.1 hX₀.1 X₀.2 hX₀.2⟩)
  intro X hX
  simpa using key X hX

end ReactionDiffusionLib.LamLou.Internal.Ch05b

end
