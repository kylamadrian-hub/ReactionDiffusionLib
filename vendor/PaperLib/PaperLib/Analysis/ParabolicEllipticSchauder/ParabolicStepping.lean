module

public import PaperLib.Analysis.ParabolicEllipticSchauder.SlabBridge
import PaperLib.Analysis.ParabolicEllipticSchauder.ParabolicRegularizer

/-!
# Time Gluing and Finite-Step Induction for Parabolic Neumann Schauder Regularity

Combines the uniform short-time zero-initial-data regularizer solver from `ParabolicRegularizer`
with the cylinder/slab bridges from `SlabBridge` to prove global-in-time parabolic Neumann
Schauder existence and quantitative $C^{2+\alpha, 1+\alpha/2}(\overline{Q_T})$ estimates for any
time horizon $T > 0$:

1. **Time gluing (`glueTime`)**: glues two solutions across an interface $t = T_1$ with exact
   two-sided time differentiability at $t = T_1$ (forced by agreement of spatial slices and the
   parabolic PDE) and exact additive $C^{2+\alpha, 1+\alpha/2}$ norm bound.
2. **Single-slab nonzero-initial-data solver**: reduces compatible initial data $u_0 \in
   C^{2,\alpha}(\overline{\Omega})$ to zero initial data via `residualForcingCylHolder`, applies
   `exists_short_time_zero_init_solver`, and transfers back via `extrapolateSlab`.
3. **Finite-step induction (`parabolic_neumann_schauder_same_exponent`)**: subdivides $[0, T]$ into
   $N = \max(1, \lceil T / \tau_0 \rceil)$ slabs of width $h = T / N \le \tau_0$ and iterates the
   single-slab solver and gluing theorem to obtain the global parabolic Neumann Schauder theorem.
-/

public section

noncomputable section

open MeasureTheory Metric Set Filter Topology Finset TauCeti ParabolicSpaceTime
  ParabolicC2HolderSpace
open scoped ContDiff ENNReal NNReal Gradient InnerProductSpace Laplacian

namespace TauCeti.PDE

/-! ### Section 1: Time Gluing Across an Interface -/

section TimeGluing

variable {n : ℕ}

/-- Piecewise-in-time gluing of `u₁` on `{t ≤ T₁}` and time-shifted `u₂` on `{t > T₁}`. -/
def glueTime (T₁ : ℝ)
    (u₁ u₂ : ParabolicSpaceTime (EuclideanSpace ℝ (Fin n)) → ℝ)
    (p : ParabolicSpaceTime (EuclideanSpace ℝ (Fin n))) : ℝ :=
  if p.time ≤ T₁ then u₁ p else u₂ (timeShift (-T₁) p)

private lemma timeShift_ofCoords (s : ℝ) (x : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    timeShift s (ofCoords x t) = ofCoords x (t + s) := by
  ext <;> simp [timeShift_def]

private lemma glueTime_of_le {T₁ : ℝ}
    {u₁ u₂ : ParabolicSpaceTime (EuclideanSpace ℝ (Fin n)) → ℝ}
    {p : ParabolicSpaceTime (EuclideanSpace ℝ (Fin n))} (hp : p.time ≤ T₁) :
    glueTime T₁ u₁ u₂ p = u₁ p := by
  simp [glueTime, hp]

private lemma glueTime_of_gt {T₁ : ℝ}
    {u₁ u₂ : ParabolicSpaceTime (EuclideanSpace ℝ (Fin n)) → ℝ}
    {p : ParabolicSpaceTime (EuclideanSpace ℝ (Fin n))} (hp : T₁ < p.time) :
    glueTime T₁ u₁ u₂ p = u₂ (timeShift (-T₁) p) := by
  simp [glueTime, not_le.mpr hp]

private lemma glueTime_of_ge_on {T₁ : ℝ} {S : Set (EuclideanSpace ℝ (Fin n))}
    {u₁ u₂ : ParabolicSpaceTime (EuclideanSpace ℝ (Fin n)) → ℝ}
    (hmatch : ∀ x ∈ S, u₁ (ofCoords x T₁) = u₂ (ofCoords x 0))
    {p : ParabolicSpaceTime (EuclideanSpace ℝ (Fin n))} (hpx : p.space ∈ S) (hpt : T₁ ≤ p.time) :
    glueTime T₁ u₁ u₂ p = u₂ (timeShift (-T₁) p) := by
  rcases lt_or_eq_of_le hpt with hlt | heq
  · exact glueTime_of_gt hlt
  · rw [glueTime_of_le heq.ge]
    have hp1 : p = ofCoords p.space T₁ := by
      ext
      · simp
      · simpa using heq.symm
    rw [hp1, timeShift_ofCoords, add_neg_cancel]
    exact hmatch p.space hpx

private lemma glueTime_slice_le {T₁ t : ℝ}
    (u₁ u₂ : ParabolicSpaceTime (EuclideanSpace ℝ (Fin n)) → ℝ) (ht : t ≤ T₁) :
    (fun x ↦ glueTime T₁ u₁ u₂ (ofCoords x t)) = fun x ↦ u₁ (ofCoords x t) :=
  funext fun x ↦ glueTime_of_le (by simpa using ht)

private lemma glueTime_slice_gt {T₁ t : ℝ}
    (u₁ u₂ : ParabolicSpaceTime (EuclideanSpace ℝ (Fin n)) → ℝ) (ht : T₁ < t) :
    (fun x ↦ glueTime T₁ u₁ u₂ (ofCoords x t)) = fun x ↦ u₂ (ofCoords x (t - T₁)) :=
  funext fun x ↦ by
    rw [glueTime_of_gt (by simpa using ht), timeShift_ofCoords, sub_eq_add_neg]

private lemma continuousOn_glueTime {Ω : Set (EuclideanSpace ℝ (Fin n))} {T₁ h : ℝ}
    (hT₁ : 0 < T₁) (hh : 0 < h)
    {g₁ g₂ : ParabolicSpaceTime (EuclideanSpace ℝ (Fin n)) → ℝ}
    (hg₁ : ContinuousOn g₁ (closure (parabolicCylinder Ω T₁)))
    (hg₂ : ContinuousOn g₂ (closure (parabolicCylinder Ω h)))
    (hmatch : ∀ x ∈ closure Ω, g₁ (ofCoords x T₁) = g₂ (ofCoords x 0)) :
    ContinuousOn (glueTime T₁ g₁ g₂) (closure (parabolicCylinder Ω (T₁ + h))) := by
  set S₁ : Set (ParabolicSpaceTime (EuclideanSpace ℝ (Fin n))) :=
    closure (parabolicCylinder Ω T₁)
  set S₂ : Set (ParabolicSpaceTime (EuclideanSpace ℝ (Fin n))) :=
    timeShift (-T₁) ⁻¹' closure (parabolicCylinder Ω h)
  have hunion : closure (parabolicCylinder Ω (T₁ + h)) = S₁ ∪ S₂ := by
    ext p
    simp only [S₁, S₂, Set.mem_union, Set.mem_preimage,
      mem_closure_parabolicCylinder_iff (by linarith : 0 < T₁ + h),
      mem_closure_parabolicCylinder_iff hT₁, mem_closure_parabolicCylinder_iff hh,
      space_timeShift, time_timeShift, Set.mem_Icc]
    constructor
    · rintro ⟨hx, h0, h1⟩
      rcases le_or_gt p.time T₁ with hle | hgt
      · exact Or.inl ⟨hx, h0, hle⟩
      · exact Or.inr ⟨hx, by linarith, by linarith⟩
    · rintro (⟨hx, h0, h1⟩ | ⟨hx, h0, h1⟩)
      · exact ⟨hx, h0, by linarith⟩
      · exact ⟨hx, by linarith, by linarith⟩
  have hc₁ : ContinuousOn (glueTime T₁ g₁ g₂) S₁ :=
    hg₁.congr fun p hp ↦ glueTime_of_le ((mem_closure_parabolicCylinder_iff hT₁).mp hp).2.2
  have hc₂ : ContinuousOn (glueTime T₁ g₁ g₂) S₂ := by
    refine (hg₂.comp (timeShift (-T₁)).continuous.continuousOn (mapsTo_preimage _ _)).congr
      fun p hp ↦ ?_
    obtain ⟨hx, ht⟩ := (mem_closure_parabolicCylinder_iff hh).mp hp
    rw [space_timeShift] at hx
    rw [time_timeShift] at ht
    exact glueTime_of_ge_on hmatch hx (by linarith [ht.1])
  rw [hunion]
  exact hc₁.union_of_isClosed hc₂ isClosed_closure
    (isClosed_closure.preimage (timeShift (-T₁)).continuous)

private lemma parabolicHolderENorm_glueTime_le {θ : ℝ} (hθ : 0 ≤ θ)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {T₁ h : ℝ} (hT₁ : 0 < T₁) (hh : 0 < h)
    {g₁ g₂ : ParabolicSpaceTime (EuclideanSpace ℝ (Fin n)) → ℝ}
    (hmatch : ∀ x ∈ closure Ω, g₁ (ofCoords x T₁) = g₂ (ofCoords x 0)) :
    parabolicHolderENorm θ Ω (T₁ + h) (glueTime T₁ g₁ g₂) ≤
      parabolicHolderENorm θ Ω T₁ g₁ + parabolicHolderENorm θ Ω h g₂ := by
  have hsum_pos : 0 < T₁ + h := by linarith
  rw [parabolicHolderENorm_apply, parabolicHolderENorm_apply, parabolicHolderENorm_apply]
  have hmem₁ : ∀ p ∈ closure (parabolicCylinder Ω (T₁ + h)), p.time ≤ T₁ →
      p ∈ closure (parabolicCylinder Ω T₁) := fun p hp hle ↦ by
    obtain ⟨hx, ht⟩ := (mem_closure_parabolicCylinder_iff hsum_pos).mp hp
    exact (mem_closure_parabolicCylinder_iff hT₁).mpr ⟨hx, ht.1, hle⟩
  have hmem₂ : ∀ p ∈ closure (parabolicCylinder Ω (T₁ + h)), T₁ ≤ p.time →
      timeShift (-T₁) p ∈ closure (parabolicCylinder Ω h) := fun p hp hge ↦ by
    obtain ⟨hx, ht⟩ := (mem_closure_parabolicCylinder_iff hsum_pos).mp hp
    refine (mem_closure_parabolicCylinder_iff hh).mpr ⟨by simpa using hx, ?_⟩
    rw [time_timeShift]
    exact ⟨by linarith, by linarith [ht.2]⟩
  have hsup : (⨆ p ∈ closure (parabolicCylinder Ω (T₁ + h)),
        ENNReal.ofReal |glueTime T₁ g₁ g₂ p|) ≤
      (⨆ p ∈ closure (parabolicCylinder Ω T₁), ENNReal.ofReal |g₁ p|) +
        (⨆ p ∈ closure (parabolicCylinder Ω h), ENNReal.ofReal |g₂ p|) := by
    refine iSup₂_le fun p hp ↦ ?_
    rcases le_or_gt p.time T₁ with hle | hgt
    · rw [glueTime_of_le hle]
      exact (le_biSup (fun q ↦ ENNReal.ofReal |g₁ q|) (hmem₁ p hp hle)).trans le_self_add
    · rw [glueTime_of_gt hgt]
      exact (le_biSup (fun q ↦ ENNReal.ofReal |g₂ q|) (hmem₂ p hp hgt.le)).trans le_add_self
  have hcross : ∀ a ∈ closure (parabolicCylinder Ω (T₁ + h)),
      ∀ b ∈ closure (parabolicCylinder Ω (T₁ + h)), a.time ≤ T₁ → T₁ < b.time →
      ENNReal.ofReal (|g₁ a - g₂ (timeShift (-T₁) b)| / dist a b ^ θ) ≤
        (⨆ p ∈ closure (parabolicCylinder Ω T₁),
          ⨆ q ∈ closure (parabolicCylinder Ω T₁) \ {p},
            ENNReal.ofReal (|g₁ p - g₁ q| / dist p q ^ θ)) +
        (⨆ p ∈ closure (parabolicCylinder Ω h),
          ⨆ q ∈ closure (parabolicCylinder Ω h) \ {p},
            ENNReal.ofReal (|g₂ p - g₂ q| / dist p q ^ θ)) := fun a ha b hb haT hbT ↦ by
    have hax := ((mem_closure_parabolicCylinder_iff hsum_pos).mp ha).1
    set m : ParabolicSpaceTime (EuclideanSpace ℝ (Fin n)) := ofCoords a.space T₁
    set m' : ParabolicSpaceTime (EuclideanSpace ℝ (Fin n)) := ofCoords a.space 0
    set b' : ParabolicSpaceTime (EuclideanSpace ℝ (Fin n)) := timeShift (-T₁) b
    have hm_mem : m ∈ closure (parabolicCylinder Ω T₁) :=
      (mem_closure_parabolicCylinder_iff hT₁).mpr ⟨by simpa [m] using hax, by simp [m, hT₁.le]⟩
    have hm'_mem : m' ∈ closure (parabolicCylinder Ω h) :=
      (mem_closure_parabolicCylinder_iff hh).mpr ⟨by simpa [m'] using hax, by simp [m', hh.le]⟩
    have hb'_mem : b' ∈ closure (parabolicCylinder Ω h) := hmem₂ b hb hbT.le
    have ha_mem : a ∈ closure (parabolicCylinder Ω T₁) := hmem₁ a ha haT
    have hdist_am : dist a m ≤ dist a b := by
      rw [dist_eq, dist_eq]
      simp only [m, space_ofCoords, time_ofCoords, dist_self, zero_add]
      have habs : |a.time - T₁| ≤ |a.time - b.time| := by
        rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]; linarith
      exact (Real.sqrt_le_sqrt habs).trans (le_add_of_nonneg_left dist_nonneg)
    have hdist_mb : dist m' b' ≤ dist a b := by
      have hm'_eq : m' = timeShift (-T₁) m := by
        rw [timeShift_ofCoords, add_neg_cancel]
      rw [hm'_eq]
      dsimp only [b']
      rw [(timeShift (-T₁)).dist_eq m b, dist_eq, dist_eq]
      simp only [m, space_ofCoords, time_ofCoords]
      have habs : |T₁ - b.time| ≤ |a.time - b.time| := by
        rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]; linarith
      exact add_le_add le_rfl (Real.sqrt_le_sqrt habs)
    have htri : |g₁ a - g₂ b'| / dist a b ^ θ ≤
        |g₁ a - g₁ m| / dist a b ^ θ + |g₂ m' - g₂ b'| / dist a b ^ θ := by
      rw [← add_div]
      refine div_le_div_of_nonneg_right ?_ (Real.rpow_nonneg dist_nonneg θ)
      have heq : g₁ a - g₂ b' = (g₁ a - g₁ m) + (g₂ m' - g₂ b') := by
        rw [hmatch a.space hax]; ring
      rw [heq]
      exact abs_add_le _ _
    have h1 : ENNReal.ofReal (|g₁ a - g₁ m| / dist a b ^ θ) ≤
        ⨆ p ∈ closure (parabolicCylinder Ω T₁),
          ⨆ q ∈ closure (parabolicCylinder Ω T₁) \ {p},
            ENNReal.ofReal (|g₁ p - g₁ q| / dist p q ^ θ) := by
      by_cases ham : m = a
      · rw [ham, sub_self, abs_zero, zero_div, ENNReal.ofReal_zero]; exact bot_le
      · have hpos : 0 < dist a m := dist_pos.mpr (Ne.symm ham)
        have hq : |g₁ a - g₁ m| / dist a b ^ θ ≤ |g₁ a - g₁ m| / dist a m ^ θ :=
          div_le_div_of_nonneg_left (abs_nonneg _) (Real.rpow_pos_of_pos hpos θ)
            (Real.rpow_le_rpow hpos.le hdist_am hθ)
        exact (ENNReal.ofReal_le_ofReal hq).trans
          ((le_biSup (fun q ↦ ENNReal.ofReal (|g₁ a - g₁ q| / dist a q ^ θ))
            (s := closure (parabolicCylinder Ω T₁) \ {a}) ⟨hm_mem, ham⟩).trans
            (le_biSup (fun p ↦ ⨆ q ∈ closure (parabolicCylinder Ω T₁) \ {p},
              ENNReal.ofReal (|g₁ p - g₁ q| / dist p q ^ θ)) ha_mem))
    have h2 : ENNReal.ofReal (|g₂ m' - g₂ b'| / dist a b ^ θ) ≤
        ⨆ p ∈ closure (parabolicCylinder Ω h),
          ⨆ q ∈ closure (parabolicCylinder Ω h) \ {p},
            ENNReal.ofReal (|g₂ p - g₂ q| / dist p q ^ θ) := by
      have hne : b' ≠ m' := fun heq ↦ by
        have ht := congrArg ParabolicSpaceTime.time heq
        simp only [b', m', time_timeShift, time_ofCoords] at ht
        linarith
      have hpos : 0 < dist m' b' := dist_pos.mpr (Ne.symm hne)
      have hq : |g₂ m' - g₂ b'| / dist a b ^ θ ≤ |g₂ m' - g₂ b'| / dist m' b' ^ θ :=
        div_le_div_of_nonneg_left (abs_nonneg _) (Real.rpow_pos_of_pos hpos θ)
          (Real.rpow_le_rpow hpos.le hdist_mb hθ)
      exact (ENNReal.ofReal_le_ofReal hq).trans
        ((le_biSup (fun q ↦ ENNReal.ofReal (|g₂ m' - g₂ q| / dist m' q ^ θ))
          (s := closure (parabolicCylinder Ω h) \ {m'}) ⟨hb'_mem, hne⟩).trans
          (le_biSup (fun p ↦ ⨆ q ∈ closure (parabolicCylinder Ω h) \ {p},
            ENNReal.ofReal (|g₂ p - g₂ q| / dist p q ^ θ)) hm'_mem))
    refine (ENNReal.ofReal_le_ofReal htri).trans ?_
    rw [ENNReal.ofReal_add (div_nonneg (abs_nonneg _) (Real.rpow_nonneg dist_nonneg _))
      (div_nonneg (abs_nonneg _) (Real.rpow_nonneg dist_nonneg _))]
    exact add_le_add h1 h2
  have hsem : (⨆ p ∈ closure (parabolicCylinder Ω (T₁ + h)),
        ⨆ q ∈ closure (parabolicCylinder Ω (T₁ + h)) \ {p},
          ENNReal.ofReal (|glueTime T₁ g₁ g₂ p - glueTime T₁ g₁ g₂ q| / dist p q ^ θ)) ≤
      (⨆ p ∈ closure (parabolicCylinder Ω T₁),
        ⨆ q ∈ closure (parabolicCylinder Ω T₁) \ {p},
          ENNReal.ofReal (|g₁ p - g₁ q| / dist p q ^ θ)) +
      (⨆ p ∈ closure (parabolicCylinder Ω h),
        ⨆ q ∈ closure (parabolicCylinder Ω h) \ {p},
          ENNReal.ofReal (|g₂ p - g₂ q| / dist p q ^ θ)) := by
    refine iSup₂_le fun p hp ↦ iSup₂_le fun q hq ↦ ?_
    rcases le_or_gt p.time T₁ with hpT | hpT <;> rcases le_or_gt q.time T₁ with hqT | hqT
    · rw [glueTime_of_le hpT, glueTime_of_le hqT]
      exact ((le_biSup (fun q' ↦ ENNReal.ofReal (|g₁ p - g₁ q'| / dist p q' ^ θ))
        (s := closure (parabolicCylinder Ω T₁) \ {p}) ⟨hmem₁ q hq.1 hqT, hq.2⟩).trans
        (le_biSup (fun p' ↦ ⨆ q' ∈ closure (parabolicCylinder Ω T₁) \ {p'},
          ENNReal.ofReal (|g₁ p' - g₁ q'| / dist p' q' ^ θ)) (hmem₁ p hp hpT))).trans le_self_add
    · rw [glueTime_of_le hpT, glueTime_of_gt hqT]
      exact hcross p hp q hq.1 hpT hqT
    · rw [glueTime_of_gt hpT, glueTime_of_le hqT, abs_sub_comm, dist_comm]
      exact hcross q hq.1 p hp hqT hpT
    · rw [glueTime_of_gt hpT, glueTime_of_gt hqT, ← (timeShift (-T₁)).dist_eq p q]
      have hne' : timeShift (-T₁) q ≠ timeShift (-T₁) p := fun heq ↦
        hq.2 ((timeShift (-T₁)).injective heq)
      exact ((le_biSup (fun q' ↦ ENNReal.ofReal
          (|g₂ (timeShift (-T₁) p) - g₂ q'| / dist (timeShift (-T₁) p) q' ^ θ))
        (s := closure (parabolicCylinder Ω h) \ {timeShift (-T₁) p})
        ⟨hmem₂ q hq.1 hqT.le, hne'⟩).trans
        (le_biSup (fun p' ↦ ⨆ q' ∈ closure (parabolicCylinder Ω h) \ {p'},
          ENNReal.ofReal (|g₂ p' - g₂ q'| / dist p' q' ^ θ)) (hmem₂ p hp hpT.le))).trans le_add_self
  calc _ ≤ _ := add_le_add hsup hsem
    _ = _ := by ac_rfl

private lemma parabolicGradTimeENorm_glueTime_le {θ : ℝ} (hθ : 0 < θ)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {T₁ h : ℝ} (hT₁ : 0 < T₁) (hh : 0 < h) (i : Fin n)
    {u₁ u₂ : ParabolicSpaceTime (EuclideanSpace ℝ (Fin n)) → ℝ}
    (hmatch : ∀ x : EuclideanSpace ℝ (Fin n), u₁ (ofCoords x T₁) = u₂ (ofCoords x 0)) :
    parabolicGradTimeENorm θ Ω (T₁ + h) i (glueTime T₁ u₁ u₂) ≤
      parabolicGradTimeENorm θ Ω T₁ i u₁ + parabolicGradTimeENorm θ Ω h i u₂ := by
  have hexp_pos : 0 < (1 + θ) / 2 := by linarith
  have hg_le : ∀ x t, t ≤ T₁ →
      parabolicSpatialGrad (glueTime T₁ u₁ u₂) (ofCoords x t) i =
        parabolicSpatialGrad u₁ (ofCoords x t) i := fun x t ht ↦ by
    simp only [parabolicSpatialGrad_apply, space_ofCoords, time_ofCoords,
      glueTime_slice_le u₁ u₂ ht]
  have hg_gt : ∀ x t, T₁ < t →
      parabolicSpatialGrad (glueTime T₁ u₁ u₂) (ofCoords x t) i =
        parabolicSpatialGrad u₂ (ofCoords x (t - T₁)) i := fun x t ht ↦ by
    simp only [parabolicSpatialGrad_apply, space_ofCoords, time_ofCoords,
      glueTime_slice_gt u₁ u₂ ht]
  have hg_match : ∀ x, parabolicSpatialGrad u₁ (ofCoords x T₁) i =
      parabolicSpatialGrad u₂ (ofCoords x 0) i := fun x ↦ by
    simp only [parabolicSpatialGrad_apply, space_ofCoords, time_ofCoords]
    have hfun : (fun y ↦ u₁ (ofCoords y T₁)) = fun y ↦ u₂ (ofCoords y 0) := funext hmatch
    rw [hfun]
  rw [parabolicGradTimeENorm_apply, parabolicGradTimeENorm_apply, parabolicGradTimeENorm_apply]
  have hcross : ∀ x ∈ closure Ω, ∀ a ∈ Icc (0 : ℝ) (T₁ + h), ∀ b ∈ Icc (0 : ℝ) (T₁ + h),
      a ≤ T₁ → T₁ < b →
      ENNReal.ofReal (|parabolicSpatialGrad u₁ (ofCoords x a) i -
          parabolicSpatialGrad u₂ (ofCoords x (b - T₁)) i| / |a - b| ^ ((1 + θ) / 2)) ≤
        (⨆ x' ∈ closure Ω, ⨆ t ∈ Icc (0 : ℝ) T₁, ⨆ s ∈ Icc (0 : ℝ) T₁ \ {t},
          ENNReal.ofReal (|parabolicSpatialGrad u₁ (ofCoords x' t) i -
            parabolicSpatialGrad u₁ (ofCoords x' s) i| / |t - s| ^ ((1 + θ) / 2))) +
        (⨆ x' ∈ closure Ω, ⨆ t ∈ Icc (0 : ℝ) h, ⨆ s ∈ Icc (0 : ℝ) h \ {t},
          ENNReal.ofReal (|parabolicSpatialGrad u₂ (ofCoords x' t) i -
            parabolicSpatialGrad u₂ (ofCoords x' s) i| / |t - s| ^ ((1 + θ) / 2))) :=
    fun x hx a ha b hb haT hbT ↦ by
      have htri : |parabolicSpatialGrad u₁ (ofCoords x a) i -
            parabolicSpatialGrad u₂ (ofCoords x (b - T₁)) i| / |a - b| ^ ((1 + θ) / 2) ≤
          |parabolicSpatialGrad u₁ (ofCoords x a) i -
            parabolicSpatialGrad u₁ (ofCoords x T₁) i| / |a - b| ^ ((1 + θ) / 2) +
          |parabolicSpatialGrad u₂ (ofCoords x 0) i -
            parabolicSpatialGrad u₂ (ofCoords x (b - T₁)) i| / |a - b| ^ ((1 + θ) / 2) := by
        rw [← add_div]
        refine div_le_div_of_nonneg_right ?_ (Real.rpow_nonneg (abs_nonneg _) _)
        have heq : parabolicSpatialGrad u₁ (ofCoords x a) i -
              parabolicSpatialGrad u₂ (ofCoords x (b - T₁)) i =
            (parabolicSpatialGrad u₁ (ofCoords x a) i -
              parabolicSpatialGrad u₁ (ofCoords x T₁) i) +
            (parabolicSpatialGrad u₂ (ofCoords x 0) i -
              parabolicSpatialGrad u₂ (ofCoords x (b - T₁)) i) := by
          rw [hg_match x]; ring
        rw [heq]; exact abs_add_le _ _
      have h1 : ENNReal.ofReal (|parabolicSpatialGrad u₁ (ofCoords x a) i -
            parabolicSpatialGrad u₁ (ofCoords x T₁) i| / |a - b| ^ ((1 + θ) / 2)) ≤
          ⨆ x' ∈ closure Ω, ⨆ t ∈ Icc (0 : ℝ) T₁, ⨆ s ∈ Icc (0 : ℝ) T₁ \ {t},
            ENNReal.ofReal (|parabolicSpatialGrad u₁ (ofCoords x' t) i -
              parabolicSpatialGrad u₁ (ofCoords x' s) i| / |t - s| ^ ((1 + θ) / 2)) := by
        by_cases ha_eq : T₁ = a
        · rw [ha_eq, sub_self, abs_zero, zero_div, ENNReal.ofReal_zero]; exact bot_le
        · have habs_pos : 0 < |a - T₁| := abs_sub_pos.mpr (Ne.symm ha_eq)
          have habs_le : |a - T₁| ≤ |a - b| := by
            rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]; linarith
          have hq : |parabolicSpatialGrad u₁ (ofCoords x a) i -
                parabolicSpatialGrad u₁ (ofCoords x T₁) i| / |a - b| ^ ((1 + θ) / 2) ≤
              |parabolicSpatialGrad u₁ (ofCoords x a) i -
                parabolicSpatialGrad u₁ (ofCoords x T₁) i| / |a - T₁| ^ ((1 + θ) / 2) :=
            div_le_div_of_nonneg_left (abs_nonneg _) (Real.rpow_pos_of_pos habs_pos _)
              (Real.rpow_le_rpow habs_pos.le habs_le hexp_pos.le)
          refine (ENNReal.ofReal_le_ofReal hq).trans ?_
          have hstep1 := le_biSup (fun s ↦ ENNReal.ofReal
            (|parabolicSpatialGrad u₁ (ofCoords x a) i -
              parabolicSpatialGrad u₁ (ofCoords x s) i| / |a - s| ^ ((1 + θ) / 2)))
            (s := Icc (0 : ℝ) T₁ \ {a}) ⟨⟨hT₁.le, le_rfl⟩, ha_eq⟩
          have hstep2 := le_biSup (fun t ↦ ⨆ s ∈ Icc (0 : ℝ) T₁ \ {t},
            ENNReal.ofReal (|parabolicSpatialGrad u₁ (ofCoords x t) i -
              parabolicSpatialGrad u₁ (ofCoords x s) i| / |t - s| ^ ((1 + θ) / 2)))
            (s := Icc (0 : ℝ) T₁) ⟨ha.1, haT⟩
          exact (hstep1.trans hstep2).trans
            (le_biSup (fun x' ↦ ⨆ t ∈ Icc (0 : ℝ) T₁, ⨆ s ∈ Icc (0 : ℝ) T₁ \ {t},
              ENNReal.ofReal (|parabolicSpatialGrad u₁ (ofCoords x' t) i -
                parabolicSpatialGrad u₁ (ofCoords x' s) i| / |t - s| ^ ((1 + θ) / 2))) hx)
      have h2 : ENNReal.ofReal (|parabolicSpatialGrad u₂ (ofCoords x 0) i -
            parabolicSpatialGrad u₂ (ofCoords x (b - T₁)) i| / |a - b| ^ ((1 + θ) / 2)) ≤
          ⨆ x' ∈ closure Ω, ⨆ t ∈ Icc (0 : ℝ) h, ⨆ s ∈ Icc (0 : ℝ) h \ {t},
            ENNReal.ofReal (|parabolicSpatialGrad u₂ (ofCoords x' t) i -
              parabolicSpatialGrad u₂ (ofCoords x' s) i| / |t - s| ^ ((1 + θ) / 2)) := by
        have hne : b - T₁ ≠ 0 := sub_ne_zero.mpr (ne_of_gt hbT)
        have habs_pos : 0 < |0 - (b - T₁)| := abs_sub_pos.mpr (Ne.symm hne)
        have habs_le : |0 - (b - T₁)| ≤ |a - b| := by
          rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]; linarith
        have hq : |parabolicSpatialGrad u₂ (ofCoords x 0) i -
              parabolicSpatialGrad u₂ (ofCoords x (b - T₁)) i| / |a - b| ^ ((1 + θ) / 2) ≤
            |parabolicSpatialGrad u₂ (ofCoords x 0) i -
              parabolicSpatialGrad u₂ (ofCoords x (b - T₁)) i| /
              |0 - (b - T₁)| ^ ((1 + θ) / 2) :=
          div_le_div_of_nonneg_left (abs_nonneg _) (Real.rpow_pos_of_pos habs_pos _)
            (Real.rpow_le_rpow habs_pos.le habs_le hexp_pos.le)
        refine (ENNReal.ofReal_le_ofReal hq).trans ?_
        have hstep1 := le_biSup (fun s ↦ ENNReal.ofReal (|parabolicSpatialGrad u₂ (ofCoords x 0) i -
          parabolicSpatialGrad u₂ (ofCoords x s) i| / |(0 : ℝ) - s| ^ ((1 + θ) / 2)))
          (s := Icc (0 : ℝ) h \ {0}) ⟨⟨by linarith, by linarith [hb.2]⟩, hne⟩
        have hstep2 := le_biSup (fun t ↦ ⨆ s ∈ Icc (0 : ℝ) h \ {t},
          ENNReal.ofReal (|parabolicSpatialGrad u₂ (ofCoords x t) i -
            parabolicSpatialGrad u₂ (ofCoords x s) i| / |t - s| ^ ((1 + θ) / 2)))
          (s := Icc (0 : ℝ) h) ⟨le_rfl, hh.le⟩
        exact (hstep1.trans hstep2).trans
          (le_biSup (fun x' ↦ ⨆ t ∈ Icc (0 : ℝ) h, ⨆ s ∈ Icc (0 : ℝ) h \ {t},
            ENNReal.ofReal (|parabolicSpatialGrad u₂ (ofCoords x' t) i -
              parabolicSpatialGrad u₂ (ofCoords x' s) i| / |t - s| ^ ((1 + θ) / 2))) hx)
      refine (ENNReal.ofReal_le_ofReal htri).trans ?_
      rw [ENNReal.ofReal_add (div_nonneg (abs_nonneg _) (Real.rpow_nonneg (abs_nonneg _) _))
        (div_nonneg (abs_nonneg _) (Real.rpow_nonneg (abs_nonneg _) _))]
      exact add_le_add h1 h2
  refine iSup₂_le fun x hx ↦ iSup₂_le fun t ht ↦ iSup₂_le fun s hs ↦ ?_
  rcases le_or_gt t T₁ with htT | htT <;> rcases le_or_gt s T₁ with hsT | hsT
  · rw [hg_le x t htT, hg_le x s hsT]
    have h1 := le_biSup (fun s' ↦ ENNReal.ofReal (|parabolicSpatialGrad u₁ (ofCoords x t) i -
      parabolicSpatialGrad u₁ (ofCoords x s') i| / |t - s'| ^ ((1 + θ) / 2)))
      (s := Icc (0 : ℝ) T₁ \ {t}) ⟨⟨hs.1.1, hsT⟩, hs.2⟩
    have h2 := le_biSup (fun t' ↦ ⨆ s' ∈ Icc (0 : ℝ) T₁ \ {t'},
      ENNReal.ofReal (|parabolicSpatialGrad u₁ (ofCoords x t') i -
        parabolicSpatialGrad u₁ (ofCoords x s') i| / |t' - s'| ^ ((1 + θ) / 2)))
      (s := Icc (0 : ℝ) T₁) ⟨ht.1, htT⟩
    exact ((h1.trans h2).trans
      (le_biSup (fun x' ↦ ⨆ t' ∈ Icc (0 : ℝ) T₁, ⨆ s' ∈ Icc (0 : ℝ) T₁ \ {t'},
        ENNReal.ofReal (|parabolicSpatialGrad u₁ (ofCoords x' t') i -
          parabolicSpatialGrad u₁ (ofCoords x' s') i| / |t' - s'| ^ ((1 + θ) / 2))) hx)).trans
      le_self_add
  · rw [hg_le x t htT, hg_gt x s hsT]
    exact hcross x hx t ht s hs.1 htT hsT
  · rw [hg_gt x t htT, hg_le x s hsT, abs_sub_comm, abs_sub_comm t s]
    exact hcross x hx s hs.1 t ht hsT htT
  · rw [hg_gt x t htT, hg_gt x s hsT]
    have hsub : t - s = (t - T₁) - (s - T₁) := by ring
    rw [hsub]
    have hne' : s - T₁ ≠ t - T₁ := fun heq ↦ hs.2 (Set.mem_singleton_iff.mpr (by linarith))
    have hs' : s - T₁ ∈ Icc (0 : ℝ) h \ {t - T₁} :=
      ⟨⟨by linarith, by linarith [hs.1.2]⟩, hne'⟩
    have ht' : t - T₁ ∈ Icc (0 : ℝ) h := ⟨by linarith, by linarith [ht.2]⟩
    have h1 := le_biSup (fun s' ↦ ENNReal.ofReal
      (|parabolicSpatialGrad u₂ (ofCoords x (t - T₁)) i -
        parabolicSpatialGrad u₂ (ofCoords x s') i| / |(t - T₁) - s'| ^ ((1 + θ) / 2))) hs'
    have h2 := le_biSup (fun t' ↦ ⨆ s' ∈ Icc (0 : ℝ) h \ {t'},
      ENNReal.ofReal (|parabolicSpatialGrad u₂ (ofCoords x t') i -
        parabolicSpatialGrad u₂ (ofCoords x s') i| / |t' - s'| ^ ((1 + θ) / 2))) ht'
    exact ((h1.trans h2).trans
      (le_biSup (fun x' ↦ ⨆ t' ∈ Icc (0 : ℝ) h, ⨆ s' ∈ Icc (0 : ℝ) h \ {t'},
        ENNReal.ofReal (|parabolicSpatialGrad u₂ (ofCoords x' t') i -
          parabolicSpatialGrad u₂ (ofCoords x' s') i| / |t' - s'| ^ ((1 + θ) / 2))) hx)).trans
      le_add_self

/-- Strong closed-cylinder parabolic Neumann solution invariant propagated across time slabs. -/
private def IsStrongParabolicNeumannSol (D : GaussGreenBundle n) (α : ℝ≥0) (T₁ : ℝ)
    (b : ParabolicSpaceTime (EuclideanSpace ℝ (Fin n)) → EuclideanSpace ℝ (Fin n))
    (c f : ParabolicSpaceTime (EuclideanSpace ℝ (Fin n)) → ℝ)
    (u₀ : EuclideanSpace ℝ (Fin n) → ℝ)
    (u : ParabolicSpaceTime (EuclideanSpace ℝ (Fin n)) → ℝ) : Prop :=
  MemParabolicC21Holder (α : ℝ) D.interiorSet T₁ u ∧
    (∀ x ∈ closure D.interiorSet, ∀ t ∈ Icc (0 : ℝ) T₁,
      DifferentiableAt ℝ (fun s ↦ u (ofCoords x s)) t) ∧
    (∀ x ∈ closure D.interiorSet, ∀ t ∈ Icc (0 : ℝ) T₁,
      parabolicNeumannOp b c u (ofCoords x t) = f (ofCoords x t)) ∧
    (∀ x ∈ D.boundarySet, ∀ t ∈ Icc (0 : ℝ) T₁,
      ⟪gradient (fun y ↦ u (ofCoords y t)) x, D.outwardNormal x⟫_ℝ = 0) ∧
    ∀ x : EuclideanSpace ℝ (Fin n), u (ofCoords x 0) = u₀ x

private lemma isStrongParabolicNeumannSol_to_classical {D : GaussGreenBundle n} {α : ℝ≥0}
    {T : ℝ} {b : ParabolicSpaceTime (EuclideanSpace ℝ (Fin n)) → EuclideanSpace ℝ (Fin n)}
    {c f : ParabolicSpaceTime (EuclideanSpace ℝ (Fin n)) → ℝ}
    {u₀ : EuclideanSpace ℝ (Fin n) → ℝ}
    {u : ParabolicSpaceTime (EuclideanSpace ℝ (Fin n)) → ℝ}
    (hu : IsStrongParabolicNeumannSol D α T b c f u₀ u) :
    MemParabolicC21Holder (α : ℝ) D.interiorSet T u ∧
      IsClassicalParabolicNeumannSolution D T b c f u₀ u := by
  obtain ⟨hreg, hdiff, hpde, hbc, hinit⟩ := hu
  obtain ⟨_, _, hT, hc2, _, hcont, _, _, _, _⟩ := memParabolicC21Holder_iff.mp hreg
  refine ⟨hreg, isClassicalParabolicNeumannSolution_iff.mpr ⟨hT, hcont,
    fun t ht ↦ hc2 t ⟨ht.1.le, ht.2⟩,
    fun x hx t ht ↦ hdiff x (subset_closure hx) t ⟨ht.1.le, ht.2⟩,
    fun x hx t ht ↦ hpde x (subset_closure hx) t ⟨ht.1.le, ht.2⟩,
    fun x hx t ht ↦ hbc x hx t ⟨ht.1.le, ht.2⟩,
    fun x _ ↦ hinit x⟩⟩

private lemma isStrongParabolicNeumannSol_glueTime {D : GaussGreenBundle n} {α : ℝ≥0}
    {T₁ h : ℝ} (hT₁ : 0 < T₁) (hh : 0 < h)
    {b : ParabolicSpaceTime (EuclideanSpace ℝ (Fin n)) → EuclideanSpace ℝ (Fin n)}
    {c f : ParabolicSpaceTime (EuclideanSpace ℝ (Fin n)) → ℝ}
    {u₀ : EuclideanSpace ℝ (Fin n) → ℝ}
    {u₁ u₂ : ParabolicSpaceTime (EuclideanSpace ℝ (Fin n)) → ℝ}
    (hu₁ : IsStrongParabolicNeumannSol D α T₁ b c f u₀ u₁)
    (hu₂ : IsStrongParabolicNeumannSol D α h (b ∘ timeShift T₁) (c ∘ timeShift T₁)
      (f ∘ timeShift T₁) (fun x ↦ u₁ (ofCoords x T₁)) u₂) :
    IsStrongParabolicNeumannSol D α (T₁ + h) b c f u₀ (glueTime T₁ u₁ u₂) ∧
      parabolicC21HolderNorm (α : ℝ) D.interiorSet (T₁ + h) (glueTime T₁ u₁ u₂) ≤
        parabolicC21HolderNorm (α : ℝ) D.interiorSet T₁ u₁ +
          parabolicC21HolderNorm (α : ℝ) D.interiorSet h u₂ := by
  obtain ⟨hreg₁, hdiff₁, hpde₁, hneum₁, hinit₁⟩ := hu₁
  obtain ⟨hreg₂, hdiff₂, hpde₂, hneum₂, hinit₂⟩ := hu₂
  obtain ⟨hα₀, hα₁, _, hc2₁, _, hcont₁, hgcont₁, hscont₁, htcont₁, hlt₁⟩ :=
    memParabolicC21Holder_iff.mp hreg₁
  obtain ⟨_, _, _, hc2₂, _, hcont₂, hgcont₂, hscont₂, htcont₂, hlt₂⟩ :=
    memParabolicC21Holder_iff.mp hreg₂
  set Ω := D.interiorSet
  set u := glueTime T₁ u₁ u₂
  have hsum_pos : 0 < T₁ + h := by linarith
  have hmatch : ∀ x : EuclideanSpace ℝ (Fin n), u₁ (ofCoords x T₁) = u₂ (ofCoords x 0) :=
    fun x ↦ (hinit₂ x).symm
  have hslice_eq : (fun y ↦ u₁ (ofCoords y T₁)) = fun y ↦ u₂ (ofCoords y 0) := funext hmatch
  have hdt_match : ∀ x ∈ closure Ω,
      parabolicTimeDeriv u₁ (ofCoords x T₁) = parabolicTimeDeriv u₂ (ofCoords x 0) := fun x hx ↦ by
    have h1 := hpde₁ x hx T₁ ⟨hT₁.le, le_rfl⟩
    have h2 := hpde₂ x hx 0 ⟨le_rfl, hh.le⟩
    simp only [parabolicNeumannOp_apply, parabolicSpatialGrad_apply, space_ofCoords, time_ofCoords,
      Function.comp_apply, timeShift_ofCoords, zero_add] at h1 h2
    rw [hslice_eq, hmatch x] at h1
    linarith
  have hhasDeriv : ∀ x ∈ closure Ω, ∀ t ∈ Icc (0 : ℝ) (T₁ + h),
      HasDerivAt (fun s ↦ u (ofCoords x s))
        (glueTime T₁ (parabolicTimeDeriv u₁) (parabolicTimeDeriv u₂) (ofCoords x t)) t :=
    fun x hx t ht ↦ by
      rcases lt_trichotomy t T₁ with hlt | rfl | hgt
      · have hd1 : HasDerivAt (fun s ↦ u₁ (ofCoords x s))
            (parabolicTimeDeriv u₁ (ofCoords x t)) t := by
          rw [parabolicTimeDeriv_apply, space_ofCoords, time_ofCoords]
          exact (hdiff₁ x hx t ⟨ht.1, hlt.le⟩).hasDerivAt
        rw [glueTime_of_le (by simpa using hlt.le)]
        refine hd1.congr_of_eventuallyEq ?_
        filter_upwards [Iio_mem_nhds hlt] with s hs
        exact glueTime_of_le (by simpa using hs.le)
      · rw [glueTime_of_le (by simp)]
        have hd1 : HasDerivAt (fun s ↦ u₁ (ofCoords x s))
            (parabolicTimeDeriv u₁ (ofCoords x t)) t := by
          rw [parabolicTimeDeriv_apply, space_ofCoords, time_ofCoords]
          exact (hdiff₁ x hx t ⟨hT₁.le, le_rfl⟩).hasDerivAt
        have h_left : HasDerivWithinAt (fun s ↦ u (ofCoords x s))
            (parabolicTimeDeriv u₁ (ofCoords x t)) (Iic t) t :=
          hd1.hasDerivWithinAt.congr (fun s hs ↦ glueTime_of_le (by simpa using hs))
            (glueTime_of_le (by simp))
        have hd2_raw : HasDerivAt (fun r ↦ u₂ (ofCoords x r))
            (parabolicTimeDeriv u₂ (ofCoords x 0)) 0 := by
          rw [parabolicTimeDeriv_apply, space_ofCoords, time_ofCoords]
          exact (hdiff₂ x hx 0 ⟨le_rfl, hh.le⟩).hasDerivAt
        have hd2_raw' : HasDerivAt (fun r ↦ u₂ (ofCoords x r))
            (parabolicTimeDeriv u₂ (ofCoords x 0)) (t - t) := by
          simpa only [sub_self] using hd2_raw
        have hsub0 : HasDerivAt (fun s ↦ s - t) 1 t := by
          simpa only [id_eq] using (hasDerivAt_id t).sub_const t
        have hd2 : HasDerivAt (fun s ↦ u₂ (ofCoords x (s - t)))
            (parabolicTimeDeriv u₁ (ofCoords x t)) t := by
          have hcomp := HasDerivAt.comp (h := fun s ↦ s - t) t hd2_raw' hsub0
          simpa only [Function.comp_def, mul_one, hdt_match x hx] using hcomp
        have h_right : HasDerivWithinAt (fun s ↦ u (ofCoords x s))
            (parabolicTimeDeriv u₁ (ofCoords x t)) (Ici t) t := by
          refine hd2.hasDerivWithinAt.congr (fun s hs ↦ ?_) ?_
          · rcases lt_or_eq_of_le hs with hgt | rfl
            · dsimp only [u]
              rw [glueTime_of_gt (by rw [time_ofCoords]; exact hgt), timeShift_ofCoords,
                sub_eq_add_neg]
            · dsimp only [u]
              rw [glueTime_of_le (by rw [time_ofCoords]), sub_self, hmatch x]
          · dsimp only [u]
            rw [glueTime_of_le (by rw [time_ofCoords]), sub_self, hmatch x]
        rw [← hasDerivWithinAt_univ, ← Iic_union_Ici (a := t)]
        exact h_left.union h_right
      · have hd2_raw : HasDerivAt (fun r ↦ u₂ (ofCoords x r))
            (parabolicTimeDeriv u₂ (ofCoords x (t - T₁))) (t - T₁) := by
          rw [parabolicTimeDeriv_apply, space_ofCoords, time_ofCoords]
          exact (hdiff₂ x hx (t - T₁) ⟨by linarith, by linarith [ht.2]⟩).hasDerivAt
        have hd2 : HasDerivAt (fun s ↦ u₂ (ofCoords x (s - T₁)))
            (parabolicTimeDeriv u₂ (ofCoords x (t - T₁))) t := by
          have hcomp := hd2_raw.comp t ((hasDerivAt_id t).sub_const T₁)
          simpa [Function.comp_def, mul_one] using hcomp
        rw [glueTime_of_gt (by simpa using hgt), timeShift_ofCoords, ← sub_eq_add_neg]
        refine hd2.congr_of_eventuallyEq ?_
        filter_upwards [Ioi_mem_nhds hgt] with s hs
        dsimp only [u]
        rw [glueTime_of_gt (by rw [time_ofCoords]; exact hs), timeShift_ofCoords, sub_eq_add_neg]
  have hdt_eq : EqOn (parabolicTimeDeriv u)
      (glueTime T₁ (parabolicTimeDeriv u₁) (parabolicTimeDeriv u₂))
      (closure (parabolicCylinder Ω (T₁ + h))) := fun p hp ↦ by
    obtain ⟨hx, ht⟩ := (mem_closure_parabolicCylinder_iff hsum_pos).mp hp
    rw [parabolicTimeDeriv_apply]
    have h1 := (hhasDeriv p.space hx p.time ht).deriv
    rwa [ofCoords_space_time] at h1
  have hgrad_eq : ∀ i : Fin n, EqOn (fun p ↦ parabolicSpatialGrad u p i)
      (glueTime T₁ (fun p ↦ parabolicSpatialGrad u₁ p i)
        (fun p ↦ parabolicSpatialGrad u₂ p i))
      (closure (parabolicCylinder Ω (T₁ + h))) := fun i p _ ↦ by
    dsimp only
    rw [parabolicSpatialGrad_apply]
    rcases le_or_gt p.time T₁ with hle | hgt
    · rw [glueTime_of_le hle, parabolicSpatialGrad_apply, glueTime_slice_le u₁ u₂ hle]
    · rw [glueTime_of_gt hgt, parabolicSpatialGrad_apply, space_timeShift, time_timeShift,
        glueTime_slice_gt u₁ u₂ hgt, sub_eq_add_neg]
  have hsec_eq : ∀ i j : Fin n, EqOn (parabolicSpatialSecondPartial i j u)
      (glueTime T₁ (parabolicSpatialSecondPartial i j u₁)
        (parabolicSpatialSecondPartial i j u₂))
      (closure (parabolicCylinder Ω (T₁ + h))) := fun i j p _ ↦ by
    rw [parabolicSpatialSecondPartial_apply]
    rcases le_or_gt p.time T₁ with hle | hgt
    · rw [glueTime_of_le hle, parabolicSpatialSecondPartial_apply, glueTime_slice_le u₁ u₂ hle]
    · rw [glueTime_of_gt hgt, parabolicSpatialSecondPartial_apply, space_timeShift,
        time_timeShift, glueTime_slice_gt u₁ u₂ hgt, sub_eq_add_neg]
  have hholder_congr : ∀ {f₁ f₂ : ParabolicSpaceTime (EuclideanSpace ℝ (Fin n)) → ℝ},
      EqOn f₁ f₂ (closure (parabolicCylinder Ω (T₁ + h))) →
      parabolicHolderENorm (α : ℝ) Ω (T₁ + h) f₁ =
        parabolicHolderENorm (α : ℝ) Ω (T₁ + h) f₂ := fun hEq ↦ by
    rw [parabolicHolderENorm_apply, parabolicHolderENorm_apply]
    congr 1
    · refine iSup_congr fun p ↦ iSup_congr fun hp ↦ by rw [hEq hp]
    · refine iSup_congr fun p ↦ iSup_congr fun hp ↦ iSup_congr fun q ↦ iSup_congr fun hq ↦ by
        rw [hEq hp, hEq hq.1]
  have hgrad_match : ∀ i x, parabolicSpatialGrad u₁ (ofCoords x T₁) i =
      parabolicSpatialGrad u₂ (ofCoords x 0) i := fun i x ↦ by
    simp only [parabolicSpatialGrad_apply, space_ofCoords, time_ofCoords, hslice_eq]
  have hsec_match : ∀ i j x, parabolicSpatialSecondPartial i j u₁ (ofCoords x T₁) =
      parabolicSpatialSecondPartial i j u₂ (ofCoords x 0) := fun i j x ↦ by
    simp only [parabolicSpatialSecondPartial_apply, space_ofCoords, time_ofCoords, hslice_eq]
  have henorm : parabolicC21HolderENorm (α : ℝ) Ω (T₁ + h) u ≤
      parabolicC21HolderENorm (α : ℝ) Ω T₁ u₁ + parabolicC21HolderENorm (α : ℝ) Ω h u₂ := by
    rw [parabolicC21HolderENorm_apply, parabolicC21HolderENorm_apply,
      parabolicC21HolderENorm_apply]
    have hv := parabolicHolderENorm_glueTime_le hα₀.le hT₁ hh (Ω := Ω) (fun x _ ↦ hmatch x)
    have hg : ∑ i : Fin n, (parabolicHolderENorm (α : ℝ) Ω (T₁ + h)
            (fun p ↦ parabolicSpatialGrad u p i) +
          parabolicGradTimeENorm (α : ℝ) Ω (T₁ + h) i u) ≤
        (∑ i : Fin n, (parabolicHolderENorm (α : ℝ) Ω T₁ (fun p ↦ parabolicSpatialGrad u₁ p i) +
          parabolicGradTimeENorm (α : ℝ) Ω T₁ i u₁)) +
        ∑ i : Fin n, (parabolicHolderENorm (α : ℝ) Ω h (fun p ↦ parabolicSpatialGrad u₂ p i) +
          parabolicGradTimeENorm (α : ℝ) Ω h i u₂) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      rw [hholder_congr (hgrad_eq i)]
      have h1 := parabolicHolderENorm_glueTime_le hα₀.le hT₁ hh (Ω := Ω)
        (g₁ := fun p ↦ parabolicSpatialGrad u₁ p i) (g₂ := fun p ↦ parabolicSpatialGrad u₂ p i)
        (fun x _ ↦ hgrad_match i x)
      have h2 := parabolicGradTimeENorm_glueTime_le hα₀ hT₁ hh (Ω := Ω) i hmatch
      calc _ ≤ _ := add_le_add h1 h2
        _ = _ := by ac_rfl
    have hs : ∑ i : Fin n, ∑ j : Fin n,
          parabolicHolderENorm (α : ℝ) Ω (T₁ + h) (parabolicSpatialSecondPartial i j u) ≤
        (∑ i : Fin n, ∑ j : Fin n,
          parabolicHolderENorm (α : ℝ) Ω T₁ (parabolicSpatialSecondPartial i j u₁)) +
        ∑ i : Fin n, ∑ j : Fin n,
          parabolicHolderENorm (α : ℝ) Ω h (parabolicSpatialSecondPartial i j u₂) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun j _ ↦ ?_
      rw [hholder_congr (hsec_eq i j)]
      exact parabolicHolderENorm_glueTime_le hα₀.le hT₁ hh (fun x _ ↦ hsec_match i j x)
    have hdt : parabolicHolderENorm (α : ℝ) Ω (T₁ + h) (parabolicTimeDeriv u) ≤
        parabolicHolderENorm (α : ℝ) Ω T₁ (parabolicTimeDeriv u₁) +
          parabolicHolderENorm (α : ℝ) Ω h (parabolicTimeDeriv u₂) := by
      rw [hholder_congr hdt_eq]
      exact parabolicHolderENorm_glueTime_le hα₀.le hT₁ hh hdt_match
    calc _ ≤ _ := add_le_add (add_le_add (add_le_add hv hg) hs) hdt
      _ = _ := by ac_rfl
  have hreg : MemParabolicC21Holder (α : ℝ) Ω (T₁ + h) u := by
    refine memParabolicC21Holder_iff.mpr ⟨hα₀, hα₁, hsum_pos,
      fun t ht ↦ ?_, fun x hx t ht ↦ (hhasDeriv x hx t ⟨ht.1.le, ht.2⟩).differentiableAt,
      continuousOn_glueTime hT₁ hh hcont₁ hcont₂ (fun x _ ↦ hmatch x),
      fun i ↦ (continuousOn_glueTime hT₁ hh (hgcont₁ i) (hgcont₂ i)
        (fun x _ ↦ hgrad_match i x)).congr (hgrad_eq i),
      fun i j ↦ (continuousOn_glueTime hT₁ hh (hscont₁ i j) (hscont₂ i j)
        (fun x _ ↦ hsec_match i j x)).congr (hsec_eq i j),
      (continuousOn_glueTime hT₁ hh htcont₁ htcont₂ hdt_match).congr hdt_eq,
      henorm.trans_lt (ENNReal.add_lt_top.mpr ⟨hlt₁, hlt₂⟩)⟩
    rcases le_or_gt t T₁ with hle | hgt
    · rw [glueTime_slice_le u₁ u₂ hle]; exact hc2₁ t ⟨ht.1, hle⟩
    · rw [glueTime_slice_gt u₁ u₂ hgt]; exact hc2₂ (t - T₁) ⟨by linarith, by linarith [ht.2]⟩
  refine ⟨⟨hreg, fun x hx t ht ↦ (hhasDeriv x hx t ht).differentiableAt,
    fun x hx t ht ↦ ?_, fun x hx t ht ↦ ?_, fun x ↦ ?_⟩, ?_⟩
  · have hp : ofCoords x t ∈ closure (parabolicCylinder Ω (T₁ + h)) :=
      (mem_closure_parabolicCylinder_iff hsum_pos).mpr ⟨by simpa using hx, by simpa using ht⟩
    rw [parabolicNeumannOp_apply, hdt_eq hp, parabolicSpatialGrad_apply, space_ofCoords,
      time_ofCoords]
    rcases le_or_gt t T₁ with hle | hgt
    · dsimp only [u]
      rw [glueTime_of_le (by rw [time_ofCoords]; exact hle),
        glueTime_of_le (by rw [time_ofCoords]; exact hle), glueTime_slice_le u₁ u₂ hle]
      simpa [parabolicNeumannOp_apply, parabolicSpatialGrad_apply] using hpde₁ x hx t ⟨ht.1, hle⟩
    · dsimp only [u]
      rw [glueTime_of_gt (by rw [time_ofCoords]; exact hgt),
        glueTime_of_gt (by rw [time_ofCoords]; exact hgt),
        glueTime_slice_gt u₁ u₂ hgt, timeShift_ofCoords, ← sub_eq_add_neg]
      have h2 := hpde₂ x hx (t - T₁) ⟨by linarith, by linarith [ht.2]⟩
      simp only [parabolicNeumannOp_apply, parabolicSpatialGrad_apply, space_ofCoords,
        time_ofCoords, Function.comp_apply, timeShift_ofCoords, sub_add_cancel] at h2
      exact h2
  · rcases le_or_gt t T₁ with hle | hgt
    · rw [glueTime_slice_le u₁ u₂ hle]; exact hneum₁ x hx t ⟨ht.1, hle⟩
    · rw [glueTime_slice_gt u₁ u₂ hgt]
      exact hneum₂ x hx (t - T₁) ⟨by linarith, by linarith [ht.2]⟩
  · dsimp only [u]
    rw [glueTime_of_le (by rw [time_ofCoords]; exact hT₁.le)]
    exact hinit₁ x
  · rw [parabolicC21HolderNorm_apply, parabolicC21HolderNorm_apply, parabolicC21HolderNorm_apply,
      ← ENNReal.toReal_add hlt₁.ne hlt₂.ne]
    exact ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hlt₁.ne, hlt₂.ne⟩) henorm

end TimeGluing

/-! ### Section 2: Single-Slab Solver and Finite-Step Induction -/

section SingleSlabAndInduction

variable {n : ℕ}

private lemma laplacian_fun_add {f g : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g) (x : EuclideanSpace ℝ (Fin n)) :
    Δ (fun y ↦ f y + g y) x = Δ f x + Δ g x := by
  have hf' : ContDiff ℝ ((1 : ℕ) + 1) f := by
    rwa [show ((1 : ℕ) + 1 : WithTop ℕ∞) = 2 by norm_num]
  have hg' : ContDiff ℝ ((1 : ℕ) + 1) g := by
    rwa [show ((1 : ℕ) + 1 : WithTop ℕ∞) = 2 by norm_num]
  rw [← fderivDivergence_gradient_eq_laplacian (hf.add hg) x,
    ← fderivDivergence_gradient_eq_laplacian hf x,
    ← fderivDivergence_gradient_eq_laplacian hg x,
    fderivDivergence_apply, fderivDivergence_apply, fderivDivergence_apply,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hfun : (fun y ↦ gradient (fun z ↦ f z + g z) y j) =
      fun y ↦ gradient f y j + gradient g y j := by
    funext y
    rw [gradient_apply_eq_fderiv, gradient_apply_eq_fderiv, gradient_apply_eq_fderiv,
      fderiv_fun_add (hf.differentiable (by norm_num) y) (hg.differentiable (by norm_num) y),
      _root_.add_apply]
  have hd_f : DifferentiableAt ℝ (fun y ↦ gradient f y j) x :=
    (EuclideanSpace.proj (𝕜 := ℝ) j).differentiableAt.comp x
      ((contDiff_gradient hf').differentiable one_ne_zero x)
  have hd_g : DifferentiableAt ℝ (fun y ↦ gradient g y j) x :=
    (EuclideanSpace.proj (𝕜 := ℝ) j).differentiableAt.comp x
      ((contDiff_gradient hg').differentiable one_ne_zero x)
  rw [hfun, fderiv_fun_add hd_f hd_g, _root_.add_apply]

private lemma gradient_fun_add {f g : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    gradient (fun y ↦ f y + g y) x = gradient f x + gradient g x := by
  ext i
  rw [PiLp.add_apply, gradient_apply_eq_fderiv, gradient_apply_eq_fderiv,
    gradient_apply_eq_fderiv, fderiv_fun_add hf hg, _root_.add_apply]

private lemma abs_traceL_le {A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ} :
    |traceL A| ≤ (n : ℝ) * ‖A‖ := by
  rw [traceL_apply, ← Real.norm_eq_abs]
  refine (norm_sum_le _ _).trans ?_
  calc ∑ i, ‖A (stdOrthonormalBasis ℝ (EuclideanSpace ℝ (Fin n)) i)
          (stdOrthonormalBasis ℝ (EuclideanSpace ℝ (Fin n)) i)‖
      ≤ ∑ _i : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin n))), ‖A‖ :=
        Finset.sum_le_sum fun i _ ↦ by
          have h1 := (A (stdOrthonormalBasis ℝ (EuclideanSpace ℝ (Fin n)) i)).le_opNorm
            (stdOrthonormalBasis ℝ (EuclideanSpace ℝ (Fin n)) i)
          have h2 := A.le_opNorm (stdOrthonormalBasis ℝ (EuclideanSpace ℝ (Fin n)) i)
          have hnrm : ‖stdOrthonormalBasis ℝ (EuclideanSpace ℝ (Fin n)) i‖ = 1 :=
            (stdOrthonormalBasis ℝ (EuclideanSpace ℝ (Fin n))).norm_eq_one i
          rw [hnrm, mul_one] at h1 h2
          exact h1.trans h2
    _ = (n : ℝ) * ‖A‖ := by simp

private lemma exists_single_slab_strong_sol {α : ℝ≥0} (hα₀ : 0 < α) (hα₁ : α < 1)
    {T : ℝ} {D : GaussGreenBundle n}
    {b : ParabolicSpaceTime (EuclideanSpace ℝ (Fin n)) → EuclideanSpace ℝ (Fin n)}
    {c : ParabolicSpaceTime (EuclideanSpace ℝ (Fin n)) → ℝ}
    (hbc : IsHolderRegularParabolicCoeffs (α : ℝ) D.interiorSet T b c)
    {τ₀ C_sol : ℝ} (hCsol_nn : 0 ≤ C_sol)
    (hsolve : ∀ (τ : ℝ≥0) (hτ : (0 : ℝ) < τ), (τ : ℝ) ≤ τ₀ →
      ∀ (b_cyl : HolderSpace α (closure (parabolicCylinder D.interiorSet (τ : ℝ)))
            (EuclideanSpace ℝ (Fin n)))
        (c_cyl : CylHolder α D.interiorSet (τ : ℝ)),
        ‖b_cyl‖ ≤ max (∑ i : Fin n, parabolicHolderNorm (α : ℝ) D.interiorSet T (fun p ↦ b p i))
          (parabolicHolderNorm (α : ℝ) D.interiorSet T c) →
        ‖c_cyl‖ ≤ max (∑ i : Fin n, parabolicHolderNorm (α : ℝ) D.interiorSet T (fun p ↦ b p i))
          (parabolicHolderNorm (α : ℝ) D.interiorSet T c) →
        ∀ f : CylHolder α D.interiorSet (τ : ℝ),
          ∃ u : ParabolicC2HolderSpace α (EuclideanSpace ℝ (Fin n)) ℝ hτ,
            (∀ p : closure (parabolicCylinder D.interiorSet (τ : ℝ)),
              timeDerivL u (cylToSlab hτ p) -
                Δ (fun y ↦ u (slabMk y (slabTime (cylToSlab hτ p)))) p.1.space +
                ⟪b_cyl p, gradient (fun y ↦ u (slabMk y (slabTime (cylToSlab hτ p))))
                  p.1.space⟫_ℝ +
                c_cyl p * u (cylToSlab hτ p) = f p) ∧
            (∀ x : EuclideanSpace ℝ (Fin n),
              u (slabMk x ⟨0, left_mem_Icc.mpr hτ.le⟩) = 0) ∧
            (∀ x ∈ D.boundarySet, ∀ t : Icc (0 : ℝ) (τ : ℝ),
              ⟪gradient (fun y ↦ u (slabMk y t)) x, D.outwardNormal x⟫_ℝ = 0) ∧
            ‖u‖ ≤ C_sol * ‖f‖) :
    ∃ C_step : ℝ, 1 ≤ C_step ∧
      ∀ {t₀ h : ℝ}, 0 ≤ t₀ → 0 < h → h ≤ τ₀ → t₀ + h ≤ T →
        ∀ {f : ParabolicSpaceTime (EuclideanSpace ℝ (Fin n)) → ℝ}
          {u₀ : EuclideanSpace ℝ (Fin n) → ℝ},
        MemParabolicHolder (α : ℝ) D.interiorSet T f →
        MemSpatialC2Holder (α : ℝ) D.interiorSet u₀ →
        (∀ x ∈ D.boundarySet, ⟪gradient u₀ x, D.outwardNormal x⟫_ℝ = 0) →
        ∃ u : ParabolicSpaceTime (EuclideanSpace ℝ (Fin n)) → ℝ,
          IsStrongParabolicNeumannSol D α h (b ∘ timeShift t₀) (c ∘ timeShift t₀)
            (f ∘ timeShift t₀) u₀ u ∧
            parabolicC21HolderNorm (α : ℝ) D.interiorSet h u ≤
              C_step * (spatialC2HolderNorm (α : ℝ) D.interiorSet u₀ +
                parabolicHolderNorm (α : ℝ) D.interiorSet T f) ∧
            ∀ M₀ : ℝ,
              (∀ x : EuclideanSpace ℝ (Fin n),
                |u₀ x| ≤ M₀ ∧ ‖gradient u₀ x‖ ≤ M₀ ∧ |Δ u₀ x| ≤ M₀) →
              ∀ t ∈ Icc (0 : ℝ) h, ∀ x : EuclideanSpace ℝ (Fin n),
                |u (ofCoords x t)| ≤ M₀ + C_step * (spatialC2HolderNorm (α : ℝ) D.interiorSet u₀ +
                  parabolicHolderNorm (α : ℝ) D.interiorSet T f) ∧
                ‖gradient (fun y ↦ u (ofCoords y t)) x‖ ≤
                  M₀ + C_step * (spatialC2HolderNorm (α : ℝ) D.interiorSet u₀ +
                    parabolicHolderNorm (α : ℝ) D.interiorSet T f) ∧
                |Δ (fun y ↦ u (ofCoords y t)) x| ≤
                  M₀ + C_step * (spatialC2HolderNorm (α : ℝ) D.interiorSet u₀ +
                    parabolicHolderNorm (α : ℝ) D.interiorSet T f) := by
  set Ω := D.interiorSet
  set M_bc : ℝ := max (∑ i : Fin n, parabolicHolderNorm (α : ℝ) Ω T (fun p ↦ b p i))
    (parabolicHolderNorm (α : ℝ) Ω T c)
  have hc_nn : 0 ≤ parabolicHolderNorm (α : ℝ) Ω T c := by
    rw [parabolicHolderNorm_apply]; exact ENNReal.toReal_nonneg
  have hM_bc : 0 ≤ M_bc := hc_nn.trans (le_max_right _ _)
  set C_ext : ℝ := 25 + 25 * (n : ℝ) + (n : ℝ) ^ 2
  have hCext_nn : 0 ≤ C_ext := by positivity
  set C_step : ℝ := 1 + C_ext * C_sol * (1 + (n : ℝ) + 2 * M_bc)
  have hCstep_ge : 1 ≤ C_step := by
    have : 0 ≤ C_ext * C_sol * (1 + (n : ℝ) + 2 * M_bc) := by positivity
    linarith
  refine ⟨C_step, hCstep_ge,
    fun {t₀ h} ht₀ hh hh_le ht₀h {f u₀} hf hu₀ hcompat ↦ ?_⟩
  set h_nn : ℝ≥0 := ⟨h, hh.le⟩
  have hh_nn : (0 : ℝ) < (h_nn : ℝ) := hh
  have ht₀h_nn : t₀ + (h_nn : ℝ) ≤ T := ht₀h
  have hb_cyl : ‖shiftDriftCylHolder (isHolderRegularParabolicCoeffs_iff.mp hbc).1 ht₀ hh_nn
      ht₀h_nn‖ ≤ M_bc :=
    (norm_shiftDriftCylHolder_le _ ht₀ hh_nn ht₀h_nn).trans (le_max_left _ _)
  have hc_cyl : ‖shiftCylHolder (isHolderRegularParabolicCoeffs_iff.mp hbc).2 ht₀ hh_nn
      ht₀h_nn‖ ≤ M_bc :=
    (norm_shiftCylHolder_le _ ht₀ hh_nn ht₀h_nn).trans (le_max_right _ _)
  set F_res := residualForcingCylHolder hbc hf hu₀ ht₀ hh_nn ht₀h_nn
  obtain ⟨v, hv_pde, hv_init, hv_neum, hv_norm⟩ :=
    hsolve h_nn hh_nn hh_le
      (shiftDriftCylHolder (isHolderRegularParabolicCoeffs_iff.mp hbc).1 ht₀ hh_nn ht₀h_nn)
      (shiftCylHolder (isHolderRegularParabolicCoeffs_iff.mp hbc).2 ht₀ hh_nn ht₀h_nn)
      hb_cyl hc_cyl F_res
  set w : ParabolicSpaceTime (EuclideanSpace ℝ (Fin n)) → ℝ := extrapolateSlab hh_nn v
  set u : ParabolicSpaceTime (EuclideanSpace ℝ (Fin n)) → ℝ := fun p ↦ u₀ p.space + w p
  have hw_c21 := memParabolicC21Holder_extrapolateSlab hα₀ hα₁ hh_nn (Ω := Ω) v
  have hw_diff : ∀ x ∈ closure Ω, ∀ t ∈ Icc (0 : ℝ) h,
      DifferentiableAt ℝ (fun s ↦ w (ofCoords x s)) t :=
    fun x _ t ht ↦ (hasDerivAt_extrapolateSlab hh_nn v x ht).differentiableAt
  have hu_c21 := memParabolicC21Holder_static_add hu₀ hw_c21.1 hw_diff
  have hu₀_c2 : ContDiff ℝ 2 u₀ := (memSpatialC2Holder_iff.mp hu₀).2.2.1
  have hu_diff : ∀ x ∈ closure Ω, ∀ t ∈ Icc (0 : ℝ) h,
      DifferentiableAt ℝ (fun s ↦ u (ofCoords x s)) t := fun x hx t ht ↦ by
    have hfun : (fun s ↦ u (ofCoords x s)) = fun s ↦ u₀ x + w (ofCoords x s) := by
      funext s; simp [u]
    rw [hfun]
    exact (differentiableAt_const _).add (hw_diff x hx t ht)
  have hu_pde : ∀ x ∈ closure Ω, ∀ t ∈ Icc (0 : ℝ) h,
      parabolicNeumannOp (b ∘ timeShift t₀) (c ∘ timeShift t₀) u (ofCoords x t) =
        (f ∘ timeShift t₀) (ofCoords x t) := fun x hx t ht ↦ by
    have ht_nn : t ∈ Icc (0 : ℝ) (h_nn : ℝ) := ht
    set p_cyl : closure (parabolicCylinder Ω (h_nn : ℝ)) :=
      ⟨ofCoords x t,
        (mem_closure_parabolicCylinder_iff hh_nn).mpr ⟨by simpa using hx, by simpa using ht_nn⟩⟩
    have hmk : cylToSlab hh_nn p_cyl = slabMk x ⟨t, ht_nn⟩ :=
      Subtype.ext (ParabolicSpaceTime.ext (by rw [space_slabMk, coe_cylToSlab]; simp [p_cyl])
        (by rw [time_slabMk, coe_cylToSlab]; simp [p_cyl]))
    have hpde_pt := hv_pde p_cyl
    rw [hmk, slabTime_slabMk, shiftDriftCylHolder_apply, shiftCylHolder_apply,
      residualForcingCylHolder_apply] at hpde_pt
    have hslice_w : (fun y ↦ w (ofCoords y t)) = fun y ↦ v (slabMk y ⟨t, ht_nn⟩) :=
      extrapolateSlab_slice_eq hh_nn v ht_nn
    have hslice_u : (fun y ↦ u (ofCoords y t)) = fun y ↦ u₀ y + v (slabMk y ⟨t, ht_nn⟩) := by
      funext y; simp [u, w, extrapolateSlab_of_mem_Icc hh_nn v y ht_nn]
    have hv_c2 : ContDiff ℝ 2 (fun y ↦ v (slabMk y ⟨t, ht_nn⟩)) := by
      rw [← hslice_w]; exact contDiff_two_extrapolateSlab_slice hh_nn v ht_nn
    have hdt_u : parabolicTimeDeriv u (ofCoords x t) = timeDerivL v (slabMk x ⟨t, ht_nn⟩) := by
      rw [parabolicTimeDeriv_apply, space_ofCoords, time_ofCoords]
      have hfun : (fun s ↦ u (ofCoords x s)) = fun s ↦ u₀ x + w (ofCoords x s) := by
        funext s; simp [u]
      rw [hfun]
      have hd := ((hasDerivAt_const t (u₀ x)).fun_add
        (hasDerivAt_extrapolateSlab hh_nn v x ht_nn)).deriv
      simpa only [zero_add] using hd
    have hgrad_u : parabolicSpatialGrad u (ofCoords x t) =
        gradient u₀ x + gradient (fun y ↦ v (slabMk y ⟨t, ht_nn⟩)) x := by
      rw [parabolicSpatialGrad_apply, space_ofCoords, time_ofCoords, hslice_u]
      exact gradient_fun_add (hu₀_c2.differentiable (by norm_num) x)
        (hv_c2.differentiable (by norm_num) x)
    have hlap_u : Δ (fun y ↦ u (ofCoords y t)) x =
        Δ u₀ x + Δ (fun y ↦ v (slabMk y ⟨t, ht_nn⟩)) x := by
      rw [hslice_u]
      exact laplacian_fun_add hu₀_c2 hv_c2 x
    rw [parabolicNeumannOp_apply, hdt_u, hgrad_u, space_ofCoords, time_ofCoords, hlap_u,
      inner_add_right]
    simp only [u, w, space_ofCoords, extrapolateSlab_of_mem_Icc hh_nn v x ht_nn,
      Function.comp_apply]
    have hcoe : (p_cyl : ParabolicSpaceTime (EuclideanSpace ℝ (Fin n))) = ofCoords x t := rfl
    rw [hcoe, space_ofCoords] at hpde_pt
    linarith
  have hu_neum : ∀ x ∈ D.boundarySet, ∀ t ∈ Icc (0 : ℝ) h,
      ⟪gradient (fun y ↦ u (ofCoords y t)) x, D.outwardNormal x⟫_ℝ = 0 := fun x hx t ht ↦ by
    have ht_nn : t ∈ Icc (0 : ℝ) (h_nn : ℝ) := ht
    have hslice_w : (fun y ↦ w (ofCoords y t)) = fun y ↦ v (slabMk y ⟨t, ht_nn⟩) :=
      extrapolateSlab_slice_eq hh_nn v ht_nn
    have hslice_u : (fun y ↦ u (ofCoords y t)) = fun y ↦ u₀ y + v (slabMk y ⟨t, ht_nn⟩) := by
      funext y; simp [u, w, extrapolateSlab_of_mem_Icc hh_nn v y ht_nn]
    have hv_c2 : ContDiff ℝ 2 (fun y ↦ v (slabMk y ⟨t, ht_nn⟩)) := by
      rw [← hslice_w]; exact contDiff_two_extrapolateSlab_slice hh_nn v ht_nn
    rw [hslice_u, gradient_fun_add (hu₀_c2.differentiable (by norm_num) x)
      (hv_c2.differentiable (by norm_num) x), inner_add_left, hcompat x hx,
      hv_neum x hx ⟨t, ht_nn⟩, add_zero]
  have hu_init : ∀ x : EuclideanSpace ℝ (Fin n), u (ofCoords x 0) = u₀ x := fun x ↦ by
    simp only [u, w, space_ofCoords,
      extrapolateSlab_of_mem_Icc hh_nn v x (left_mem_Icc.mpr hh_nn.le), hv_init x, add_zero]
  have hF_bound : ‖F_res‖ ≤ parabolicHolderNorm (α : ℝ) Ω T f +
      ((n : ℝ) + 2 * M_bc) * spatialC2HolderNorm (α : ℝ) Ω u₀ :=
    norm_residualForcingCylHolder_le hbc hM_bc (le_max_left _ _) (le_max_right _ _) hf hu₀ ht₀
      hh_nn ht₀h_nn
  have hu₀_nn : 0 ≤ spatialC2HolderNorm (α : ℝ) Ω u₀ := by
    rw [spatialC2HolderNorm_apply]; exact ENNReal.toReal_nonneg
  have hf_nn : 0 ≤ parabolicHolderNorm (α : ℝ) Ω T f := by
    rw [parabolicHolderNorm_apply]; exact ENNReal.toReal_nonneg
  have hF_le : ‖F_res‖ ≤ (1 + (n : ℝ) + 2 * M_bc) *
      (spatialC2HolderNorm (α : ℝ) Ω u₀ + parabolicHolderNorm (α : ℝ) Ω T f) := by
    have h1 : 0 ≤ ((n : ℝ) + 2 * M_bc) * parabolicHolderNorm (α : ℝ) Ω T f := by positivity
    linarith
  have hv_est : C_ext * ‖v‖ ≤
      C_step * (spatialC2HolderNorm (α : ℝ) Ω u₀ + parabolicHolderNorm (α : ℝ) Ω T f) := by
    have h1 : C_ext * ‖v‖ ≤ C_ext * C_sol * (1 + (n : ℝ) + 2 * M_bc) *
        (spatialC2HolderNorm (α : ℝ) Ω u₀ + parabolicHolderNorm (α : ℝ) Ω T f) := by
      calc C_ext * ‖v‖
          ≤ C_ext * (C_sol * ‖F_res‖) := mul_le_mul_of_nonneg_left hv_norm hCext_nn
        _ = (C_ext * C_sol) * ‖F_res‖ := by ring
        _ ≤ (C_ext * C_sol) * ((1 + (n : ℝ) + 2 * M_bc) *
              (spatialC2HolderNorm (α : ℝ) Ω u₀ + parabolicHolderNorm (α : ℝ) Ω T f)) :=
            mul_le_mul_of_nonneg_left hF_le (mul_nonneg hCext_nn hCsol_nn)
        _ = C_ext * C_sol * (1 + (n : ℝ) + 2 * M_bc) *
              (spatialC2HolderNorm (α : ℝ) Ω u₀ + parabolicHolderNorm (α : ℝ) Ω T f) := by ring
    have h2 : 0 ≤ spatialC2HolderNorm (α : ℝ) Ω u₀ + parabolicHolderNorm (α : ℝ) Ω T f :=
      add_nonneg hu₀_nn hf_nn
    have h3 : C_ext * C_sol * (1 + (n : ℝ) + 2 * M_bc) ≤ C_step := by
      simp only [C_step]; linarith
    exact h1.trans (mul_le_mul_of_nonneg_right h3 h2)
  have hnorm : parabolicC21HolderNorm (α : ℝ) Ω h u ≤
      C_step * (spatialC2HolderNorm (α : ℝ) Ω u₀ + parabolicHolderNorm (α : ℝ) Ω T f) := by
    have hw_le : parabolicC21HolderNorm (α : ℝ) Ω h w ≤
        C_ext * C_sol * (1 + (n : ℝ) + 2 * M_bc) *
          (spatialC2HolderNorm (α : ℝ) Ω u₀ + parabolicHolderNorm (α : ℝ) Ω T f) := by
      calc parabolicC21HolderNorm (α : ℝ) Ω h w
          ≤ C_ext * ‖v‖ := hw_c21.2
        _ ≤ C_ext * (C_sol * ‖F_res‖) := mul_le_mul_of_nonneg_left hv_norm hCext_nn
        _ = (C_ext * C_sol) * ‖F_res‖ := by ring
        _ ≤ (C_ext * C_sol) * ((1 + (n : ℝ) + 2 * M_bc) *
              (spatialC2HolderNorm (α : ℝ) Ω u₀ + parabolicHolderNorm (α : ℝ) Ω T f)) :=
            mul_le_mul_of_nonneg_left hF_le (mul_nonneg hCext_nn hCsol_nn)
        _ = C_ext * C_sol * (1 + (n : ℝ) + 2 * M_bc) *
              (spatialC2HolderNorm (α : ℝ) Ω u₀ + parabolicHolderNorm (α : ℝ) Ω T f) := by ring
    calc parabolicC21HolderNorm (α : ℝ) Ω h u
        ≤ spatialC2HolderNorm (α : ℝ) Ω u₀ + parabolicC21HolderNorm (α : ℝ) Ω h w := hu_c21.2
      _ ≤ (spatialC2HolderNorm (α : ℝ) Ω u₀ + parabolicHolderNorm (α : ℝ) Ω T f) +
            C_ext * C_sol * (1 + (n : ℝ) + 2 * M_bc) *
              (spatialC2HolderNorm (α : ℝ) Ω u₀ + parabolicHolderNorm (α : ℝ) Ω T f) := by
          linarith
      _ = C_step * (spatialC2HolderNorm (α : ℝ) Ω u₀ + parabolicHolderNorm (α : ℝ) Ω T f) := by
          simp only [C_step]; ring
  have hglob : ∀ M₀ : ℝ,
      (∀ x : EuclideanSpace ℝ (Fin n),
        |u₀ x| ≤ M₀ ∧ ‖gradient u₀ x‖ ≤ M₀ ∧ |Δ u₀ x| ≤ M₀) →
      ∀ t ∈ Icc (0 : ℝ) h, ∀ x : EuclideanSpace ℝ (Fin n),
        |u (ofCoords x t)| ≤ M₀ + C_step * (spatialC2HolderNorm (α : ℝ) Ω u₀ +
          parabolicHolderNorm (α : ℝ) Ω T f) ∧
        ‖gradient (fun y ↦ u (ofCoords y t)) x‖ ≤
          M₀ + C_step * (spatialC2HolderNorm (α : ℝ) Ω u₀ +
            parabolicHolderNorm (α : ℝ) Ω T f) ∧
        |Δ (fun y ↦ u (ofCoords y t)) x| ≤
          M₀ + C_step * (spatialC2HolderNorm (α : ℝ) Ω u₀ +
            parabolicHolderNorm (α : ℝ) Ω T f) := fun M₀ hM₀ t ht x ↦ by
    have ht_nn : t ∈ Icc (0 : ℝ) (h_nn : ℝ) := ht
    have hslice_w : (fun y ↦ w (ofCoords y t)) = fun y ↦ v (slabMk y ⟨t, ht_nn⟩) :=
      extrapolateSlab_slice_eq hh_nn v ht_nn
    have hslice_u : (fun y ↦ u (ofCoords y t)) = fun y ↦ u₀ y + v (slabMk y ⟨t, ht_nn⟩) := by
      funext y; simp [u, w, extrapolateSlab_of_mem_Icc hh_nn v y ht_nn]
    have hv_c2 : ContDiff ℝ 2 (fun y ↦ v (slabMk y ⟨t, ht_nn⟩)) := by
      rw [← hslice_w]; exact contDiff_two_extrapolateSlab_slice hh_nn v ht_nn
    have hv_nrm := ParabolicC2HolderSpace.norm_eq v
    have h1_le_Cext : 1 ≤ C_ext := by
      simp only [C_ext]; nlinarith [Nat.cast_nonneg (α := ℝ) n]
    have hn_le_Cext : (n : ℝ) ≤ C_ext := by
      simp only [C_ext]; nlinarith [Nat.cast_nonneg (α := ℝ) n]
    have hv_val : |v (slabMk x ⟨t, ht_nn⟩)| ≤ ‖v‖ := by
      have h1 : ‖valueL v (slabMk x ⟨t, ht_nn⟩)‖ ≤ ‖valueL v‖ :=
        (valueL v).norm_coe_le_norm (slabMk x ⟨t, ht_nn⟩)
      rw [valueL_apply, Real.norm_eq_abs] at h1
      linarith [norm_nonneg (spatialFDerivL v), norm_nonneg (spatialSecondFDerivL v),
        norm_nonneg (timeDerivL v)]
    have hv_grad : ‖gradient (fun y ↦ v (slabMk y ⟨t, ht_nn⟩)) x‖ ≤ ‖v‖ := by
      rw [norm_gradient_eq_norm_fderiv, (v.hasSpatialFDerivAt ⟨t, ht_nn⟩ x).fderiv]
      have h1 : ‖spatialFDerivL v (slabMk x ⟨t, ht_nn⟩)‖ ≤ ‖spatialFDerivL v‖ :=
        (spatialFDerivL v).norm_coe_le_norm (slabMk x ⟨t, ht_nn⟩)
      linarith [norm_nonneg (valueL v), norm_nonneg (spatialSecondFDerivL v),
        norm_nonneg (timeDerivL v)]
    have hv_lap : |Δ (fun y ↦ v (slabMk y ⟨t, ht_nn⟩)) x| ≤ (n : ℝ) * ‖v‖ := by
      rw [laplacian_eq_traceL, v.fderiv_fderiv_eq ⟨t, ht_nn⟩ x]
      have h1 : ‖spatialSecondFDerivL v (slabMk x ⟨t, ht_nn⟩)‖ ≤ ‖spatialSecondFDerivL v‖ :=
        (spatialSecondFDerivL v).norm_apply_le (slabMk x ⟨t, ht_nn⟩)
      have h2 : ‖spatialSecondFDerivL v‖ ≤ ‖v‖ := by
        linarith [norm_nonneg (valueL v), norm_nonneg (spatialFDerivL v),
          norm_nonneg (timeDerivL v)]
      exact abs_traceL_le.trans (mul_le_mul_of_nonneg_left (h1.trans h2) (Nat.cast_nonneg n))
    have hv_le1 : ‖v‖ ≤ C_ext * ‖v‖ := le_mul_of_one_le_left (norm_nonneg v) h1_le_Cext
    have hv_len : (n : ℝ) * ‖v‖ ≤ C_ext * ‖v‖ :=
      mul_le_mul_of_nonneg_right hn_le_Cext (norm_nonneg v)
    refine ⟨?_, ?_, ?_⟩
    · simp only [u, w, space_ofCoords, extrapolateSlab_of_mem_Icc hh_nn v x ht_nn]
      exact (abs_add_le _ _).trans (by linarith [(hM₀ x).1, hv_val, hv_le1, hv_est])
    · rw [hslice_u, gradient_fun_add (hu₀_c2.differentiable (by norm_num) x)
        (hv_c2.differentiable (by norm_num) x)]
      exact (norm_add_le _ _).trans (by linarith [(hM₀ x).2.1, hv_grad, hv_le1, hv_est])
    · rw [hslice_u, laplacian_fun_add hu₀_c2 hv_c2 x]
      exact (abs_add_le _ _).trans (by linarith [(hM₀ x).2.2, hv_lap, hv_len, hv_est])
  exact ⟨u, ⟨hu_c21.1, hu_diff, hu_pde, hu_neum, hu_init⟩, hnorm, hglob⟩

/-- Global-in-time parabolic Neumann Schauder existence, closed-cylinder PDE/Neumann/initial-data
identities, quantitative $C^{2+\alpha, 1+\alpha/2}$ estimate, and global $\mathbb{R}^n$ spatial
$C^2_b(\mathbb{R}^n)$ slice bounds from any uniform short-time zero-initial-data solver. -/
theorem parabolic_neumann_schauder_of_short_time_solver {α : ℝ≥0} (hα₀ : 0 < α) (hα₁ : α < 1)
    {T : ℝ} (hT : 0 < T) {D : GaussGreenBundle n}
    {b : ParabolicSpaceTime (EuclideanSpace ℝ (Fin n)) → EuclideanSpace ℝ (Fin n)}
    {c : ParabolicSpaceTime (EuclideanSpace ℝ (Fin n)) → ℝ}
    (hbc : IsHolderRegularParabolicCoeffs (α : ℝ) D.interiorSet T b c)
    {τ₀ C_sol : ℝ} (hτ₀_pos : 0 < τ₀) (hCsol_nn : 0 ≤ C_sol)
    (hsolve : ∀ (τ : ℝ≥0) (hτ : (0 : ℝ) < τ), (τ : ℝ) ≤ τ₀ →
      ∀ (b_cyl : HolderSpace α (closure (parabolicCylinder D.interiorSet (τ : ℝ)))
            (EuclideanSpace ℝ (Fin n)))
        (c_cyl : CylHolder α D.interiorSet (τ : ℝ)),
        ‖b_cyl‖ ≤ max (∑ i : Fin n, parabolicHolderNorm (α : ℝ) D.interiorSet T (fun p ↦ b p i))
          (parabolicHolderNorm (α : ℝ) D.interiorSet T c) →
        ‖c_cyl‖ ≤ max (∑ i : Fin n, parabolicHolderNorm (α : ℝ) D.interiorSet T (fun p ↦ b p i))
          (parabolicHolderNorm (α : ℝ) D.interiorSet T c) →
        ∀ f : CylHolder α D.interiorSet (τ : ℝ),
          ∃ u : ParabolicC2HolderSpace α (EuclideanSpace ℝ (Fin n)) ℝ hτ,
            (∀ p : closure (parabolicCylinder D.interiorSet (τ : ℝ)),
              timeDerivL u (cylToSlab hτ p) -
                Δ (fun y ↦ u (slabMk y (slabTime (cylToSlab hτ p)))) p.1.space +
                ⟪b_cyl p, gradient (fun y ↦ u (slabMk y (slabTime (cylToSlab hτ p))))
                  p.1.space⟫_ℝ +
                c_cyl p * u (cylToSlab hτ p) = f p) ∧
            (∀ x : EuclideanSpace ℝ (Fin n),
              u (slabMk x ⟨0, left_mem_Icc.mpr hτ.le⟩) = 0) ∧
            (∀ x ∈ D.boundarySet, ∀ t : Icc (0 : ℝ) (τ : ℝ),
              ⟪gradient (fun y ↦ u (slabMk y t)) x, D.outwardNormal x⟫_ℝ = 0) ∧
            ‖u‖ ≤ C_sol * ‖f‖) :
    ∃ C_par : ℝ, 0 ≤ C_par ∧
      ∀ (f : ParabolicSpaceTime (EuclideanSpace ℝ (Fin n)) → ℝ)
        (u₀ : EuclideanSpace ℝ (Fin n) → ℝ),
        MemParabolicHolder (α : ℝ) D.interiorSet T f →
        MemSpatialC2Holder (α : ℝ) D.interiorSet u₀ →
        (∀ x ∈ D.boundarySet, ⟪gradient u₀ x, D.outwardNormal x⟫_ℝ = 0) →
        ∃ u : ParabolicSpaceTime (EuclideanSpace ℝ (Fin n)) → ℝ,
          MemParabolicC21Holder (α : ℝ) D.interiorSet T u ∧
            (∀ x ∈ closure D.interiorSet, ∀ t ∈ Icc (0 : ℝ) T,
              DifferentiableAt ℝ (fun s ↦ u (ofCoords x s)) t) ∧
            (∀ x ∈ closure D.interiorSet, ∀ t ∈ Icc (0 : ℝ) T,
              parabolicNeumannOp b c u (ofCoords x t) = f (ofCoords x t)) ∧
            (∀ x ∈ D.boundarySet, ∀ t ∈ Icc (0 : ℝ) T,
              ⟪gradient (fun y ↦ u (ofCoords y t)) x, D.outwardNormal x⟫_ℝ = 0) ∧
            (∀ x : EuclideanSpace ℝ (Fin n), u (ofCoords x 0) = u₀ x) ∧
            parabolicC21HolderNorm (α : ℝ) D.interiorSet T u ≤
              C_par * (spatialC2HolderNorm (α : ℝ) D.interiorSet u₀ +
                parabolicHolderNorm (α : ℝ) D.interiorSet T f) ∧
            ∀ M₀ : ℝ,
              (∀ x : EuclideanSpace ℝ (Fin n),
                |u₀ x| ≤ M₀ ∧ ‖gradient u₀ x‖ ≤ M₀ ∧ |Δ u₀ x| ≤ M₀) →
              ∀ t ∈ Icc (0 : ℝ) T, ∀ x : EuclideanSpace ℝ (Fin n),
                |u (ofCoords x t)| ≤ M₀ + C_par * (spatialC2HolderNorm (α : ℝ) D.interiorSet u₀ +
                  parabolicHolderNorm (α : ℝ) D.interiorSet T f) ∧
                ‖gradient (fun y ↦ u (ofCoords y t)) x‖ ≤
                  M₀ + C_par * (spatialC2HolderNorm (α : ℝ) D.interiorSet u₀ +
                    parabolicHolderNorm (α : ℝ) D.interiorSet T f) ∧
                |Δ (fun y ↦ u (ofCoords y t)) x| ≤
                  M₀ + C_par * (spatialC2HolderNorm (α : ℝ) D.interiorSet u₀ +
                    parabolicHolderNorm (α : ℝ) D.interiorSet T f) := by
  obtain ⟨C_step, hCstep_ge, hslab⟩ :=
    exists_single_slab_strong_sol hα₀ hα₁ hbc hCsol_nn hsolve
  set N : ℕ := max 1 ⌈T / τ₀⌉₊
  have hN_ge1 : 1 ≤ N := le_max_left 1 _
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hN_ge1)
  set h : ℝ := T / (N : ℝ)
  have hh_pos : 0 < h := div_pos hT hN_pos
  have hh_le : h ≤ τ₀ := by
    rw [div_le_iff₀ hN_pos]
    have hceil : T / τ₀ ≤ (N : ℝ) :=
      (Nat.le_ceil (T / τ₀)).trans (by exact_mod_cast le_max_right 1 ⌈T / τ₀⌉₊)
    have h1 := (div_le_iff₀ hτ₀_pos).mp hceil
    linarith
  have hNh : (N : ℝ) * h = T := mul_div_cancel₀ T hN_pos.ne'
  set C_par : ℝ := (3 * C_step) ^ N
  have hCpar_nn : 0 ≤ C_par := by positivity
  refine ⟨C_par, hCpar_nn, fun f u₀ hf hu₀ hcompat ↦ ?_⟩
  set D_norm : ℝ := spatialC2HolderNorm (α : ℝ) D.interiorSet u₀ +
    parabolicHolderNorm (α : ℝ) D.interiorSet T f
  have hDnorm_nn : 0 ≤ D_norm := add_nonneg
    (by rw [spatialC2HolderNorm_apply]; exact ENNReal.toReal_nonneg)
    (by rw [parabolicHolderNorm_apply]; exact ENNReal.toReal_nonneg)
  have hind : ∀ k : ℕ, 1 ≤ k → k ≤ N →
      ∃ u : ParabolicSpaceTime (EuclideanSpace ℝ (Fin n)) → ℝ,
        IsStrongParabolicNeumannSol D α ((k : ℝ) * h) b c f u₀ u ∧
          parabolicC21HolderNorm (α : ℝ) D.interiorSet ((k : ℝ) * h) u ≤
            (3 * C_step) ^ k * D_norm ∧
          ∀ M₀ : ℝ,
            (∀ x : EuclideanSpace ℝ (Fin n),
              |u₀ x| ≤ M₀ ∧ ‖gradient u₀ x‖ ≤ M₀ ∧ |Δ u₀ x| ≤ M₀) →
            ∀ t ∈ Icc (0 : ℝ) ((k : ℝ) * h), ∀ x : EuclideanSpace ℝ (Fin n),
              |u (ofCoords x t)| ≤ M₀ + (3 * C_step) ^ k * D_norm ∧
              ‖gradient (fun y ↦ u (ofCoords y t)) x‖ ≤ M₀ + (3 * C_step) ^ k * D_norm ∧
              |Δ (fun y ↦ u (ofCoords y t)) x| ≤ M₀ + (3 * C_step) ^ k * D_norm := by
    intro k
    induction k with
    | zero => intro hk0; omega
    | succ m ih =>
      intro _ hsucc_le
      by_cases hm0 : m = 0
      · subst hm0
        have h1h : ((0 + 1 : ℕ) : ℝ) * h = h := by simp
        rw [h1h]
        have hhT : 0 + h ≤ T := by
          rw [zero_add, ← hNh]
          exact le_mul_of_one_le_left hh_pos.le (by exact_mod_cast hN_ge1)
        obtain ⟨u, hu_sol, hu_norm, hu_glob⟩ := hslab le_rfl hh_pos hh_le hhT hf hu₀ hcompat
        have hts0 :
            (timeShift (0 : ℝ) : ParabolicSpaceTime (EuclideanSpace ℝ (Fin n)) → _) = id :=
          funext fun p ↦ by simp; rfl
        simp only [hts0, Function.comp_id] at hu_sol
        have hle : C_step ≤ (3 * C_step) ^ (0 + 1) := by rw [pow_one]; linarith
        refine ⟨u, hu_sol, hu_norm.trans (mul_le_mul_of_nonneg_right hle hDnorm_nn),
          fun M₀ hM₀ t ht x ↦ ?_⟩
        obtain ⟨h1, h2, h3⟩ := hu_glob M₀ hM₀ t ht x
        have hmul := mul_le_mul_of_nonneg_right hle hDnorm_nn
        exact ⟨h1.trans (by linarith), h2.trans (by linarith), h3.trans (by linarith)⟩
      · have hm1 : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr hm0
        obtain ⟨u₁, hu₁_sol, hu₁_norm, hu₁_glob⟩ := ih hm1 (Nat.le_of_succ_le hsucc_le)
        set T₁ : ℝ := (m : ℝ) * h
        have hT₁_pos : 0 < T₁ := mul_pos (by exact_mod_cast hm1) hh_pos
        have hT₁_add : T₁ + h = ((m + 1 : ℕ) : ℝ) * h := by push_cast; ring
        have hT₁h_le : T₁ + h ≤ T := by
          rw [hT₁_add, ← hNh]
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast hsucc_le) hh_pos.le
        set u_mid : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ u₁ (ofCoords x T₁)
        have humid := memSpatialC2Holder_slice_of_memParabolicC21Holder hu₁_sol.1
          (right_mem_Icc.mpr hT₁_pos.le)
        have humid_compat : ∀ x ∈ D.boundarySet, ⟪gradient u_mid x, D.outwardNormal x⟫_ℝ = 0 :=
          fun x hx ↦ hu₁_sol.2.2.2.1 x hx T₁ (right_mem_Icc.mpr hT₁_pos.le)
        obtain ⟨u₂, hu₂_sol, hu₂_norm, hu₂_glob⟩ :=
          hslab hT₁_pos.le hh_pos hh_le hT₁h_le hf humid.1 humid_compat
        obtain ⟨hg_sol, hg_norm⟩ :=
          isStrongParabolicNeumannSol_glueTime hT₁_pos hh_pos hu₁_sol hu₂_sol
        rw [hT₁_add] at hg_sol hg_norm
        have hpow_ge : 1 ≤ (3 * C_step) ^ m := one_le_pow₀ (by linarith)
        have hmid_le : spatialC2HolderNorm (α : ℝ) D.interiorSet u_mid ≤
            (3 * C_step) ^ m * D_norm := humid.2.trans hu₁_norm
        have hf_le_D : parabolicHolderNorm (α : ℝ) D.interiorSet T f ≤ D_norm := by
          have : 0 ≤ spatialC2HolderNorm (α : ℝ) D.interiorSet u₀ := by
            rw [spatialC2HolderNorm_apply]; exact ENNReal.toReal_nonneg
          linarith
        have hD_le_pow : D_norm ≤ (3 * C_step) ^ m * D_norm :=
          le_mul_of_one_le_left hDnorm_nn hpow_ge
        have hstep_mid : C_step * (spatialC2HolderNorm (α : ℝ) D.interiorSet u_mid +
              parabolicHolderNorm (α : ℝ) D.interiorSet T f) ≤
            2 * C_step * (3 * C_step) ^ m * D_norm := by
          calc C_step * (spatialC2HolderNorm (α : ℝ) D.interiorSet u_mid +
                parabolicHolderNorm (α : ℝ) D.interiorSet T f)
              ≤ C_step * ((3 * C_step) ^ m * D_norm + (3 * C_step) ^ m * D_norm) :=
                mul_le_mul_of_nonneg_left (by linarith) (by linarith)
            _ = 2 * C_step * (3 * C_step) ^ m * D_norm := by ring
        have hpow_step : (3 * C_step) ^ m * D_norm + 2 * C_step * (3 * C_step) ^ m * D_norm ≤
            (3 * C_step) ^ (m + 1) * D_norm := by
          calc (3 * C_step) ^ m * D_norm + 2 * C_step * (3 * C_step) ^ m * D_norm
              = (1 + 2 * C_step) * ((3 * C_step) ^ m * D_norm) := by ring
            _ ≤ (3 * C_step) * ((3 * C_step) ^ m * D_norm) :=
                mul_le_mul_of_nonneg_right (by linarith) (by positivity)
            _ = (3 * C_step) ^ (m + 1) * D_norm := by rw [pow_succ']; ring
        refine ⟨glueTime T₁ u₁ u₂, hg_sol, ?_, fun M₀ hM₀ t ht x ↦ ?_⟩
        · exact hg_norm.trans ((add_le_add hu₁_norm (hu₂_norm.trans hstep_mid)).trans hpow_step)
        · rcases le_or_gt t T₁ with hle | hgt
          · have h1 := hu₁_glob M₀ hM₀ t ⟨ht.1, hle⟩ x
            rw [glueTime_of_le (by simpa using hle), glueTime_slice_le u₁ u₂ hle]
            have hmono : (3 * C_step) ^ m * D_norm ≤ (3 * C_step) ^ (m + 1) * D_norm := by
              have hnn : 0 ≤ 2 * C_step * (3 * C_step) ^ m * D_norm := by positivity
              linarith
            exact ⟨h1.1.trans (by linarith), h1.2.1.trans (by linarith),
              h1.2.2.trans (by linarith)⟩
          · have hmid_glob : ∀ y : EuclideanSpace ℝ (Fin n),
                |u_mid y| ≤ M₀ + (3 * C_step) ^ m * D_norm ∧
                ‖gradient u_mid y‖ ≤ M₀ + (3 * C_step) ^ m * D_norm ∧
                |Δ u_mid y| ≤ M₀ + (3 * C_step) ^ m * D_norm := fun y ↦
              hu₁_glob M₀ hM₀ T₁ (right_mem_Icc.mpr hT₁_pos.le) y
            have ht2 : t - T₁ ∈ Icc (0 : ℝ) h := ⟨by linarith, by linarith [ht.2, hT₁_add]⟩
            have h2 := hu₂_glob (M₀ + (3 * C_step) ^ m * D_norm) hmid_glob (t - T₁) ht2 x
            rw [glueTime_of_gt (by simpa using hgt), timeShift_ofCoords, ← sub_eq_add_neg,
              glueTime_slice_gt u₁ u₂ hgt]
            exact ⟨h2.1.trans (by linarith), h2.2.1.trans (by linarith),
              h2.2.2.trans (by linarith)⟩
  obtain ⟨u, hu_strong, hu_norm, hu_glob⟩ := hind N hN_ge1 le_rfl
  rw [hNh] at hu_strong hu_norm hu_glob
  exact ⟨u, hu_strong.1, hu_strong.2.1, hu_strong.2.2.1, hu_strong.2.2.2.1, hu_strong.2.2.2.2,
    hu_norm, hu_glob⟩

/-- Global-in-time parabolic Neumann Schauder existence and estimate for matching exponent
`α ∈ (0, 1)`. -/
theorem parabolic_neumann_schauder_same_exponent {α : ℝ≥0} (hα₀ : 0 < α) (hα₁ : α < 1)
    {T : ℝ} (hT : 0 < T) {D : GaussGreenBundle n} (hD : IsSmoothNeumannDomain (α : ℝ) D)
    {b : ParabolicSpaceTime (EuclideanSpace ℝ (Fin n)) → EuclideanSpace ℝ (Fin n)}
    {c : ParabolicSpaceTime (EuclideanSpace ℝ (Fin n)) → ℝ}
    (hbc : IsHolderRegularParabolicCoeffs (α : ℝ) D.interiorSet T b c) :
    ∃ C_par : ℝ, 0 ≤ C_par ∧
      ∀ (f : ParabolicSpaceTime (EuclideanSpace ℝ (Fin n)) → ℝ)
        (u₀ : EuclideanSpace ℝ (Fin n) → ℝ),
        MemParabolicHolder (α : ℝ) D.interiorSet T f →
        MemSpatialC2Holder (α : ℝ) D.interiorSet u₀ →
        (∀ x ∈ D.boundarySet, ⟪gradient u₀ x, D.outwardNormal x⟫_ℝ = 0) →
        ∃ u : ParabolicSpaceTime (EuclideanSpace ℝ (Fin n)) → ℝ,
          MemParabolicC21Holder (α : ℝ) D.interiorSet T u ∧
            IsClassicalParabolicNeumannSolution D T b c f u₀ u ∧
            parabolicC21HolderNorm (α : ℝ) D.interiorSet T u ≤
              C_par * (spatialC2HolderNorm (α : ℝ) D.interiorSet u₀ +
                parabolicHolderNorm (α : ℝ) D.interiorSet T f) := by
  have hc_nn : 0 ≤ parabolicHolderNorm (α : ℝ) D.interiorSet T c := by
    rw [parabolicHolderNorm_apply]; exact ENNReal.toReal_nonneg
  obtain ⟨τ₀, C_sol, hτ₀_pos, _, hCsol_nn, hsolve⟩ :=
    exists_short_time_zero_init_solver hα₀ hα₁ hD (hc_nn.trans (le_max_right _ _))
  obtain ⟨C_par, hCpar_nn, hpar⟩ :=
    parabolic_neumann_schauder_of_short_time_solver hα₀ hα₁ hT hbc hτ₀_pos hCsol_nn hsolve
  refine ⟨C_par, hCpar_nn, fun f u₀ hf hu₀ hcompat ↦ ?_⟩
  obtain ⟨u, hreg, hdiff, hpde, hneum, hinit, hnorm, _⟩ := hpar f u₀ hf hu₀ hcompat
  obtain ⟨_, hcls⟩ := isStrongParabolicNeumannSol_to_classical ⟨hreg, hdiff, hpde, hneum, hinit⟩
  exact ⟨u, hreg, hcls, hnorm⟩

end SingleSlabAndInduction

end TauCeti.PDE

end
