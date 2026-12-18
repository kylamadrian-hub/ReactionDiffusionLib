module

public import PaperLib.Analysis.ParabolicEllipticSchauder.HolderHierarchy
public import PaperLib.Analysis.ParabolicEllipticSchauder.ParabolicPullback

/-!
# Slab-to-Cylinder Bridges and Extrapolated $C^{2+\alpha, 1+\alpha/2}$ Solutions

Connects the global Banach-space formulation `ParabolicC2HolderSpace` / `CylHolder` used by the
short-time parabolic Neumann solver with the classical anisotropic Schauder spaces
`MemParabolicHolder`, `MemSpatialC2Holder`, and `MemParabolicC21Holder` on $\overline{Q_T}$:

1. **Cylinder Hölder shifts and residual forcing**: time-shifted restrictions of scalar/vector
   parabolic Hölder coefficients (`shiftCylHolder`, `shiftDriftCylHolder`), time-independent lifts
   of spatial Hölder functions (`memParabolicHolder_static`, `spatialCylHolder`), and the residual
   forcing `residualForcingCylHolder` produced by subtracting an initial datum $u_0 \in
   C^{2,\alpha}(\overline{\Omega})$.
2. **Linear time extrapolation of slab solutions**: `extrapolateSlab` extends a slab solution
   $v \in \mathrm{ParabolicC2HolderSpace}$ linearly outside $[0, h]$ so that two-sided time
   derivatives exist at every $t \in [0, h]$ (including both endpoints $0$ and $h$), proves
   `MemParabolicC21Holder` with an explicit Schauder norm bound in terms of `‖v‖`, and provides
   static-sum bounds and terminal-slice $C^{2,\alpha}(\overline{\Omega})$ extraction.
-/

public section

noncomputable section

open MeasureTheory Metric Set Filter Topology Finset TauCeti ParabolicSpaceTime
  ParabolicC2HolderSpace
open scoped ContDiff ENNReal NNReal Gradient InnerProductSpace Laplacian
  BoundedContinuousFunction

namespace TauCeti.PDE

/-! ### Section 1: Time-Shifted Cylinder Hölder Conversion and Residual Forcing -/

section CylinderHolderBridge

variable {n : ℕ}

/-- Forward time shift restricted from $\overline{Q_h}$ into $\overline{Q_T}$ when
$0 \le t_0$, $0 < h$, and $t_0 + h \le T$. -/
def cylTimeShift {Ω : Set (EuclideanSpace ℝ (Fin n))} {t₀ h T : ℝ}
    (ht₀ : 0 ≤ t₀) (hh : 0 < h) (ht₀h : t₀ + h ≤ T)
    (p : closure (parabolicCylinder Ω h)) : closure (parabolicCylinder Ω T) :=
  ⟨timeShift t₀ p.1, by
    have hT : 0 < T := by linarith
    obtain ⟨hx, ht⟩ := (mem_closure_parabolicCylinder_iff hh).mp p.2
    refine (mem_closure_parabolicCylinder_iff hT).mpr ⟨by simpa using hx, ?_⟩
    rw [time_timeShift]
    exact ⟨by linarith [ht.1], by linarith [ht.2]⟩⟩

theorem coe_cylTimeShift {Ω : Set (EuclideanSpace ℝ (Fin n))} {t₀ h T : ℝ}
    (ht₀ : 0 ≤ t₀) (hh : 0 < h) (ht₀h : t₀ + h ≤ T)
    (p : closure (parabolicCylinder Ω h)) :
    (cylTimeShift ht₀ hh ht₀h p : ParabolicSpaceTime (EuclideanSpace ℝ (Fin n))) =
      timeShift t₀ p.1 := by rfl

theorem isometry_cylTimeShift {Ω : Set (EuclideanSpace ℝ (Fin n))} {t₀ h T : ℝ}
    (ht₀ : 0 ≤ t₀) (hh : 0 < h) (ht₀h : t₀ + h ≤ T) :
    Isometry (cylTimeShift (Ω := Ω) ht₀ hh ht₀h) := by
  intro p q
  exact (timeShift t₀).isometry p.1 q.1

/-- Time-shifted restriction of a `MemParabolicHolder` scalar function from $\overline{Q_T}$ to
`CylHolder α Ω h`. -/
def shiftCylHolder {α : ℝ≥0} {Ω : Set (EuclideanSpace ℝ (Fin n))} {t₀ h T : ℝ}
    {f : ParabolicSpaceTime (EuclideanSpace ℝ (Fin n)) → ℝ}
    (hf : MemParabolicHolder (α : ℝ) Ω T f) (ht₀ : 0 ≤ t₀) (hh : 0 < h) (ht₀h : t₀ + h ≤ T) :
    CylHolder α Ω h :=
  HolderSpace.compLipschitzL (cylTimeShift ht₀ hh ht₀h)
    (isometry_cylTimeShift ht₀ hh ht₀h).lipschitzWith (toCylHolder hf)

@[simp]
theorem shiftCylHolder_apply {α : ℝ≥0} {Ω : Set (EuclideanSpace ℝ (Fin n))} {t₀ h T : ℝ}
    {f : ParabolicSpaceTime (EuclideanSpace ℝ (Fin n)) → ℝ}
    (hf : MemParabolicHolder (α : ℝ) Ω T f) (ht₀ : 0 ≤ t₀) (hh : 0 < h) (ht₀h : t₀ + h ≤ T)
    (p : closure (parabolicCylinder Ω h)) :
    shiftCylHolder hf ht₀ hh ht₀h p = f (timeShift t₀ p.1) := by
  rw [shiftCylHolder, HolderSpace.compLipschitzL_apply, toCylHolder_apply, coe_cylTimeShift]

theorem norm_shiftCylHolder_le {α : ℝ≥0} {Ω : Set (EuclideanSpace ℝ (Fin n))} {t₀ h T : ℝ}
    {f : ParabolicSpaceTime (EuclideanSpace ℝ (Fin n)) → ℝ}
    (hf : MemParabolicHolder (α : ℝ) Ω T f) (ht₀ : 0 ≤ t₀) (hh : 0 < h) (ht₀h : t₀ + h ≤ T) :
    ‖shiftCylHolder hf ht₀ hh ht₀h‖ ≤ parabolicHolderNorm (α : ℝ) Ω T f := by
  rw [shiftCylHolder, ← norm_toCylHolder hf]
  exact ((HolderSpace.compLipschitzL (cylTimeShift ht₀ hh ht₀h)
    (isometry_cylTimeShift ht₀ hh ht₀h).lipschitzWith).le_opNorm _).trans
      (mul_le_of_le_one_left (norm_nonneg _)
        (HolderSpace.norm_compLipschitzL_le_one
          (isometry_cylTimeShift ht₀ hh ht₀h).lipschitzWith))

private def coordEmbedL (i : Fin n) : ℝ →L[ℝ] EuclideanSpace ℝ (Fin n) :=
  ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (EuclideanSpace.single i 1)

private lemma norm_coordEmbedL_le (i : Fin n) : ‖coordEmbedL i‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun r ↦ ?_
  simp [coordEmbedL, norm_smul, EuclideanSpace.single, PiLp.norm_single]

/-- Time-shifted restriction of a `MemParabolicHolder` coordinate drift vector field $b$ to a
vector-valued `HolderSpace` element on $\overline{Q_h}$. -/
def shiftDriftCylHolder {α : ℝ≥0} {Ω : Set (EuclideanSpace ℝ (Fin n))} {t₀ h T : ℝ}
    {b : ParabolicSpaceTime (EuclideanSpace ℝ (Fin n)) → EuclideanSpace ℝ (Fin n)}
    (hb : ∀ i : Fin n, MemParabolicHolder (α : ℝ) Ω T (fun p ↦ b p i))
    (ht₀ : 0 ≤ t₀) (hh : 0 < h) (ht₀h : t₀ + h ≤ T) :
    HolderSpace α (closure (parabolicCylinder Ω h)) (EuclideanSpace ℝ (Fin n)) :=
  ∑ i : Fin n, HolderSpace.compLeftL (coordEmbedL i) (shiftCylHolder (hb i) ht₀ hh ht₀h)

@[simp]
theorem shiftDriftCylHolder_apply {α : ℝ≥0} {Ω : Set (EuclideanSpace ℝ (Fin n))} {t₀ h T : ℝ}
    {b : ParabolicSpaceTime (EuclideanSpace ℝ (Fin n)) → EuclideanSpace ℝ (Fin n)}
    (hb : ∀ i : Fin n, MemParabolicHolder (α : ℝ) Ω T (fun p ↦ b p i))
    (ht₀ : 0 ≤ t₀) (hh : 0 < h) (ht₀h : t₀ + h ≤ T)
    (p : closure (parabolicCylinder Ω h)) :
    shiftDriftCylHolder hb ht₀ hh ht₀h p = b (timeShift t₀ p.1) := by
  rw [shiftDriftCylHolder, HolderSpace.sum_apply]
  ext j
  simp only [HolderSpace.compLeftL_apply, coordEmbedL, ContinuousLinearMap.smulRight_apply,
    one_apply_eq_self, shiftCylHolder_apply]
  simp [EuclideanSpace.single, Pi.single_apply]

theorem norm_shiftDriftCylHolder_le {α : ℝ≥0} {Ω : Set (EuclideanSpace ℝ (Fin n))} {t₀ h T : ℝ}
    {b : ParabolicSpaceTime (EuclideanSpace ℝ (Fin n)) → EuclideanSpace ℝ (Fin n)}
    (hb : ∀ i : Fin n, MemParabolicHolder (α : ℝ) Ω T (fun p ↦ b p i))
    (ht₀ : 0 ≤ t₀) (hh : 0 < h) (ht₀h : t₀ + h ≤ T) :
    ‖shiftDriftCylHolder hb ht₀ hh ht₀h‖ ≤
      ∑ i : Fin n, parabolicHolderNorm (α : ℝ) Ω T (fun p ↦ b p i) := by
  rw [shiftDriftCylHolder]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
  exact ((HolderSpace.compLeftL (coordEmbedL i)).le_opNorm _).trans
    ((mul_le_of_le_one_left (norm_nonneg _)
      ((HolderSpace.norm_compLeftL_le (coordEmbedL i)).trans (norm_coordEmbedL_le i))).trans
        (norm_shiftCylHolder_le (hb i) ht₀ hh ht₀h))

/-- Time-independent spatial Hölder functions satisfy `parabolicHolderENorm ≤ spatialHolderENorm`.
-/
theorem parabolicHolderENorm_static_le {θ : ℝ} (hθ : 0 ≤ θ)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {h : ℝ} (hh : 0 < h)
    (g : EuclideanSpace ℝ (Fin n) → ℝ) :
    parabolicHolderENorm θ Ω h (fun p ↦ g p.space) ≤ spatialHolderENorm θ Ω g := by
  rw [parabolicHolderENorm_apply, spatialHolderENorm_apply, spatialC0ENorm_apply]
  refine add_le_add ?_ ?_
  · refine iSup₂_le fun p hp ↦ ?_
    exact le_biSup (fun x ↦ ENNReal.ofReal |g x|) ((mem_closure_parabolicCylinder_iff hh).mp hp).1
  · refine iSup₂_le fun p hp ↦ iSup₂_le fun q hq ↦ ?_
    have hpx := ((mem_closure_parabolicCylinder_iff hh).mp hp).1
    have hqx := ((mem_closure_parabolicCylinder_iff hh).mp hq.1).1
    by_cases hsp : q.space = p.space
    · rw [hsp, sub_self, abs_zero, zero_div, ENNReal.ofReal_zero]; exact bot_le
    · have hdist_le : ‖p.space - q.space‖ ≤ dist p q := by
        simpa [dist_eq_norm] using dist_space_le p q
      have hpos : 0 < ‖p.space - q.space‖ := norm_sub_pos_iff.mpr (Ne.symm hsp)
      have hpow : ‖p.space - q.space‖ ^ θ ≤ dist p q ^ θ :=
        Real.rpow_le_rpow hpos.le hdist_le hθ
      have hquot : |g p.space - g q.space| / dist p q ^ θ ≤
          |g p.space - g q.space| / ‖p.space - q.space‖ ^ θ :=
        div_le_div_of_nonneg_left (abs_nonneg _) (Real.rpow_pos_of_pos hpos θ) hpow
      exact (ENNReal.ofReal_le_ofReal hquot).trans
        ((le_biSup (fun y ↦ ENNReal.ofReal (|g p.space - g y| / ‖p.space - y‖ ^ θ))
          (s := closure Ω \ {p.space}) ⟨hqx, hsp⟩).trans
          (le_biSup (fun x ↦ ⨆ y ∈ closure Ω \ {x},
            ENNReal.ofReal (|g x - g y| / ‖x - y‖ ^ θ)) hpx))

/-- Time-independent lift of a `MemSpatialHolder` function to `MemParabolicHolder`. -/
theorem memParabolicHolder_static {θ : ℝ} {Ω : Set (EuclideanSpace ℝ (Fin n))} {h : ℝ}
    (hh : 0 < h) {g : EuclideanSpace ℝ (Fin n) → ℝ} (hg : MemSpatialHolder θ Ω g) :
    MemParabolicHolder θ Ω h (fun p ↦ g p.space) := by
  obtain ⟨hθ0, hθ1, hcont, hlt⟩ := memSpatialHolder_iff.mp hg
  refine memParabolicHolder_iff.mpr ⟨hθ0, hθ1, ?_,
    (parabolicHolderENorm_static_le hθ0.le hh g).trans_lt hlt⟩
  exact hcont.comp continuous_space.continuousOn
    fun p hp ↦ ((mem_closure_parabolicCylinder_iff hh).mp hp).1

theorem parabolicHolderNorm_static_le {θ : ℝ} {Ω : Set (EuclideanSpace ℝ (Fin n))} {h : ℝ}
    (hh : 0 < h) {g : EuclideanSpace ℝ (Fin n) → ℝ} (hg : MemSpatialHolder θ Ω g) :
    parabolicHolderNorm θ Ω h (fun p ↦ g p.space) ≤ spatialHolderNorm θ Ω g := by
  obtain ⟨hθ0, _, _, hlt⟩ := memSpatialHolder_iff.mp hg
  rw [parabolicHolderNorm_apply, spatialHolderNorm_apply]
  exact ENNReal.toReal_mono hlt.ne (parabolicHolderENorm_static_le hθ0.le hh g)

/-- Lift a `MemSpatialHolder` function to a time-independent `CylHolder α Ω h` element. -/
def spatialCylHolder {α : ℝ≥0} {Ω : Set (EuclideanSpace ℝ (Fin n))} {h : ℝ} (hh : 0 < h)
    {g : EuclideanSpace ℝ (Fin n) → ℝ} (hg : MemSpatialHolder (α : ℝ) Ω g) :
    CylHolder α Ω h :=
  toCylHolder (memParabolicHolder_static hh hg)

theorem spatialCylHolder_apply {α : ℝ≥0} {Ω : Set (EuclideanSpace ℝ (Fin n))} {h : ℝ} (hh : 0 < h)
    {g : EuclideanSpace ℝ (Fin n) → ℝ} (hg : MemSpatialHolder (α : ℝ) Ω g)
    (p : closure (parabolicCylinder Ω h)) :
    spatialCylHolder hh hg p = g p.1.space :=
  toCylHolder_apply _ p

theorem norm_spatialCylHolder_le {α : ℝ≥0} {Ω : Set (EuclideanSpace ℝ (Fin n))} {h : ℝ} (hh : 0 < h)
    {g : EuclideanSpace ℝ (Fin n) → ℝ} (hg : MemSpatialHolder (α : ℝ) Ω g) :
    ‖spatialCylHolder hh hg‖ ≤ spatialHolderNorm (α : ℝ) Ω g := by
  rw [spatialCylHolder, norm_toCylHolder]
  exact parabolicHolderNorm_static_le hh hg

/-- Residual forcing `f_shift + Δu₀ - ⟨b_shift, ∇u₀⟩ - c_shift · u₀` in `CylHolder α Ω h` for
reducing nonzero initial data $u_0 \in C^{2,\alpha}(\overline{\Omega})$ to zero initial data. -/
def residualForcingCylHolder {α : ℝ≥0} {Ω : Set (EuclideanSpace ℝ (Fin n))} {t₀ h T : ℝ}
    {b : ParabolicSpaceTime (EuclideanSpace ℝ (Fin n)) → EuclideanSpace ℝ (Fin n)}
    {c f : ParabolicSpaceTime (EuclideanSpace ℝ (Fin n)) → ℝ}
    {u₀ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hbc : IsHolderRegularParabolicCoeffs (α : ℝ) Ω T b c)
    (hf : MemParabolicHolder (α : ℝ) Ω T f)
    (hu₀ : MemSpatialC2Holder (α : ℝ) Ω u₀)
    (ht₀ : 0 ≤ t₀) (hh : 0 < h) (ht₀h : t₀ + h ≤ T) : CylHolder α Ω h :=
  shiftCylHolder hf ht₀ hh ht₀h +
    (∑ i : Fin n, spatialCylHolder hh (hu₀.memSpatialHolder_secondPartial i i)) -
    (∑ i : Fin n, (ContinuousLinearMap.mul ℝ ℝ).compHolder₂
      (shiftCylHolder ((isHolderRegularParabolicCoeffs_iff.mp hbc).1 i) ht₀ hh ht₀h)
      (spatialCylHolder hh (hu₀.memSpatialHolder_grad i))) -
    (ContinuousLinearMap.mul ℝ ℝ).compHolder₂
      (shiftCylHolder (isHolderRegularParabolicCoeffs_iff.mp hbc).2 ht₀ hh ht₀h)
      (spatialCylHolder hh hu₀.memSpatialHolder)

theorem residualForcingCylHolder_apply {α : ℝ≥0} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {t₀ h T : ℝ}
    {b : ParabolicSpaceTime (EuclideanSpace ℝ (Fin n)) → EuclideanSpace ℝ (Fin n)}
    {c f : ParabolicSpaceTime (EuclideanSpace ℝ (Fin n)) → ℝ}
    {u₀ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hbc : IsHolderRegularParabolicCoeffs (α : ℝ) Ω T b c)
    (hf : MemParabolicHolder (α : ℝ) Ω T f)
    (hu₀ : MemSpatialC2Holder (α : ℝ) Ω u₀)
    (ht₀ : 0 ≤ t₀) (hh : 0 < h) (ht₀h : t₀ + h ≤ T)
    (p : closure (parabolicCylinder Ω h)) :
    residualForcingCylHolder hbc hf hu₀ ht₀ hh ht₀h p =
      f (timeShift t₀ p.1) + Δ u₀ p.1.space -
        ⟪b (timeShift t₀ p.1), gradient u₀ p.1.space⟫_ℝ -
        c (timeShift t₀ p.1) * u₀ p.1.space := by
  have hcd : ContDiff ℝ 2 u₀ := (memSpatialC2Holder_iff.mp hu₀).2.2.1
  have hlap : ∑ i : Fin n, spatialSecondPartial i i u₀ p.1.space = Δ u₀ p.1.space := by
    rw [← fderivDivergence_gradient_eq_laplacian hcd p.1.space, fderivDivergence_apply]
    simp only [spatialSecondPartial_apply]
  have hinner : ∑ i : Fin n, b (timeShift t₀ p.1) i * gradient u₀ p.1.space i =
      ⟪b (timeShift t₀ p.1), gradient u₀ p.1.space⟫_ℝ := by
    rw [PiLp.inner_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [mul_comm]
  simp only [residualForcingCylHolder, HolderSpace.sub_apply, HolderSpace.add_apply,
    HolderSpace.sum_apply, ContinuousLinearMap.compHolder₂_apply, ContinuousLinearMap.mul_apply',
    shiftCylHolder_apply, spatialCylHolder_apply]
  rw [hlap, hinner]

theorem norm_residualForcingCylHolder_le {α : ℝ≥0} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {t₀ h T M_bc : ℝ}
    {b : ParabolicSpaceTime (EuclideanSpace ℝ (Fin n)) → EuclideanSpace ℝ (Fin n)}
    {c f : ParabolicSpaceTime (EuclideanSpace ℝ (Fin n)) → ℝ}
    {u₀ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hbc : IsHolderRegularParabolicCoeffs (α : ℝ) Ω T b c)
    (hM_bc : 0 ≤ M_bc)
    (hbM : ∑ i : Fin n, parabolicHolderNorm (α : ℝ) Ω T (fun p ↦ b p i) ≤ M_bc)
    (hcM : parabolicHolderNorm (α : ℝ) Ω T c ≤ M_bc)
    (hf : MemParabolicHolder (α : ℝ) Ω T f)
    (hu₀ : MemSpatialC2Holder (α : ℝ) Ω u₀)
    (ht₀ : 0 ≤ t₀) (hh : 0 < h) (ht₀h : t₀ + h ≤ T) :
    ‖residualForcingCylHolder hbc hf hu₀ ht₀ hh ht₀h‖ ≤
      parabolicHolderNorm (α : ℝ) Ω T f +
        ((n : ℝ) + 2 * M_bc) * spatialC2HolderNorm (α : ℝ) Ω u₀ := by
  have hu₀_nn : 0 ≤ spatialC2HolderNorm (α : ℝ) Ω u₀ := by
    rw [spatialC2HolderNorm_apply]; exact ENNReal.toReal_nonneg
  have h1 : ‖shiftCylHolder hf ht₀ hh ht₀h‖ ≤ parabolicHolderNorm (α : ℝ) Ω T f :=
    norm_shiftCylHolder_le hf ht₀ hh ht₀h
  have h2 : ‖∑ i : Fin n, spatialCylHolder hh (hu₀.memSpatialHolder_secondPartial i i)‖ ≤
      (n : ℝ) * spatialC2HolderNorm (α : ℝ) Ω u₀ := by
    refine (norm_sum_le _ _).trans ?_
    calc ∑ i : Fin n, ‖spatialCylHolder hh (hu₀.memSpatialHolder_secondPartial i i)‖
        ≤ ∑ _i : Fin n, spatialC2HolderNorm (α : ℝ) Ω u₀ := Finset.sum_le_sum fun i _ ↦
          (norm_spatialCylHolder_le hh _).trans (hu₀.spatialHolderNorm_secondPartial_le i i)
      _ = (n : ℝ) * spatialC2HolderNorm (α : ℝ) Ω u₀ := by simp
  have h3 : ‖∑ i : Fin n, (ContinuousLinearMap.mul ℝ ℝ).compHolder₂
        (shiftCylHolder ((isHolderRegularParabolicCoeffs_iff.mp hbc).1 i) ht₀ hh ht₀h)
        (spatialCylHolder hh (hu₀.memSpatialHolder_grad i))‖ ≤
      M_bc * spatialC2HolderNorm (α : ℝ) Ω u₀ := by
    refine (norm_sum_le _ _).trans ?_
    have hterm : ∀ i : Fin n,
        ‖(ContinuousLinearMap.mul ℝ ℝ).compHolder₂
          (shiftCylHolder ((isHolderRegularParabolicCoeffs_iff.mp hbc).1 i) ht₀ hh ht₀h)
          (spatialCylHolder hh (hu₀.memSpatialHolder_grad i))‖ ≤
        parabolicHolderNorm (α : ℝ) Ω T (fun p ↦ b p i) *
          spatialC2HolderNorm (α : ℝ) Ω u₀ := fun i ↦ by
      have hm := (ContinuousLinearMap.mul ℝ ℝ).norm_compHolder₂_apply_le
        (shiftCylHolder ((isHolderRegularParabolicCoeffs_iff.mp hbc).1 i) ht₀ hh ht₀h)
        (spatialCylHolder hh (hu₀.memSpatialHolder_grad i))
      have hmul : ‖ContinuousLinearMap.mul ℝ ℝ‖ ≤ 1 := ContinuousLinearMap.opNorm_mul_le ℝ ℝ
      exact hm.trans (mul_le_mul
        ((mul_le_of_le_one_left (norm_nonneg _) hmul).trans
          (norm_shiftCylHolder_le ((isHolderRegularParabolicCoeffs_iff.mp hbc).1 i) ht₀ hh ht₀h))
        ((norm_spatialCylHolder_le hh _).trans (hu₀.spatialHolderNorm_grad_le i))
        (norm_nonneg _) (by rw [parabolicHolderNorm_apply]; exact ENNReal.toReal_nonneg))
    calc _ ≤ ∑ i : Fin n, parabolicHolderNorm (α : ℝ) Ω T (fun p ↦ b p i) *
            spatialC2HolderNorm (α : ℝ) Ω u₀ := Finset.sum_le_sum fun i _ ↦ hterm i
      _ = (∑ i : Fin n, parabolicHolderNorm (α : ℝ) Ω T (fun p ↦ b p i)) *
            spatialC2HolderNorm (α : ℝ) Ω u₀ := (Finset.sum_mul ..).symm
      _ ≤ M_bc * spatialC2HolderNorm (α : ℝ) Ω u₀ := mul_le_mul_of_nonneg_right hbM hu₀_nn
  have h4 : ‖(ContinuousLinearMap.mul ℝ ℝ).compHolder₂
        (shiftCylHolder (isHolderRegularParabolicCoeffs_iff.mp hbc).2 ht₀ hh ht₀h)
        (spatialCylHolder hh hu₀.memSpatialHolder)‖ ≤
      M_bc * spatialC2HolderNorm (α : ℝ) Ω u₀ := by
    have hm := (ContinuousLinearMap.mul ℝ ℝ).norm_compHolder₂_apply_le
      (shiftCylHolder (isHolderRegularParabolicCoeffs_iff.mp hbc).2 ht₀ hh ht₀h)
      (spatialCylHolder hh hu₀.memSpatialHolder)
    have hmul : ‖ContinuousLinearMap.mul ℝ ℝ‖ ≤ 1 := ContinuousLinearMap.opNorm_mul_le ℝ ℝ
    exact hm.trans (mul_le_mul
      ((mul_le_of_le_one_left (norm_nonneg _) hmul).trans
        ((norm_shiftCylHolder_le (isHolderRegularParabolicCoeffs_iff.mp hbc).2 ht₀ hh ht₀h).trans
          hcM))
      ((norm_spatialCylHolder_le hh _).trans hu₀.spatialHolderNorm_le)
      (norm_nonneg _) hM_bc)
  rw [residualForcingCylHolder]
  have ht1 := norm_sub_le
    (shiftCylHolder hf ht₀ hh ht₀h +
      (∑ i : Fin n, spatialCylHolder hh (hu₀.memSpatialHolder_secondPartial i i)) -
      ∑ i : Fin n, (ContinuousLinearMap.mul ℝ ℝ).compHolder₂
        (shiftCylHolder ((isHolderRegularParabolicCoeffs_iff.mp hbc).1 i) ht₀ hh ht₀h)
        (spatialCylHolder hh (hu₀.memSpatialHolder_grad i)))
    ((ContinuousLinearMap.mul ℝ ℝ).compHolder₂
      (shiftCylHolder (isHolderRegularParabolicCoeffs_iff.mp hbc).2 ht₀ hh ht₀h)
      (spatialCylHolder hh hu₀.memSpatialHolder))
  have ht2 := norm_sub_le
    (shiftCylHolder hf ht₀ hh ht₀h +
      ∑ i : Fin n, spatialCylHolder hh (hu₀.memSpatialHolder_secondPartial i i))
    (∑ i : Fin n, (ContinuousLinearMap.mul ℝ ℝ).compHolder₂
      (shiftCylHolder ((isHolderRegularParabolicCoeffs_iff.mp hbc).1 i) ht₀ hh ht₀h)
      (spatialCylHolder hh (hu₀.memSpatialHolder_grad i)))
  have ht3 := norm_add_le (shiftCylHolder hf ht₀ hh ht₀h)
    (∑ i : Fin n, spatialCylHolder hh (hu₀.memSpatialHolder_secondPartial i i))
  linarith

end CylinderHolderBridge

/-! ### Section 2: Extrapolated Slab Solutions and $C^{2+\alpha, 1+\alpha/2}$ Bridge -/

section SlabExtrapolation

variable {n : ℕ}

/-- Linear-in-time extrapolation of a slab element $v \in \mathrm{ParabolicC2HolderSpace}$ outside
$[0, h]$, preserving the exact two-sided time derivative at every $t \in [0, h]$ including both
endpoints $0$ and $h$. -/
def extrapolateSlab {α : ℝ≥0} {h : ℝ} (hh : 0 < h)
    (v : ParabolicC2HolderSpace α (EuclideanSpace ℝ (Fin n)) ℝ hh)
    (p : ParabolicSpaceTime (EuclideanSpace ℝ (Fin n))) : ℝ :=
  if p.time < 0 then
    v (slabMk p.space ⟨0, left_mem_Icc.mpr hh.le⟩) +
      p.time * timeDerivL v (slabMk p.space ⟨0, left_mem_Icc.mpr hh.le⟩)
  else if h < p.time then
    v (slabMk p.space ⟨h, right_mem_Icc.mpr hh.le⟩) +
      (p.time - h) * timeDerivL v (slabMk p.space ⟨h, right_mem_Icc.mpr hh.le⟩)
  else
    timeExtension hh.le v p.space p.time

theorem extrapolateSlab_of_mem_Icc {α : ℝ≥0} {h : ℝ} (hh : 0 < h)
    (v : ParabolicC2HolderSpace α (EuclideanSpace ℝ (Fin n)) ℝ hh)
    (x : EuclideanSpace ℝ (Fin n)) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) h) :
    extrapolateSlab hh v (ofCoords x t) = v (slabMk x ⟨t, ht⟩) := by
  simp only [extrapolateSlab, space_ofCoords, time_ofCoords, not_lt.mpr ht.1, not_lt.mpr ht.2,
    ↓reduceIte, timeExtension_def, projIcc_of_mem hh.le ht]

theorem extrapolateSlab_slice_eq {α : ℝ≥0} {h : ℝ} (hh : 0 < h)
    (v : ParabolicC2HolderSpace α (EuclideanSpace ℝ (Fin n)) ℝ hh)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) h) :
    (fun y ↦ extrapolateSlab hh v (ofCoords y t)) = fun y ↦ v (slabMk y ⟨t, ht⟩) :=
  funext fun y ↦ extrapolateSlab_of_mem_Icc hh v y ht

theorem contDiff_two_extrapolateSlab_slice {α : ℝ≥0} {h : ℝ} (hh : 0 < h)
    (v : ParabolicC2HolderSpace α (EuclideanSpace ℝ (Fin n)) ℝ hh)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) h) :
    ContDiff ℝ 2 (fun y ↦ extrapolateSlab hh v (ofCoords y t)) := by
  rw [extrapolateSlab_slice_eq hh v ht, show (2 : WithTop ℕ∞) = (1 : ℕ) + 1 by norm_num,
    contDiff_succ_iff_fderiv]
  refine ⟨fun x ↦ (v.hasSpatialFDerivAt ⟨t, ht⟩ x).differentiableAt, by simp, ?_⟩
  have hf1 : fderiv ℝ (fun y ↦ v (slabMk y ⟨t, ht⟩)) =
      fun x ↦ spatialFDerivL v (slabMk x ⟨t, ht⟩) :=
    funext (v.fderiv_eq ⟨t, ht⟩)
  rw [hf1]
  change ContDiff ℝ ((0 : ℕ) + 1) _
  rw [contDiff_succ_iff_fderiv]
  refine ⟨fun x ↦ (v.hasSpatialSecondFDerivAt ⟨t, ht⟩ x).differentiableAt, by simp, ?_⟩
  have hf2 : fderiv ℝ (fun y ↦ spatialFDerivL v (slabMk y ⟨t, ht⟩)) =
      fun x ↦ spatialSecondFDerivL v (slabMk x ⟨t, ht⟩) :=
    funext (v.fderiv_spatialFDeriv_eq ⟨t, ht⟩)
  rw [hf2, Nat.cast_zero, contDiff_zero]
  exact (spatialSecondFDerivL v).continuous.comp
    (continuous_slabMk.comp (continuous_id.prodMk continuous_const))

theorem parabolicSpatialGrad_extrapolateSlab {α : ℝ≥0} {h : ℝ} (hh : 0 < h)
    (v : ParabolicC2HolderSpace α (EuclideanSpace ℝ (Fin n)) ℝ hh)
    (x : EuclideanSpace ℝ (Fin n)) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) h) (i : Fin n) :
    parabolicSpatialGrad (extrapolateSlab hh v) (ofCoords x t) i =
      spatialFDerivL v (slabMk x ⟨t, ht⟩) (EuclideanSpace.single i 1) := by
  rw [parabolicSpatialGrad_apply, space_ofCoords, time_ofCoords,
    extrapolateSlab_slice_eq hh v ht, gradient_apply_eq_fderiv, v.fderiv_eq ⟨t, ht⟩ x]

theorem parabolicSpatialSecondPartial_extrapolateSlab {α : ℝ≥0} {h : ℝ} (hh : 0 < h)
    (v : ParabolicC2HolderSpace α (EuclideanSpace ℝ (Fin n)) ℝ hh)
    (x : EuclideanSpace ℝ (Fin n)) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) h) (i j : Fin n) :
    parabolicSpatialSecondPartial i j (extrapolateSlab hh v) (ofCoords x t) =
      spatialSecondFDerivL v (slabMk x ⟨t, ht⟩)
        (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) := by
  rw [parabolicSpatialSecondPartial_apply, space_ofCoords, time_ofCoords,
    extrapolateSlab_slice_eq hh v ht, spatialSecondPartial_apply]
  have hfun : (fun y ↦ gradient (fun z ↦ v (slabMk z ⟨t, ht⟩)) y j) =
      fun y ↦ ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single j 1)
        (spatialFDerivL v (slabMk y ⟨t, ht⟩)) := by
    funext y
    rw [gradient_apply_eq_fderiv, v.fderiv_eq ⟨t, ht⟩ y, ContinuousLinearMap.apply_apply]
  rw [hfun]
  have hder : HasFDerivAt
      (fun y ↦ ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single j 1)
        (spatialFDerivL v (slabMk y ⟨t, ht⟩)))
      ((ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single j 1)).comp
        (spatialSecondFDerivL v (slabMk x ⟨t, ht⟩))) x :=
    (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single j 1)).hasFDerivAt.comp x
      (v.hasSpatialSecondFDerivAt ⟨t, ht⟩ x)
  rw [hder.fderiv, ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply]

/-- Two-sided time differentiability of `extrapolateSlab hh v` at EVERY $t \in [0, h]$, including
both endpoints $t = 0$ and $t = h$. -/
theorem hasDerivAt_extrapolateSlab {α : ℝ≥0} {h : ℝ} (hh : 0 < h)
    (v : ParabolicC2HolderSpace α (EuclideanSpace ℝ (Fin n)) ℝ hh)
    (x : EuclideanSpace ℝ (Fin n)) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) h) :
    HasDerivAt (fun s ↦ extrapolateSlab hh v (ofCoords x s))
      (timeDerivL v (slabMk x ⟨t, ht⟩)) t := by
  have h_in : ∀ s ∈ Icc (0 : ℝ) h,
      extrapolateSlab hh v (ofCoords x s) = timeExtension hh.le v x s := fun s hs ↦ by
    rw [extrapolateSlab_of_mem_Icc hh v x hs, timeExtension_def]
    dsimp only
    rw [projIcc_of_mem hh.le hs]
  have h_w : HasDerivWithinAt (fun s ↦ extrapolateSlab hh v (ofCoords x s))
      (timeDerivL v (slabMk x ⟨t, ht⟩)) (Icc (0 : ℝ) h) t :=
    (v.hasTimeDerivWithinAt x ⟨t, ht⟩).congr h_in (h_in t ht)
  by_cases ht0 : t = 0
  · subst ht0
    have h_right : HasDerivWithinAt (fun s ↦ extrapolateSlab hh v (ofCoords x s))
        (timeDerivL v (slabMk x ⟨0, ht⟩)) (Ici (0 : ℝ)) 0 :=
      h_w.mono_of_mem_nhdsWithin (Icc_mem_nhdsGE hh)
    have h_left : HasDerivWithinAt (fun s ↦ extrapolateSlab hh v (ofCoords x s))
        (timeDerivL v (slabMk x ⟨0, ht⟩)) (Iic (0 : ℝ)) 0 := by
      have haff : HasDerivAt
          (fun s : ℝ ↦ v (slabMk x ⟨0, left_mem_Icc.mpr hh.le⟩) +
            s * timeDerivL v (slabMk x ⟨0, left_mem_Icc.mpr hh.le⟩))
          (timeDerivL v (slabMk x ⟨0, ht⟩)) 0 := by
        have h0 := (hasDerivAt_const (0 : ℝ) (v (slabMk x ⟨0, left_mem_Icc.mpr hh.le⟩))).fun_add
          ((hasDerivAt_id (0 : ℝ)).mul_const (timeDerivL v (slabMk x ⟨0, left_mem_Icc.mpr hh.le⟩)))
        simpa only [id_eq, zero_add, one_mul] using h0
      refine haff.hasDerivWithinAt.congr (fun s hs ↦ ?_) ?_
      · rcases lt_or_eq_of_le hs with hlt | rfl
        · simp [extrapolateSlab, hlt]
        · rw [extrapolateSlab_of_mem_Icc hh v x ht]; simp
      · rw [extrapolateSlab_of_mem_Icc hh v x ht]; simp
    rw [← hasDerivWithinAt_univ, ← Iic_union_Ici (a := (0 : ℝ))]
    exact h_left.union h_right
  · by_cases hth : t = h
    · rcases hth with rfl
      have h_left : HasDerivWithinAt (fun s ↦ extrapolateSlab hh v (ofCoords x s))
          (timeDerivL v (slabMk x ⟨t, ht⟩)) (Iic t) t :=
        h_w.mono_of_mem_nhdsWithin (Icc_mem_nhdsLE hh)
      have h_right : HasDerivWithinAt (fun s ↦ extrapolateSlab hh v (ofCoords x s))
          (timeDerivL v (slabMk x ⟨t, ht⟩)) (Ici t) t := by
        have haff : HasDerivAt
            (fun s : ℝ ↦ v (slabMk x ⟨t, right_mem_Icc.mpr hh.le⟩) +
              (s - t) * timeDerivL v (slabMk x ⟨t, right_mem_Icc.mpr hh.le⟩))
            (timeDerivL v (slabMk x ⟨t, ht⟩)) t := by
          have h0 := (hasDerivAt_const t (v (slabMk x ⟨t, right_mem_Icc.mpr hh.le⟩))).fun_add
            (((hasDerivAt_id t).sub_const t).mul_const
              (timeDerivL v (slabMk x ⟨t, right_mem_Icc.mpr hh.le⟩)))
          simpa only [id_eq, zero_add, one_mul] using h0
        refine haff.hasDerivWithinAt.congr (fun s hs ↦ ?_) ?_
        · rcases lt_or_eq_of_le hs with hgt | rfl
          · have hnot0 : ¬ s < 0 := not_lt.mpr (hh.le.trans hgt.le)
            simp [extrapolateSlab, hnot0, hgt]
          · rw [extrapolateSlab_of_mem_Icc hh v x ht]; simp
        · rw [extrapolateSlab_of_mem_Icc hh v x ht]; simp
      rw [← hasDerivWithinAt_univ, ← Iic_union_Ici (a := t)]
      exact h_left.union h_right
    · have ht_int : t ∈ Ioo (0 : ℝ) h :=
        ⟨lt_of_le_of_ne ht.1 (Ne.symm ht0), lt_of_le_of_ne ht.2 hth⟩
      exact h_w.hasDerivAt (Icc_mem_nhds ht_int.1 ht_int.2)

theorem parabolicTimeDeriv_extrapolateSlab {α : ℝ≥0} {h : ℝ} (hh : 0 < h)
    (v : ParabolicC2HolderSpace α (EuclideanSpace ℝ (Fin n)) ℝ hh)
    (x : EuclideanSpace ℝ (Fin n)) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) h) :
    parabolicTimeDeriv (extrapolateSlab hh v) (ofCoords x t) =
      timeDerivL v (slabMk x ⟨t, ht⟩) := by
  rw [parabolicTimeDeriv_apply, space_ofCoords, time_ofCoords]
  exact (hasDerivAt_extrapolateSlab hh v x ht).deriv

private lemma parabolicGradTimeENorm_extrapolateSlab_le {α : ℝ≥0} {h : ℝ} (hh : 0 < h)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (i : Fin n)
    (v : ParabolicC2HolderSpace α (EuclideanSpace ℝ (Fin n)) ℝ hh) :
    parabolicGradTimeENorm (α : ℝ) Ω h i (extrapolateSlab hh v) ≤
      ENNReal.ofReal (‖spatialSecondFDerivL v‖ + ‖timeDerivL v‖) := by
  rw [parabolicGradTimeENorm_apply]
  refine iSup₂_le fun x _ ↦ iSup₂_le fun t ht ↦ iSup₂_le fun s hs ↦ ?_
  rcases hs with ⟨hs1, hs2⟩
  have hts : t ≠ s := Ne.symm hs2
  have hts_pos : 0 < |t - s| := abs_sub_pos.mpr hts
  have hdiff : |parabolicSpatialGrad (extrapolateSlab hh v) (ofCoords x t) i -
      parabolicSpatialGrad (extrapolateSlab hh v) (ofCoords x s) i| ≤
      ‖spatialFDerivL v (slabMk x ⟨t, ht⟩) - spatialFDerivL v (slabMk x ⟨s, hs1⟩)‖ := by
    rw [parabolicSpatialGrad_extrapolateSlab hh v x ht i,
      parabolicSpatialGrad_extrapolateSlab hh v x hs1 i,
      ← _root_.sub_apply, ← Real.norm_eq_abs]
    exact ((spatialFDerivL v (slabMk x ⟨t, ht⟩) -
      spatialFDerivL v (slabMk x ⟨s, hs1⟩)).le_opNorm _).trans_eq
        (by simp [EuclideanSpace.single, PiLp.norm_single])
  have hed := (timeEHolderNorm_le_iff (γ := (1 + α) / 2)
    (v := (spatialFDerivL v : _ → _))).mp le_rfl x ⟨t, ht⟩ ⟨s, hs1⟩
  have hlt : timeEHolderNorm ((1 + α) / 2) (spatialFDerivL v : _ → _) < ⊤ :=
    v.timeEHolderNorm_spatialFDeriv_lt_top
  have hdist_ts : edist (⟨t, ht⟩ : Icc (0 : ℝ) h) ⟨s, hs1⟩ = ENNReal.ofReal |t - s| := by
    rw [edist_dist, Subtype.dist_eq, Real.dist_eq]
  have hexp : (((1 + α) / 2 : ℝ≥0) : ℝ) = (1 + (α : ℝ)) / 2 := by push_cast; rfl
  have hreal : ‖spatialFDerivL v (slabMk x ⟨t, ht⟩) - spatialFDerivL v (slabMk x ⟨s, hs1⟩)‖ ≤
      (timeEHolderNorm ((1 + α) / 2) (spatialFDerivL v : _ → _)).toReal *
        |t - s| ^ ((1 + (α : ℝ)) / 2) := by
    rw [edist_dist, dist_eq_norm, hdist_ts, hexp,
      ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) (by positivity),
      ← ENNReal.ofReal_toReal hlt.ne, ← ENNReal.ofReal_mul ENNReal.toReal_nonneg] at hed
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hed
  have hquot : |parabolicSpatialGrad (extrapolateSlab hh v) (ofCoords x t) i -
      parabolicSpatialGrad (extrapolateSlab hh v) (ofCoords x s) i| /
      |t - s| ^ ((1 + (α : ℝ)) / 2) ≤ ‖spatialSecondFDerivL v‖ + ‖timeDerivL v‖ := by
    rw [div_le_iff₀ (Real.rpow_pos_of_pos hts_pos _)]
    exact (hdiff.trans hreal).trans (mul_le_mul_of_nonneg_right
      v.toReal_timeEHolderNorm_spatialFDeriv_le (Real.rpow_nonneg (abs_nonneg _) _))
  exact ENNReal.ofReal_le_ofReal hquot

private def evalVecL (i : Fin n) : (EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) →L[ℝ] ℝ :=
  ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single i 1)

private lemma norm_evalVecL_le (i : Fin n) : ‖evalVecL i‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun L ↦ ?_
  rw [evalVecL, ContinuousLinearMap.apply_apply]
  exact (L.le_opNorm _).trans_eq (by simp [EuclideanSpace.single, PiLp.norm_single])

private def evalMatL (i j : Fin n) :
    (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) →L[ℝ] ℝ :=
  (evalVecL j).comp (ContinuousLinearMap.apply ℝ _ (EuclideanSpace.single i 1))

private lemma norm_evalMatL_le (i j : Fin n) : ‖evalMatL i j‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun H ↦ ?_
  rw [evalMatL, ContinuousLinearMap.comp_apply, evalVecL, ContinuousLinearMap.apply_apply,
    ContinuousLinearMap.apply_apply]
  exact (H.le_opNorm₂ _ _).trans_eq (by simp [EuclideanSpace.single, PiLp.norm_single])

/-- Every extrapolated slab solution $v \in \mathrm{ParabolicC2HolderSpace}$ belongs to
`MemParabolicC21Holder` on $\overline{Q_h}$ with an explicit Schauder bound in terms of `‖v‖`. -/
theorem memParabolicC21Holder_extrapolateSlab {α : ℝ≥0} (hα₀ : 0 < α) (hα₁ : α < 1)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {h : ℝ} (hh : 0 < h)
    (v : ParabolicC2HolderSpace α (EuclideanSpace ℝ (Fin n)) ℝ hh) :
    MemParabolicC21Holder (α : ℝ) Ω h (extrapolateSlab hh v) ∧
      parabolicC21HolderNorm (α : ℝ) Ω h (extrapolateSlab hh v) ≤
        (25 + 25 * (n : ℝ) + (n : ℝ) ^ 2) * ‖v‖ := by
  have hval_cyl : MemParabolicHolder (α : ℝ) Ω h (extrapolateSlab hh v) ∧
      parabolicHolderNorm (α : ℝ) Ω h (extrapolateSlab hh v) =
        ‖restrictToCyl α Ω hh (valueHolderL hα₁.le v)‖ :=
    memParabolicHolder_of_cylHolder hα₀ hα₁ (restrictToCyl α Ω hh (valueHolderL hα₁.le v))
      fun p ↦ by
        obtain ⟨_, ht⟩ := (mem_closure_parabolicCylinder_iff hh).mp p.2
        have hp : p.1 = ofCoords p.1.space p.1.time := (ofCoords_space_time p.1).symm
        have hmk : cylToSlab hh p = slabMk p.1.space ⟨p.1.time, ht⟩ :=
          Subtype.ext (ParabolicSpaceTime.ext (by rw [space_slabMk, coe_cylToSlab])
            (by rw [time_slabMk, coe_cylToSlab]))
        rw [restrictToCyl_apply, valueHolderL_apply, hmk]
        conv_lhs => rw [hp]
        exact extrapolateSlab_of_mem_Icc hh v p.1.space ht
  have hgrad_cyl : ∀ i : Fin n,
      MemParabolicHolder (α : ℝ) Ω h (fun p ↦ parabolicSpatialGrad (extrapolateSlab hh v) p i) ∧
        parabolicHolderNorm (α : ℝ) Ω h (fun p ↦ parabolicSpatialGrad (extrapolateSlab hh v) p i) =
          ‖restrictToCyl α Ω hh (HolderSpace.compLeftL (evalVecL i)
            (spatialFDerivHolderL hα₁.le v))‖ := fun i ↦
    memParabolicHolder_of_cylHolder hα₀ hα₁ _ fun p ↦ by
      obtain ⟨_, ht⟩ := (mem_closure_parabolicCylinder_iff hh).mp p.2
      have hp : p.1 = ofCoords p.1.space p.1.time := (ofCoords_space_time p.1).symm
      have hmk : cylToSlab hh p = slabMk p.1.space ⟨p.1.time, ht⟩ :=
        Subtype.ext (ParabolicSpaceTime.ext (by rw [space_slabMk, coe_cylToSlab])
          (by rw [time_slabMk, coe_cylToSlab]))
      rw [restrictToCyl_apply, HolderSpace.compLeftL_apply, spatialFDerivHolderL_apply,
        evalVecL, ContinuousLinearMap.apply_apply, hmk]
      conv_lhs => rw [hp]
      exact parabolicSpatialGrad_extrapolateSlab hh v p.1.space ht i
  have hsec_cyl : ∀ i j : Fin n,
      MemParabolicHolder (α : ℝ) Ω h (parabolicSpatialSecondPartial i j (extrapolateSlab hh v)) ∧
        parabolicHolderNorm (α : ℝ) Ω h (parabolicSpatialSecondPartial i j (extrapolateSlab hh v)) =
          ‖restrictToCyl α Ω hh (HolderSpace.compLeftL (evalMatL i j)
            (spatialSecondFDerivL v))‖ := fun i j ↦
    memParabolicHolder_of_cylHolder hα₀ hα₁ _ fun p ↦ by
      obtain ⟨_, ht⟩ := (mem_closure_parabolicCylinder_iff hh).mp p.2
      have hp : p.1 = ofCoords p.1.space p.1.time := (ofCoords_space_time p.1).symm
      have hmk : cylToSlab hh p = slabMk p.1.space ⟨p.1.time, ht⟩ :=
        Subtype.ext (ParabolicSpaceTime.ext (by rw [space_slabMk, coe_cylToSlab])
          (by rw [time_slabMk, coe_cylToSlab]))
      rw [restrictToCyl_apply, HolderSpace.compLeftL_apply, evalMatL,
        ContinuousLinearMap.comp_apply, evalVecL, ContinuousLinearMap.apply_apply,
        ContinuousLinearMap.apply_apply, hmk]
      conv_lhs => rw [hp]
      exact parabolicSpatialSecondPartial_extrapolateSlab hh v p.1.space ht i j
  have hdt_cyl : MemParabolicHolder (α : ℝ) Ω h (parabolicTimeDeriv (extrapolateSlab hh v)) ∧
      parabolicHolderNorm (α : ℝ) Ω h (parabolicTimeDeriv (extrapolateSlab hh v)) =
        ‖restrictToCyl α Ω hh (timeDerivL v)‖ :=
    memParabolicHolder_of_cylHolder hα₀ hα₁ (restrictToCyl α Ω hh (timeDerivL v)) fun p ↦ by
      obtain ⟨_, ht⟩ := (mem_closure_parabolicCylinder_iff hh).mp p.2
      have hp : p.1 = ofCoords p.1.space p.1.time := (ofCoords_space_time p.1).symm
      have hmk : cylToSlab hh p = slabMk p.1.space ⟨p.1.time, ht⟩ :=
        Subtype.ext (ParabolicSpaceTime.ext (by rw [space_slabMk, coe_cylToSlab])
          (by rw [time_slabMk, coe_cylToSlab]))
      rw [restrictToCyl_apply, hmk]
      conv_lhs => rw [hp]
      exact parabolicTimeDeriv_extrapolateSlab hh v p.1.space ht
  have hlow := norm_valueHolderL_add_norm_spatialFDerivHolderL_le_mul hα₁.le v
  have hval_b : parabolicHolderENorm (α : ℝ) Ω h (extrapolateSlab hh v) ≤
      ENNReal.ofReal (24 * ‖v‖) := by
    have h1 : parabolicHolderNorm (α : ℝ) Ω h (extrapolateSlab hh v) ≤ 24 * ‖v‖ := by
      rw [hval_cyl.2]
      have hr : ‖restrictToCyl α Ω hh (valueHolderL hα₁.le v)‖ ≤ ‖valueHolderL hα₁.le v‖ :=
        ((restrictToCyl α Ω hh).le_opNorm (valueHolderL hα₁.le v)).trans
          (mul_le_of_le_one_left (norm_nonneg _) (norm_restrictToCyl_le α Ω hh))
      linarith [norm_nonneg (spatialFDerivHolderL hα₁.le v)]
    rw [parabolicHolderNorm_apply] at h1
    rw [← ENNReal.ofReal_toReal (memParabolicHolder_iff.mp hval_cyl.1).2.2.2.ne]
    exact ENNReal.ofReal_le_ofReal h1
  have hgrad_b : ∀ i : Fin n,
      parabolicHolderENorm (α : ℝ) Ω h (fun p ↦ parabolicSpatialGrad (extrapolateSlab hh v) p i) ≤
        ENNReal.ofReal (24 * ‖v‖) := fun i ↦ by
    have h1 : parabolicHolderNorm (α : ℝ) Ω h
        (fun p ↦ parabolicSpatialGrad (extrapolateSlab hh v) p i) ≤ 24 * ‖v‖ := by
      rw [(hgrad_cyl i).2]
      have hr : ‖restrictToCyl α Ω hh
            (HolderSpace.compLeftL (evalVecL i) (spatialFDerivHolderL hα₁.le v))‖ ≤
          ‖HolderSpace.compLeftL (evalVecL i) (spatialFDerivHolderL hα₁.le v)‖ :=
        ((restrictToCyl α Ω hh).le_opNorm _).trans
          (mul_le_of_le_one_left (norm_nonneg _) (norm_restrictToCyl_le α Ω hh))
      have hl : ‖HolderSpace.compLeftL (evalVecL i) (spatialFDerivHolderL hα₁.le v)‖ ≤
          ‖spatialFDerivHolderL hα₁.le v‖ :=
        ((HolderSpace.compLeftL (evalVecL i)).le_opNorm _).trans
          (mul_le_of_le_one_left (norm_nonneg _)
            ((HolderSpace.norm_compLeftL_le (evalVecL i)).trans (norm_evalVecL_le i)))
      linarith [norm_nonneg (valueHolderL hα₁.le v)]
    rw [parabolicHolderNorm_apply] at h1
    rw [← ENNReal.ofReal_toReal (memParabolicHolder_iff.mp (hgrad_cyl i).1).2.2.2.ne]
    exact ENNReal.ofReal_le_ofReal h1
  have hgt_b : ∀ i : Fin n,
      parabolicGradTimeENorm (α : ℝ) Ω h i (extrapolateSlab hh v) ≤ ENNReal.ofReal ‖v‖ := fun i ↦
    (parabolicGradTimeENorm_extrapolateSlab_le hh i v).trans
      (ENNReal.ofReal_le_ofReal (norm_spatialSecondFDerivL_add_norm_timeDerivL_le v))
  have hsec_b : ∀ i j : Fin n,
      parabolicHolderENorm (α : ℝ) Ω h (parabolicSpatialSecondPartial i j (extrapolateSlab hh v)) ≤
        ENNReal.ofReal ‖v‖ := fun i j ↦ by
    have h1 : parabolicHolderNorm (α : ℝ) Ω h
        (parabolicSpatialSecondPartial i j (extrapolateSlab hh v)) ≤ ‖v‖ := by
      rw [(hsec_cyl i j).2]
      have hr : ‖restrictToCyl α Ω hh
            (HolderSpace.compLeftL (evalMatL i j) (spatialSecondFDerivL v))‖ ≤
          ‖HolderSpace.compLeftL (evalMatL i j) (spatialSecondFDerivL v)‖ :=
        ((restrictToCyl α Ω hh).le_opNorm _).trans
          (mul_le_of_le_one_left (norm_nonneg _) (norm_restrictToCyl_le α Ω hh))
      have hl : ‖HolderSpace.compLeftL (evalMatL i j) (spatialSecondFDerivL v)‖ ≤
          ‖spatialSecondFDerivL v‖ :=
        ((HolderSpace.compLeftL (evalMatL i j)).le_opNorm _).trans
          (mul_le_of_le_one_left (norm_nonneg _)
            ((HolderSpace.norm_compLeftL_le (evalMatL i j)).trans (norm_evalMatL_le i j)))
      exact hr.trans (hl.trans (norm_spatialSecondFDerivL_le v))
    rw [parabolicHolderNorm_apply] at h1
    rw [← ENNReal.ofReal_toReal (memParabolicHolder_iff.mp (hsec_cyl i j).1).2.2.2.ne]
    exact ENNReal.ofReal_le_ofReal h1
  have hdt_b : parabolicHolderENorm (α : ℝ) Ω h (parabolicTimeDeriv (extrapolateSlab hh v)) ≤
      ENNReal.ofReal ‖v‖ := by
    have h1 : parabolicHolderNorm (α : ℝ) Ω h
        (parabolicTimeDeriv (extrapolateSlab hh v)) ≤ ‖v‖ := by
      rw [hdt_cyl.2]
      have hr : ‖restrictToCyl α Ω hh (timeDerivL v)‖ ≤ ‖timeDerivL v‖ :=
        ((restrictToCyl α Ω hh).le_opNorm (timeDerivL v)).trans
          (mul_le_of_le_one_left (norm_nonneg _) (norm_restrictToCyl_le α Ω hh))
      exact hr.trans (norm_timeDerivL_le v)
    rw [parabolicHolderNorm_apply] at h1
    rw [← ENNReal.ofReal_toReal (memParabolicHolder_iff.mp hdt_cyl.1).2.2.2.ne]
    exact ENNReal.ofReal_le_ofReal h1
  have henorm : parabolicC21HolderENorm (α : ℝ) Ω h (extrapolateSlab hh v) ≤
      ENNReal.ofReal ((25 + 25 * (n : ℝ) + (n : ℝ) ^ 2) * ‖v‖) := by
    rw [parabolicC21HolderENorm_apply]
    have hsum1 : ∑ i : Fin n,
        (parabolicHolderENorm (α : ℝ) Ω h
          (fun p ↦ parabolicSpatialGrad (extrapolateSlab hh v) p i) +
          parabolicGradTimeENorm (α : ℝ) Ω h i (extrapolateSlab hh v)) ≤
        ENNReal.ofReal (25 * (n : ℝ) * ‖v‖) := by
      refine (Finset.sum_le_sum fun i _ ↦ add_le_add (hgrad_b i) (hgt_b i)).trans ?_
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, ← ENNReal.ofReal_add (by positivity)
        (norm_nonneg v), nsmul_eq_mul, ← ENNReal.ofReal_natCast,
        ← ENNReal.ofReal_mul (Nat.cast_nonneg n)]
      exact ENNReal.ofReal_le_ofReal (by ring_nf; rfl)
    have hsum2 : ∑ i : Fin n, ∑ j : Fin n,
        parabolicHolderENorm (α : ℝ) Ω h
          (parabolicSpatialSecondPartial i j (extrapolateSlab hh v)) ≤
        ENNReal.ofReal ((n : ℝ) ^ 2 * ‖v‖) := by
      refine (Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hsec_b i j).trans ?_
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg n)]
      exact ENNReal.ofReal_le_ofReal (by ring_nf; rfl)
    refine (add_le_add (add_le_add (add_le_add hval_b hsum1) hsum2) hdt_b).trans ?_
    rw [← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_add (by positivity) (norm_nonneg v)]
    exact ENNReal.ofReal_le_ofReal (by ring_nf; rfl)
  refine ⟨memParabolicC21Holder_iff.mpr ⟨hα₀, hα₁, hh,
    fun t ht ↦ contDiff_two_extrapolateSlab_slice hh v ht,
    fun x _ t ht ↦ (hasDerivAt_extrapolateSlab hh v x ⟨ht.1.le, ht.2⟩).differentiableAt,
    (memParabolicHolder_iff.mp hval_cyl.1).2.2.1,
    fun i ↦ (memParabolicHolder_iff.mp (hgrad_cyl i).1).2.2.1,
    fun i j ↦ (memParabolicHolder_iff.mp (hsec_cyl i j).1).2.2.1,
    (memParabolicHolder_iff.mp hdt_cyl.1).2.2.1,
    henorm.trans_lt ENNReal.ofReal_lt_top⟩, ?_⟩
  rw [parabolicC21HolderNorm_apply]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top henorm).trans
    (ENNReal.toReal_ofReal (by positivity)).le

/-- Subadditivity of `parabolicHolderENorm` under pointwise addition. -/
theorem parabolicHolderENorm_add_le {θ : ℝ} {Ω : Set (EuclideanSpace ℝ (Fin n))} {h : ℝ}
    (f g : ParabolicSpaceTime (EuclideanSpace ℝ (Fin n)) → ℝ) :
    parabolicHolderENorm θ Ω h (fun p ↦ f p + g p) ≤
      parabolicHolderENorm θ Ω h f + parabolicHolderENorm θ Ω h g := by
  rw [parabolicHolderENorm_apply, parabolicHolderENorm_apply, parabolicHolderENorm_apply]
  have h1 : (⨆ p ∈ closure (parabolicCylinder Ω h), ENNReal.ofReal |f p + g p|) ≤
      (⨆ p ∈ closure (parabolicCylinder Ω h), ENNReal.ofReal |f p|) +
        (⨆ p ∈ closure (parabolicCylinder Ω h), ENNReal.ofReal |g p|) := by
    refine iSup₂_le fun p hp ↦ ?_
    refine (ENNReal.ofReal_le_ofReal (abs_add_le _ _)).trans ?_
    rw [ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)]
    exact add_le_add (le_biSup (fun q ↦ ENNReal.ofReal |f q|) hp)
      (le_biSup (fun q ↦ ENNReal.ofReal |g q|) hp)
  have h2 : (⨆ p ∈ closure (parabolicCylinder Ω h),
        ⨆ q ∈ closure (parabolicCylinder Ω h) \ {p},
          ENNReal.ofReal (|(f p + g p) - (f q + g q)| / dist p q ^ θ)) ≤
      (⨆ p ∈ closure (parabolicCylinder Ω h),
        ⨆ q ∈ closure (parabolicCylinder Ω h) \ {p},
          ENNReal.ofReal (|f p - f q| / dist p q ^ θ)) +
      (⨆ p ∈ closure (parabolicCylinder Ω h),
        ⨆ q ∈ closure (parabolicCylinder Ω h) \ {p},
          ENNReal.ofReal (|g p - g q| / dist p q ^ θ)) := by
    refine iSup₂_le fun p hp ↦ iSup₂_le fun q hq ↦ ?_
    have htri : |(f p + g p) - (f q + g q)| / dist p q ^ θ ≤
        |f p - f q| / dist p q ^ θ + |g p - g q| / dist p q ^ θ := by
      rw [← add_div]
      refine div_le_div_of_nonneg_right ?_ (Real.rpow_nonneg dist_nonneg θ)
      have heq : (f p + g p) - (f q + g q) = (f p - f q) + (g p - g q) := by ring
      rw [heq]; exact abs_add_le _ _
    refine (ENNReal.ofReal_le_ofReal htri).trans ?_
    rw [ENNReal.ofReal_add (div_nonneg (abs_nonneg _) (Real.rpow_nonneg dist_nonneg _))
      (div_nonneg (abs_nonneg _) (Real.rpow_nonneg dist_nonneg _))]
    exact add_le_add
      ((le_biSup (fun q' ↦ ENNReal.ofReal (|f p - f q'| / dist p q' ^ θ)) hq).trans
        (le_biSup (fun p' ↦ ⨆ q' ∈ closure (parabolicCylinder Ω h) \ {p'},
          ENNReal.ofReal (|f p' - f q'| / dist p' q' ^ θ)) hp))
      ((le_biSup (fun q' ↦ ENNReal.ofReal (|g p - g q'| / dist p q' ^ θ)) hq).trans
        (le_biSup (fun p' ↦ ⨆ q' ∈ closure (parabolicCylinder Ω h) \ {p'},
          ENNReal.ofReal (|g p' - g q'| / dist p' q' ^ θ)) hp))
  calc _ ≤ ((⨆ p ∈ closure (parabolicCylinder Ω h), ENNReal.ofReal |f p|) +
            (⨆ p ∈ closure (parabolicCylinder Ω h), ENNReal.ofReal |g p|)) +
          ((⨆ p ∈ closure (parabolicCylinder Ω h),
              ⨆ q ∈ closure (parabolicCylinder Ω h) \ {p},
                ENNReal.ofReal (|f p - f q| / dist p q ^ θ)) +
            (⨆ p ∈ closure (parabolicCylinder Ω h),
              ⨆ q ∈ closure (parabolicCylinder Ω h) \ {p},
                ENNReal.ofReal (|g p - g q| / dist p q ^ θ))) := add_le_add h1 h2
    _ = _ := by ac_rfl

/-- Adding a static initial datum $u_0 \in C^{2,\alpha}(\overline{\Omega})$ to a
$C^{2+\alpha, 1+\alpha/2}(\overline{Q_h})$ function preserves `MemParabolicC21Holder` with
additive Schauder norm bound. -/
theorem memParabolicC21Holder_static_add {θ : ℝ} {Ω : Set (EuclideanSpace ℝ (Fin n))} {h : ℝ}
    {u₀ : EuclideanSpace ℝ (Fin n) → ℝ}
    {w : ParabolicSpaceTime (EuclideanSpace ℝ (Fin n)) → ℝ}
    (hu₀ : MemSpatialC2Holder θ Ω u₀)
    (hw : MemParabolicC21Holder θ Ω h w)
    (hw_diff : ∀ x ∈ closure Ω, ∀ t ∈ Icc (0 : ℝ) h,
      DifferentiableAt ℝ (fun s ↦ w (ofCoords x s)) t) :
    MemParabolicC21Holder θ Ω h (fun p ↦ u₀ p.space + w p) ∧
      parabolicC21HolderNorm θ Ω h (fun p ↦ u₀ p.space + w p) ≤
        spatialC2HolderNorm θ Ω u₀ + parabolicC21HolderNorm θ Ω h w := by
  obtain ⟨hθ0, hθ1, hu₀_c2, hu₀_lt⟩ := memSpatialC2Holder_iff.mp hu₀
  obtain ⟨_, _, hh, hw_c2, _, hw_cont, hw_gcont, hw_scont, hw_tcont, hw_lt⟩ :=
    memParabolicC21Holder_iff.mp hw
  have hu₀_c2' : ContDiff ℝ ((1 : ℕ) + 1) u₀ := by
    rwa [show ((1 : ℕ) + 1 : WithTop ℕ∞) = 2 by norm_num]
  have hw_c2' : ∀ t ∈ Icc (0 : ℝ) h, ContDiff ℝ ((1 : ℕ) + 1) (fun y ↦ w (ofCoords y t)) :=
    fun t ht ↦ by
      rw [show ((1 : ℕ) + 1 : WithTop ℕ∞) = 2 by norm_num]
      exact hw_c2 t ht
  have hgrad_eq : ∀ p ∈ closure (parabolicCylinder Ω h), ∀ i : Fin n,
      parabolicSpatialGrad (fun q ↦ u₀ q.space + w q) p i =
        gradient u₀ p.space i + parabolicSpatialGrad w p i := fun p hp i ↦ by
    have ht := ((mem_closure_parabolicCylinder_iff hh).mp hp).2
    rw [parabolicSpatialGrad_apply, parabolicSpatialGrad_apply, gradient_apply_eq_fderiv,
      gradient_apply_eq_fderiv, gradient_apply_eq_fderiv]
    have hfun : (fun y ↦ u₀ (ofCoords y p.time).space + w (ofCoords y p.time)) =
        fun y ↦ u₀ y + w (ofCoords y p.time) := by funext y; simp
    rw [hfun, fderiv_fun_add (hu₀_c2.differentiable (by norm_num) p.space)
      ((hw_c2 p.time ht).differentiable (by norm_num) p.space), _root_.add_apply]
  have hsec_eq : ∀ p ∈ closure (parabolicCylinder Ω h), ∀ i j : Fin n,
      parabolicSpatialSecondPartial i j (fun q ↦ u₀ q.space + w q) p =
        spatialSecondPartial i j u₀ p.space + parabolicSpatialSecondPartial i j w p :=
    fun p hp i j ↦ by
      have ht := ((mem_closure_parabolicCylinder_iff hh).mp hp).2
      rw [parabolicSpatialSecondPartial_apply, parabolicSpatialSecondPartial_apply,
        spatialSecondPartial_apply, spatialSecondPartial_apply, spatialSecondPartial_apply]
      have hfun : (fun y ↦ gradient (fun z ↦ u₀ (ofCoords z p.time).space +
            w (ofCoords z p.time)) y j) =
          fun y ↦ gradient u₀ y j + gradient (fun z ↦ w (ofCoords z p.time)) y j := by
        funext y
        rw [gradient_apply_eq_fderiv, gradient_apply_eq_fderiv, gradient_apply_eq_fderiv]
        have h1 : (fun z ↦ u₀ (ofCoords z p.time).space + w (ofCoords z p.time)) =
            fun z ↦ u₀ z + w (ofCoords z p.time) := by funext z; simp
        rw [h1, fderiv_fun_add (hu₀_c2.differentiable (by norm_num) y)
          ((hw_c2 p.time ht).differentiable (by norm_num) y), _root_.add_apply]
      rw [hfun]
      have hd1 : DifferentiableAt ℝ (fun y ↦ gradient u₀ y j) p.space :=
        (EuclideanSpace.proj (𝕜 := ℝ) j).differentiableAt.comp p.space
          ((contDiff_gradient hu₀_c2').differentiable one_ne_zero p.space)
      have hd2 : DifferentiableAt ℝ (fun y ↦ gradient (fun z ↦ w (ofCoords z p.time)) y j)
          p.space :=
        (EuclideanSpace.proj (𝕜 := ℝ) j).differentiableAt.comp p.space
          ((contDiff_gradient (hw_c2' p.time ht)).differentiable one_ne_zero p.space)
      rw [fderiv_fun_add hd1 hd2, _root_.add_apply]
  have hdt_eq : ∀ p ∈ closure (parabolicCylinder Ω h),
      parabolicTimeDeriv (fun q ↦ u₀ q.space + w q) p = parabolicTimeDeriv w p := fun p hp ↦ by
    obtain ⟨hx, ht⟩ := (mem_closure_parabolicCylinder_iff hh).mp hp
    rw [parabolicTimeDeriv_apply, parabolicTimeDeriv_apply]
    have hfun : (fun s ↦ u₀ (ofCoords p.space s).space + w (ofCoords p.space s)) =
        fun s ↦ u₀ p.space + w (ofCoords p.space s) := by funext s; simp
    rw [hfun]
    have h1 := ((hasDerivAt_const p.time (u₀ p.space)).fun_add
      (hw_diff p.space hx p.time ht).hasDerivAt).deriv
    simp only [zero_add] at h1
    exact h1
  have hholder_congr : ∀ {f₁ f₂ : ParabolicSpaceTime (EuclideanSpace ℝ (Fin n)) → ℝ},
      EqOn f₁ f₂ (closure (parabolicCylinder Ω h)) →
      parabolicHolderENorm θ Ω h f₁ = parabolicHolderENorm θ Ω h f₂ := fun hEq ↦ by
    rw [parabolicHolderENorm_apply, parabolicHolderENorm_apply]
    congr 1
    · refine iSup_congr fun p ↦ iSup_congr fun hp ↦ by rw [hEq hp]
    · refine iSup_congr fun p ↦ iSup_congr fun hp ↦ iSup_congr fun q ↦ iSup_congr fun hq ↦ by
        rw [hEq hp, hEq hq.1]
  have hgt_eq : ∀ i : Fin n,
      parabolicGradTimeENorm θ Ω h i (fun q ↦ u₀ q.space + w q) =
        parabolicGradTimeENorm θ Ω h i w := fun i ↦ by
    rw [parabolicGradTimeENorm_apply, parabolicGradTimeENorm_apply]
    refine iSup_congr fun x ↦ iSup_congr fun hx ↦ iSup_congr fun t ↦ iSup_congr fun ht ↦
      iSup_congr fun s ↦ iSup_congr fun hs ↦ ?_
    have hpt : ofCoords x t ∈ closure (parabolicCylinder Ω h) :=
      (mem_closure_parabolicCylinder_iff hh).mpr ⟨by simpa using hx, by simpa using ht⟩
    have hps : ofCoords x s ∈ closure (parabolicCylinder Ω h) :=
      (mem_closure_parabolicCylinder_iff hh).mpr ⟨by simpa using hx, by simpa using hs.1⟩
    rw [hgrad_eq _ hpt i, hgrad_eq _ hps i, space_ofCoords, space_ofCoords,
      add_sub_add_left_eq_sub]
  have henorm : parabolicC21HolderENorm θ Ω h (fun q ↦ u₀ q.space + w q) ≤
      spatialC2HolderENorm θ Ω u₀ + parabolicC21HolderENorm θ Ω h w := by
    rw [parabolicC21HolderENorm_apply, spatialC2HolderENorm_apply, parabolicC21HolderENorm_apply]
    have hv : parabolicHolderENorm θ Ω h (fun q ↦ u₀ q.space + w q) ≤
        spatialHolderENorm θ Ω u₀ + parabolicHolderENorm θ Ω h w :=
      (parabolicHolderENorm_add_le (fun q ↦ u₀ q.space) w).trans
        (add_le_add (parabolicHolderENorm_static_le hθ0.le hh u₀) le_rfl)
    have hg : ∑ i : Fin n,
          (parabolicHolderENorm θ Ω h
              (fun p ↦ parabolicSpatialGrad (fun q ↦ u₀ q.space + w q) p i) +
            parabolicGradTimeENorm θ Ω h i (fun q ↦ u₀ q.space + w q)) ≤
        (∑ i : Fin n, spatialHolderENorm θ Ω (fun x ↦ gradient u₀ x i)) +
          ∑ i : Fin n, (parabolicHolderENorm θ Ω h (fun p ↦ parabolicSpatialGrad w p i) +
            parabolicGradTimeENorm θ Ω h i w) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      rw [hgt_eq i, hholder_congr (fun p hp ↦ hgrad_eq p hp i)]
      have h1 : parabolicHolderENorm θ Ω h
          (fun p ↦ gradient u₀ p.space i + parabolicSpatialGrad w p i) ≤
          spatialHolderENorm θ Ω (fun x ↦ gradient u₀ x i) +
            parabolicHolderENorm θ Ω h (fun p ↦ parabolicSpatialGrad w p i) :=
        (parabolicHolderENorm_add_le (fun p ↦ gradient u₀ p.space i)
          (fun p ↦ parabolicSpatialGrad w p i)).trans
            (add_le_add (parabolicHolderENorm_static_le hθ0.le hh (fun x ↦ gradient u₀ x i)) le_rfl)
      calc _ ≤ (spatialHolderENorm θ Ω (fun x ↦ gradient u₀ x i) +
              parabolicHolderENorm θ Ω h (fun p ↦ parabolicSpatialGrad w p i)) +
              parabolicGradTimeENorm θ Ω h i w := add_le_add h1 le_rfl
        _ = _ := by ac_rfl
    have hs : ∑ i : Fin n, ∑ j : Fin n,
          parabolicHolderENorm θ Ω h
            (parabolicSpatialSecondPartial i j (fun q ↦ u₀ q.space + w q)) ≤
        (∑ i : Fin n, ∑ j : Fin n, spatialHolderENorm θ Ω (spatialSecondPartial i j u₀)) +
          ∑ i : Fin n, ∑ j : Fin n,
            parabolicHolderENorm θ Ω h (parabolicSpatialSecondPartial i j w) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun j _ ↦ ?_
      rw [hholder_congr (fun p hp ↦ hsec_eq p hp i j)]
      exact (parabolicHolderENorm_add_le (fun p ↦ spatialSecondPartial i j u₀ p.space)
        (parabolicSpatialSecondPartial i j w)).trans
          (add_le_add (parabolicHolderENorm_static_le hθ0.le hh (spatialSecondPartial i j u₀))
            le_rfl)
    have hdt : parabolicHolderENorm θ Ω h (parabolicTimeDeriv (fun q ↦ u₀ q.space + w q)) =
        parabolicHolderENorm θ Ω h (parabolicTimeDeriv w) :=
      hholder_congr hdt_eq
    rw [hdt]
    calc _ ≤ (spatialHolderENorm θ Ω u₀ + parabolicHolderENorm θ Ω h w) +
            ((∑ i : Fin n, spatialHolderENorm θ Ω (fun x ↦ gradient u₀ x i)) +
              ∑ i : Fin n, (parabolicHolderENorm θ Ω h (fun p ↦ parabolicSpatialGrad w p i) +
                parabolicGradTimeENorm θ Ω h i w)) +
            ((∑ i : Fin n, ∑ j : Fin n, spatialHolderENorm θ Ω (spatialSecondPartial i j u₀)) +
              ∑ i : Fin n, ∑ j : Fin n,
                parabolicHolderENorm θ Ω h (parabolicSpatialSecondPartial i j w)) +
            parabolicHolderENorm θ Ω h (parabolicTimeDeriv w) :=
          add_le_add (add_le_add (add_le_add hv hg) hs) le_rfl
      _ = _ := by ac_rfl
  have hcont_u0 : ContinuousOn (fun p : ParabolicSpaceTime (EuclideanSpace ℝ (Fin n)) ↦ u₀ p.space)
      (closure (parabolicCylinder Ω h)) :=
    (hu₀_c2.continuous.comp continuous_space).continuousOn
  have hcont_g : ∀ i : Fin n, ContinuousOn
      (fun p ↦ parabolicSpatialGrad (fun q ↦ u₀ q.space + w q) p i)
      (closure (parabolicCylinder Ω h)) := fun i ↦
    ((((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp
      (contDiff_gradient hu₀_c2').continuous).comp continuous_space).continuousOn.add
        (hw_gcont i)).congr (fun p hp ↦ hgrad_eq p hp i)
  have hcont_s : ∀ i j : Fin n, ContinuousOn
      (parabolicSpatialSecondPartial i j (fun q ↦ u₀ q.space + w q))
      (closure (parabolicCylinder Ω h)) := fun i j ↦ by
    have hcd1 : ContDiff ℝ 1 (fun y ↦ gradient u₀ y j) :=
      (EuclideanSpace.proj (𝕜 := ℝ) j).contDiff.comp (contDiff_gradient hu₀_c2')
    have hsc : Continuous (spatialSecondPartial i j u₀) := by
      have hfun : spatialSecondPartial i j u₀ =
          fun x ↦ ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single i 1)
            (fderiv ℝ (fun y ↦ gradient u₀ y j) x) :=
        funext fun x ↦ spatialSecondPartial_apply i j u₀ x
      rw [hfun]
      exact (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single i 1)).continuous.comp
        (hcd1.continuous_fderiv one_ne_zero)
    exact ((hsc.comp continuous_space).continuousOn.add (hw_scont i j)).congr
      (fun p hp ↦ hsec_eq p hp i j)
  have hcont_t : ContinuousOn (parabolicTimeDeriv (fun q ↦ u₀ q.space + w q))
      (closure (parabolicCylinder Ω h)) :=
    hw_tcont.congr hdt_eq
  refine ⟨memParabolicC21Holder_iff.mpr ⟨hθ0, hθ1, hh,
    fun t ht ↦ by
      have hfun : (fun x ↦ u₀ (ofCoords x t).space + w (ofCoords x t)) =
          fun x ↦ u₀ x + w (ofCoords x t) := by funext x; simp
      rw [hfun]; exact hu₀_c2.add (hw_c2 t ht),
    fun x hx t ht ↦ by
      have hfun : (fun s ↦ u₀ (ofCoords x s).space + w (ofCoords x s)) =
          fun s ↦ u₀ x + w (ofCoords x s) := by funext s; simp
      rw [hfun]; exact (differentiableAt_const _).add (hw_diff x hx t ⟨ht.1.le, ht.2⟩),
    hcont_u0.add hw_cont, hcont_g, hcont_s, hcont_t,
    henorm.trans_lt (ENNReal.add_lt_top.mpr ⟨hu₀_lt, hw_lt⟩)⟩, ?_⟩
  rw [parabolicC21HolderNorm_apply, spatialC2HolderNorm_apply, parabolicC21HolderNorm_apply,
    ← ENNReal.toReal_add hu₀_lt.ne hw_lt.ne]
  exact ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hu₀_lt.ne, hw_lt.ne⟩) henorm

/-- Spatial $C^{2,\theta}(\overline{\Omega})$ regularity and norm bound for every time slice
$x \mapsto u(x, t)$ ($t \in [0, T]$) of a `MemParabolicC21Holder` function. -/
theorem memSpatialC2Holder_slice_of_memParabolicC21Holder {θ T : ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {u : ParabolicSpaceTime (EuclideanSpace ℝ (Fin n)) → ℝ}
    (hu : MemParabolicC21Holder θ Ω T u) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) :
    MemSpatialC2Holder θ Ω (fun x ↦ u (ofCoords x t)) ∧
      spatialC2HolderNorm θ Ω (fun x ↦ u (ofCoords x t)) ≤
        parabolicC21HolderNorm θ Ω T u := by
  obtain ⟨hθ0, hθ1, hT, hc2, _, _, _, _, _, hlt⟩ := memParabolicC21Holder_iff.mp hu
  have hslice_le : ∀ (G : ParabolicSpaceTime (EuclideanSpace ℝ (Fin n)) → ℝ),
      spatialHolderENorm θ Ω (fun x ↦ G (ofCoords x t)) ≤ parabolicHolderENorm θ Ω T G := by
    intro G
    rw [spatialHolderENorm_apply, spatialC0ENorm_apply, parabolicHolderENorm_apply]
    refine add_le_add ?_ ?_
    · refine iSup₂_le fun x hx ↦ ?_
      have hp : ofCoords x t ∈ closure (parabolicCylinder Ω T) :=
        (mem_closure_parabolicCylinder_iff hT).mpr ⟨by simpa using hx, by simpa using ht⟩
      exact le_biSup (fun p ↦ ENNReal.ofReal |G p|) hp
    · refine iSup₂_le fun x hx ↦ iSup₂_le fun y hy ↦ ?_
      have hp : ofCoords x t ∈ closure (parabolicCylinder Ω T) :=
        (mem_closure_parabolicCylinder_iff hT).mpr ⟨by simpa using hx, by simpa using ht⟩
      have hq : ofCoords y t ∈ closure (parabolicCylinder Ω T) :=
        (mem_closure_parabolicCylinder_iff hT).mpr ⟨by simpa using hy.1, by simpa using ht⟩
      have hne : ofCoords y t ≠ ofCoords x t := fun heq ↦ hy.2 (by
        have hsp := congrArg ParabolicSpaceTime.space heq
        simpa using hsp)
      have hdist : dist (ofCoords x t) (ofCoords y t) = ‖x - y‖ := by
        rw [dist_ofCoords_ofCoords_same_time, dist_eq_norm]
      rw [← hdist]
      exact (le_biSup (fun q' ↦ ENNReal.ofReal (|G (ofCoords x t) - G q'| /
          dist (ofCoords x t) q' ^ θ)) (s := closure (parabolicCylinder Ω T) \ {ofCoords x t})
          ⟨hq, hne⟩).trans
        (le_biSup (fun p' ↦ ⨆ q' ∈ closure (parabolicCylinder Ω T) \ {p'},
          ENNReal.ofReal (|G p' - G q'| / dist p' q' ^ θ)) hp)
  have henorm : spatialC2HolderENorm θ Ω (fun x ↦ u (ofCoords x t)) ≤
      parabolicC21HolderENorm θ Ω T u := by
    rw [spatialC2HolderENorm_apply, parabolicC21HolderENorm_apply]
    have h1 := hslice_le u
    have h2 : ∑ i : Fin n,
          spatialHolderENorm θ Ω (fun x ↦ gradient (fun y ↦ u (ofCoords y t)) x i) ≤
        ∑ i : Fin n, (parabolicHolderENorm θ Ω T (fun p ↦ parabolicSpatialGrad u p i) +
          parabolicGradTimeENorm θ Ω T i u) :=
      Finset.sum_le_sum fun i _ ↦ by
        have hfun : (fun x ↦ gradient (fun y ↦ u (ofCoords y t)) x i) =
            fun x ↦ parabolicSpatialGrad u (ofCoords x t) i := by
          funext x; rw [parabolicSpatialGrad_apply, space_ofCoords, time_ofCoords]
        rw [hfun]
        exact (hslice_le (fun p ↦ parabolicSpatialGrad u p i)).trans le_self_add
    have h3 : ∑ i : Fin n, ∑ j : Fin n,
          spatialHolderENorm θ Ω (spatialSecondPartial i j (fun y ↦ u (ofCoords y t))) ≤
        ∑ i : Fin n, ∑ j : Fin n,
          parabolicHolderENorm θ Ω T (parabolicSpatialSecondPartial i j u) :=
      Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ by
        have hfun : spatialSecondPartial i j (fun y ↦ u (ofCoords y t)) =
            fun x ↦ parabolicSpatialSecondPartial i j u (ofCoords x t) := by
          funext x; rw [parabolicSpatialSecondPartial_apply, space_ofCoords, time_ofCoords]
        rw [hfun]
        exact hslice_le (parabolicSpatialSecondPartial i j u)
    exact (add_le_add (add_le_add h1 h2) h3).trans le_self_add
  refine ⟨memSpatialC2Holder_iff.mpr ⟨hθ0, hθ1, hc2 t ht, henorm.trans_lt hlt⟩, ?_⟩
  rw [spatialC2HolderNorm_apply, parabolicC21HolderNorm_apply]
  exact ENNReal.toReal_mono hlt.ne henorm

end SlabExtrapolation

end TauCeti.PDE

end
