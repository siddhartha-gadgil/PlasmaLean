/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingControlDerivative

/-! # Separation by smooth periodic tests for the area-weighted pairing -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.CoilControl.SmoothBoundary
open Set Filter Topology Fields MeasureTheory Real Metric
open Forms Construction.Flow Construction.Flow.Persist
open scoped ContDiff

theorem weightedRow_comm (i : CurvedFace) (h r : AnglePoint → ℝ) :
    weightedRow i h r = weightedRow i r h := by
  unfold weightedRow
  apply integral_congr_ae
  filter_upwards with q
  ring

private theorem cell_zero_of_nonneg {f : AnglePoint → ℝ} (cf : Continuous f)
    (nonneg : ∀ q ∈ angularCell, 0 ≤ f q) (e : (∫ q, f q ∂cellMeasure) = 0) :
    ∀ q ∈ angularCell, f q = 0 := by
  have m : cellMeasure = (volume : Measure AnglePoint).restrict angularCell := by
    rw [cellMeasure,Measure.restrict_congr_set Ioc_ae_eq_Icc,Measure.prod_restrict,
      Measure.volume_eq_prod ℝ ℝ]
    rfl
  have ae : ∀ᵐ q ∂cellMeasure, 0 ≤ f q := by
    rw [m]
    exact (ae_restrict_mem (measurableSet_Icc.prod measurableSet_Icc)).mono nonneg
  have zero := (integral_eq_zero_iff_of_nonneg_ae ae (cell_integrable cf)).mp e
  rw [m] at zero
  exact Measure.eqOn_of_ae_eq zero cf.continuousOn continuousOn_const (by
    rw [angularCell,interior_prod_eq,interior_Icc,closure_prod_eq,closure_Ioo two_pi_pos.ne])

/-- If the residual is nonzero at a point, pull back a smooth ambient bump
supported away from all points of opposite sign. This gives periodic tests
even across the seams of the angular cell. -/
theorem weightedRow_test (i : CurvedFace) {r : AnglePoint → ℝ}
    (cr : Continuous r) (pr : Periodic r)
    (van : ∀ h : AnglePoint → ℝ, ContDiff ℝ ∞ h → Periodic h → weightedRow i h r = 0) :
    r = 0 := by
  let K := i.toTestFace.map
  have ck : Continuous K := i.ak.continuous
  have desc := i.descends pr.first pr.second
  funext z
  obtain ⟨q,hq,eq⟩ := i.tube_cell 0 z
  have same : K q = K z := by simpa [K,CurvedFace.tube,CurvedFace.ray] using eq
  change r z = 0
  rw [← desc q z same]
  by_contra ne
  let S := angularCell ∩ {p | r q * r p ≤ 0}
  have cs : IsCompact S :=
    (show IsCompact angularCell from isCompact_Icc.prod isCompact_Icc).inter_right
      (isClosed_le (continuous_const.mul cr) continuous_const)
  have sep : K q ∈ (K '' S)ᶜ := by
    rintro ⟨p,hp,e⟩
    have bad : r q * r p ≤ 0 := hp.2
    rw [desc p q e] at bad
    exact (mul_self_pos.mpr ne).not_ge bad
  obtain ⟨δ,pδ,ball⟩ := isOpen_iff.mp (cs.image ck).isClosed.isOpen_compl (K q) sep
  let b : ContDiffBump (K q) := ⟨δ/2,δ,half_pos pδ,half_lt_self pδ⟩
  let h : AnglePoint → ℝ := fun p => r q * b (K p)
  have ch : ContDiff ℝ ∞ h := contDiff_const.mul (b.contDiff.comp i.ak.contDiff)
  have ph : Periodic h := by
    constructor
    · intro x y
      have e : K (x+2*π,y) = K (x,y) := by
        simpa [K,TestFace.map] using i.emb.periodicTorus.torusMap_add_θ (x,y)
      simp only [h,e]
    · intro x y
      have e : K (x,y+2*π) = K (x,y) := by
        simpa [K,TestFace.map] using i.emb.periodicTorus.torusMap_add_φ (x,y)
      simp only [h,e]
  have ca : Continuous i.area := jac_cont i.toClockFace
  have nonneg (p) (hp : p ∈ angularCell) : 0 ≤ i.area p * h p * r p := by
    rw [show i.area p * h p * r p = i.area p * b (K p) * (r q * r p) by unfold h; ring]
    by_cases e : b (K p) = 0
    · simp [e]
    have pos : 0 < r q * r p := by
      by_contra! bad
      have m : K p ∈ Metric.ball (K q) δ := b.support_eq.subset e
      exact ball m ⟨p,⟨hp,bad⟩,rfl⟩
    exact mul_nonneg (mul_nonneg (jac_positive i.toClockFace p).le b.nonneg) pos.le
  have zero := cell_zero_of_nonneg ((ca.mul ch.continuous).mul cr) nonneg (van h ch ph) q hq
  change i.area q * (r q * b (K q)) * r q = 0 at zero
  rw [b.one_of_mem_closedBall (mem_closedBall_self b.rIn_pos.le),mul_one] at zero
  exact mul_ne_zero (mul_ne_zero (jac_positive i.toClockFace q).ne' ne) ne zero

end PlasmaLean.Circular.CoilControl.SmoothBoundary
