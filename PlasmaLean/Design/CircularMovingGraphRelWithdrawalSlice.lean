/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelWithdrawalObservation
public import PlasmaLean.Design.CircularMovingGraphRelHeatMeter
public import PlasmaLean.Design.CircularMovingGraphRelSpatialAfterReleasePhase
public import PlasmaLean.Design.CircularMovingGraphRelSpatialConductionPlanarTubeSupport

/-! # A uniform slice estimate on a finite physical vessel -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Bath.Burn Bath.Burn.Rel Rel.Mild CoilControl
open Rel.Kernel.Local.Reaction (Parameters)
open Rel.Transfer (Sensors)
open Fields MeasureTheory Set Filter Topology Metric Flight Flight.Species
open Pulse Cuts PhaseData
open Burn.Operating hiding I Layer SpatialLedger SpatialErrors


open Spatial Stress Forms Contract Design.RationalStellarator PolynomialField
open Rel.Kernel Vacuum Bath.Burn.Retain MeteredRun
open scoped NNReal RealInnerProductSpace
open scoped ContDiff ENNReal


namespace Withdrawal
open PhotonCost Conduction Rel.Transfer Rel.Kernel.Local.Reaction Planar.Kinetic Column MaxwellGroup

/-- A bounded observation is constant on each bulk region up to a
single exceptional set. No regularity of the interfaces is needed. -/
theorem slice_estimate {V I O bad : Set Space} {f : Space → ℝ} {X Y K : ℝ}
    (fv : volume V ≠ ⊤) (mi : MeasurableSet I) (mo : MeasurableSet O)
    (mb : MeasurableSet bad) (fb : volume bad ≠ ⊤) (io : I ⊆ O) (ov : O ⊆ V)
    (mf : Measurable f) (bf : ∀ z, ‖f z‖ ≤ K) (bx : ‖X‖ ≤ K) (by' : ‖Y‖ ≤ K)
    (agree : ∀ᵐ z, z ∉ bad → SI.System.Split I O (f z = X) (f z = Y) (f z = 0) z) :
    |(∫ z in V, f z) - (volume.real I * X + volume.real (O \ I) * Y)| ≤
      3*K * volume.real bad := by
  let i := I.indicator (fun _ => X)
  let o := (O \ I).indicator (fun _ => Y)
  have ai : IntegrableOn i V := (integrableOn_const fv).indicator mi
  have ao : IntegrableOn o V := (integrableOn_const fv).indicator (mo.diff mi)
  have af : IntegrableOn f V :=
    (integrableOn_const fv).mono' mf.aestronglyMeasurable (ae_of_all _ bf)
  have e : ∀ᵐ z ∂(volume.restrict V),
      f z - (i z + o z) = bad.indicator (fun z => f z - (i z + o z)) z := by
    filter_upwards [ae_restrict_of_ae agree] with z h
    by_cases b : z ∈ bad
    · rw [indicator_of_mem b]
    rw [indicator_of_notMem b]
    specialize h b
    by_cases j : z ∈ I
    · simp [i,o,h.first j,j]
    by_cases k : z ∈ O
    · simp [i,o,h.second k j,j,k]
    simp [i,o,h.outside k,j,k]
  have n (z : Space) : ‖f z - (i z + o z)‖ ≤ 3*K := by
    have bi : ‖i z‖ ≤ K := by
      by_cases a : z ∈ I
      · simpa [i,a] using bx
      simpa [i,a] using (norm_nonneg X).trans bx
    have bo : ‖o z‖ ≤ K := by
      by_cases a : z ∈ O \ I
      · simpa only [o,indicator_of_mem a] using by'
      simpa only [o,indicator_of_notMem a,norm_zero] using (norm_nonneg Y).trans by'
    exact (norm_sub_le ..).trans ((add_le_add (bf z)
      ((norm_add_le ..).trans (add_le_add bi bo))).trans_eq (by ring))
  have b : volume (V ∩ bad) < ⊤ := measure_lt_top_mono inter_subset_right (lt_top_iff_ne_top.mpr fb)
  have l := norm_setIntegral_le_of_norm_le_const (f := fun z => f z - (i z + o z))
    b (fun z _ => n z)
  rw [← setIntegral_indicator mb,← integral_congr_ae e,integral_sub af (show Integrable (fun z => i z + o z) (volume.restrict V) from ai.add ao),
    integral_add ai ao,Real.norm_eq_abs] at l
  unfold i o at l
  rw [setIntegral_indicator mi,setIntegral_indicator (mo.diff mi),
    Set.inter_eq_right.mpr (io.trans ov), Set.inter_eq_right.mpr (sdiff_subset.trans ov),
    setIntegral_const,setIntegral_const,smul_eq_mul,smul_eq_mul] at l
  exact l.trans (mul_le_mul_of_nonneg_left (measureReal_mono inter_subset_right fb)
    (mul_nonneg (by norm_num) ((norm_nonneg X).trans bx)))

end Withdrawal
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
