/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelStressObstructionTensor

/-! # Positivity of charged stress and the vacuum test -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Bath.Burn Bath.Burn.Rel Rel.Mild CoilControl
open Rel.Kernel.Local.Reaction (Parameters)
open Rel.Transfer (Sensors)
open Fields MeasureTheory Set Filter Topology Metric Flight Flight.Species
open Pulse Cuts PhaseData
open Burn.Operating hiding I Layer SpatialLedger SpatialErrors

open Rel.Kernel Rel.Kernel.Local.Reaction Spatial
open scoped RealInnerProductSpace ContDiff NNReal ENNReal

namespace StressObstruction

open MeteredRun Planar.Kinetic
variable {P : Parameters} {M L : ℝ} {u : Cell} {X : Space}

/-- A relativistic momentum test is a positive multiple of a square. -/
theorem diagonal (i : Fin 6) (X p : Space) :
    stressTest (masses i) X X p =
      (Capped.shellEnergy (masses i) p)⁻¹ * ⟪X,p⟫^2 := by
  rw [stressTest,← SI.v_eq,Capped.speedField,real_inner_smul_right]
  ring

/-- A positive momentum in the component seen by a fixed sensor occurs
away from its single transverse null plane. -/
theorem positive (i : Fin 6) (h : X ≠ 0) :
    ∀ᵐ p, 0 < stressTest (masses i) X X p := by
  filter_upwards [PlanarCap.nonzero_ae X 0 h] with p hp
  rw [zero_add] at hp
  rw [diagonal]
  exact mul_pos (inv_pos.mpr (Capped.shell_pos (masses_pos i) p)) (sq_pos_of_ne_zero hp)

/-- Weighting one slot by a continuous function is integrable on its cap. -/
theorem on_cap (a : Packed P M L u) (i : Fin 6) {f : Space → ℝ} (c : Continuous f) :
    IntegrableOn (fun p => u (i,p) * f p) (closedBall (0:Space) L) := by
  refine ((c.norm.continuousOn.integrableOn_compact (isCompact_closedBall _ _)).const_mul M).mono'
    (((Sample.slot_meas u i).mul c.aestronglyMeasurable).restrict) ?_
  filter_upwards [ae_restrict_of_ae (species_ae a.box i)] with p hp
  rw [norm_mul,Real.norm_of_nonneg hp.1]
  exact mul_le_mul_of_nonneg_right hp.2 (norm_nonneg _)

/-- Restriction to the common cap leaves the tensor component unchanged. -/
theorem cap_eq (a : Packed P M L u) (i : Fin 6) (X Y : Space) :
    component i u X Y =
      ∫ p in closedBall (0:Space) L, u (i,p) * stressTest (masses i) X Y p := by
  rw [component_eq]
  symm
  apply setIntegral_eq_integral_of_ae_compl_eq_zero
  filter_upwards [species_ae a.support i] with p hp h
  rw [hp h,zero_mul]

/-- Each species has a nonnegative diagonal in every direction. -/
theorem nonneg (a : Packed P M L u) (i : Fin 6) (X : Space) : 0 ≤ component i u X X := by
  rw [component_eq]
  apply integral_nonneg_of_ae
  filter_upwards [species_ae a.box i] with p hp
  rw [diagonal]
  exact mul_nonneg hp.1 (mul_nonneg (inv_nonneg.mpr
    (Capped.shell_pos (masses_pos i) p).le) (sq_nonneg _))

/-- Zero directional pressure excludes any occupied charged momentum in
this species, because its distribution is a density in three dimensions. -/
theorem vacuum (a : Packed P M L u) (i : Fin 6) (h : X ≠ 0)
    (z : component i u X X = 0) (Y : Space) : component i u X Y = 0 := by
  have int := on_cap a i (stressTest_cont (masses_pos i) X X)
  have nn : 0 ≤ᵐ[volume.restrict (closedBall (0:Space) L)]
      fun p => u (i,p) * stressTest (masses i) X X p := by
    filter_upwards [ae_restrict_of_ae (species_ae a.box i),
      ae_restrict_of_ae (positive i h)] with p b l
    exact mul_nonneg b.1 l.le
  rw [cap_eq a,(integral_eq_zero_iff_of_nonneg_ae nn int)] at z
  rw [cap_eq a]
  apply integral_eq_zero_of_ae
  filter_upwards [z,ae_restrict_of_ae (positive i h)] with p j l
  rw [(mul_eq_zero.mp j).resolve_right l.ne',zero_mul]
  rfl

/-- Conversion from normalized momentum flux to pressure is positive. -/
theorem unit_positive : 0 < pressureUnit := by
  unfold pressureUnit Fusion.keV
  positivity

/-- The total charged tensor has nonnegative directional pressures. -/
theorem charged_nonneg (a : Packed P M L u) (X : Space) : 0 ≤ charged u X X := by
  apply mul_nonneg unit_positive.le
  have b (i) := nonneg a i X
  exact add_nonneg (add_nonneg (add_nonneg (add_nonneg (b 0) (b 1)) (b 3)) (b 2)) (b 4)

end StressObstruction
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
