/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelStressObstructionEdgeProbe

/-! # Quantitative control of every momentum row by the trace -/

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

/-- The pointwise sum of the diagonal tests has an invariant formula. -/
theorem trace_test (i : Fin 6) (p : Space) :
    ∑ j, stressTest (masses i) (axes j) (axes j) p =
      (Capped.shellEnergy (masses i) p)⁻¹ * ‖p‖^2 := by
  simp_rw [diagonal,← Finset.mul_sum]
  congr 1
  rw [← real_inner_self_eq_norm_sq,← axes.sum_inner_mul_inner]
  exact Finset.sum_congr rfl fun j _ => by rw [real_inner_comm (axes j) p,sq]

/-- No angular isotropy is needed to bound a mixed test by the trace. -/
theorem mixed_test (i : Fin 6) (X Y p : Space) :
    ‖stressTest (masses i) X Y p‖ ≤
      (‖X‖*‖Y‖) * ∑ j, stressTest (masses i) (axes j) (axes j) p := by
  rw [trace_test,stressTest,← SI.v_eq,Capped.speedField,real_inner_smul_right,
    norm_mul,norm_mul,Real.norm_of_nonneg (inv_pos.mpr
      (Capped.shell_pos (masses_pos i) p)).le]
  have v := mul_le_mul_of_nonneg_left (norm_inner_le_norm (𝕜:=ℝ) Y p)
    (inv_pos.mpr (Capped.shell_pos (masses_pos i) p)).le
  apply (mul_le_mul (norm_inner_le_norm (𝕜:=ℝ) X p) v
    (mul_nonneg (inv_pos.mpr (Capped.shell_pos (masses_pos i) p)).le (norm_nonneg _))
    (by positivity)).trans_eq
  ring

/-- A mixed species stress is bounded by the diagonal sum. -/
theorem mixed_component (a : Packed P M L u) (i : Fin 6) (X Y : Space) :
    ‖component i u X Y‖ ≤
      (‖X‖*‖Y‖) * ∑ j, component i u (axes j) (axes j) := by
  let f (j : Fin 3) (p : Space) := u (i,p) * stressTest (masses i) (axes j) (axes j) p
  have h : ∀ j ∈ Finset.univ, IntegrableOn (f j) (closedBall (0:Space) L) volume :=
    fun _ _ => on_cap a i (stressTest_cont (masses_pos i) _ _)
  simp_rw [cap_eq a]
  rw [← integral_finsetSum _ (f:=f) h,← integral_const_mul]
  apply norm_integral_le_of_norm_le ((integrable_finsetSum _ h).const_mul _)
  filter_upwards [ae_restrict_of_ae (species_ae a.box i)] with p hp
  rw [norm_mul,Real.norm_of_nonneg hp.1]
  simp only [f,← Finset.mul_sum]
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (mixed_test i X Y p) hp.1

/-- Exact trace control, with the normalization of the scalar pressure. -/
theorem mixed_charged (a : Packed P M L u) (X Y : Space) :
    ‖charged u X Y‖ ≤ ‖X‖*‖Y‖ * (3 * scalar u) := by
  have b (i) := mixed_component a i X Y
  have j := (norm_add_le _ _).trans (add_le_add (b 0) (b 1))
  have k := (norm_add_le _ _).trans (add_le_add j (b 3))
  have l := (norm_add_le _ _).trans (add_le_add k (b 2))
  have t := (norm_add_le _ _).trans (add_le_add l (b 4))
  rw [charged,norm_mul,Real.norm_of_nonneg unit_positive.le]
  apply (mul_le_mul_of_nonneg_left t unit_positive.le).trans_eq
  simp only [scalar,charged,Finset.sum_add_distrib,← Finset.mul_sum]
  ring

end StressObstruction
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
