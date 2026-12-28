/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialStabilityReserve

/-! # Uniform moment continuity from one thermal momentum slot -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric

open Bath.Burn Bath.Burn.Rel Rel.Mild CoilControl
open Fields MeasureTheory Set Filter Topology Metric MaxwellGroup Flight Flight.Species RelJump
open Average (Spacetime)
open Rel.Kernel.Local.Reaction (Parameters)
open Rel.Transfer (Sensors)
open scoped NNReal ENNReal RealInnerProductSpace ContDiff
open Pulse.Discrepancy.Exterior Pulse.Exterior RelBackground Column
open Pulse.Discrepancy Pulse.Transport Column.Sheet Planar
open PlanarCap Rel.Kernel.Local.Reaction
open Pulse.Discrepancy.Comparison Column.Change
open Pulse.Discrepancy.Rays

open Pulse SheetRun
namespace Stability


open Rel.Transfer
variable {w v : Cell} {i : Fin 6}

theorem slot_mass (w : Cell) (i : Fin 6) :
    (∫ p, |w (i,p)|) ≤ ‖w‖ := by
  rw [L1.norm_eq_integral_norm,integral_prod _ (L1.integrable_coeFn w).norm,integral_count]
  exact Finset.single_le_sum (f:=fun i => ∫ p, ‖w (i,p)‖)
    (fun _ _ => integral_nonneg (fun _ => norm_nonneg _)) (Finset.mem_univ i)

theorem slot_error {f : Space → ℝ} {K : ℝ} (m : Measurable f)
    (b : ∀ p, |f p| ≤ K) (w v : Cell) (i : Fin 6) :
    |(∫ p, w (i,p)*f p) - ∫ p, v (i,p)*f p| ≤ K*‖w-v‖ := by
  have a (w : Cell) : Integrable (fun p => w (i,p)*f p) :=
    (Measure.ae_count_iff.mp (L1.integrable_coeFn w).prod_right_ae i).mul_bdd
      m.aestronglyMeasurable (c:=K) (ae_of_all _ b)
  have p := (abs_nonneg _).trans (b 0)
  have j := Measure.ae_count_iff.mp (L1.integrable_coeFn (w-v)).prod_right_ae i
  rw [← Real.norm_eq_abs,← integral_sub (a w) (a v)]
  refine (norm_integral_le_of_norm_le (j.abs.const_mul K) ?_).trans ?_
  swap
  · rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left (slot_mass _ _) p
  filter_upwards [species_ae (Lp.coeFn_sub w v) i] with z h
  change ‖w (i,z)*f z - v (i,z)*f z‖ ≤ K*|(w-v) (i,z)|
  rw [h,Pi.sub_apply,← sub_mul,Real.norm_eq_abs,abs_mul,mul_comm K]
  exact mul_le_mul_of_nonneg_left (b z) (abs_nonneg _)

end Stability

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
