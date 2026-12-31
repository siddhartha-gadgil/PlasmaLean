/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallTailElectric

/-! # A tail estimate for whole histories with arbitrary incoming data -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace

open Layer
namespace Matched

open PhaseData CoilControl CoilControl.SmoothBoundary CurvedFace Dilute.FirstFlux
open Fields.QSRank Vacuum RelBackground
open scoped Classical

namespace Resolved
open Kernel Flight Flight.Species Rel.Mild MaxwellGroup
open Rel.Kernel.Local.Reaction (Parameters Activation)
open Rel.Transfer (Sensors)
open Rel.Transfer.Sensors (shift)
open scoped Interval

open Pulse SheetRun Column
open Pulse.Discrepancy Pulse.Discrepancy.Exterior Pulse.Discrepancy.Comparison
open Pulse.Exterior Mollifier

open Forms Contract
open Mild.Pulse.Spatial Cuts Bath.Burn.Retain
open Burn.Operating hiding I Layer SpatialLedger SpatialErrors
open Gross.Tree.Kinetic Gross.Tree.Kinetic.Joint
open Rel.Kernel.Local.Reaction Rel.Transfer RelJump
open MeteredRun Conduction Planar.Kinetic
namespace WallTail
open Occupation.Variable Orbit
variable {W D : Set Space} {s : SI.System W} {i : Fin 4} {P : Measure Book}

theorem tail_cover (p : Dynamics D s i P) (u : ℝ) {b : ℝ} (hb : 0 < b) :
    ∀ᵐ z ∂P, z ∈ high (u+b) →
      z ∈ (fun z : Book => z first) ⁻¹' large u ∪ {z | b^2 ≤ action s i z} := by
  filter_upwards [excursion p,ends p.toProcess] with z h e
  rintro ⟨t,ht,a⟩
  by_cases k : u < ‖(z first).2.2‖
  · exact Or.inl k
  refine Or.inr ?_
  have v : b ≤ Real.sqrt (action s i z) := by linarith [h t (e.1 ht)]
  exact (pow_le_pow_left₀ hb.le v 2).trans_eq (Real.sq_sqrt (action_nonneg _ _ _))

/-- An arbitrary entry threshold and a separate allowance for subsequent
acceleration. Only the actual incoming tail and electric exposure are charged. -/
theorem high_le (d : Cuts.Regular D) (p : Dynamics D s i P) (u : ℝ) {b : ℝ} (hb : 0 < b) :
    P.real (high (u+b)) ≤ (incoming D s i 0 10).real (large u) + expenditure D s i / b^2 := by
  have := p.finite
  have m := measure_mono_ae (tail_cover p u hb)
  refine (ENNReal.toReal_mono (measure_ne_top _ _) m).trans ((measureReal_union_le _ _).trans ?_)
  refine add_le_add ?_ ?_
  · rw [← p.entry_map,Measure.real,Measure.real,
      Measure.map_apply (measurable_pi_apply first) (large_meas u)]
  rw [le_div_iff₀ (by positivity),mul_comm,← action_eq d p.toProcess]
  exact mul_meas_ge_le_integral_of_nonneg
    (ae_of_all _ (action_nonneg s i)) (action_int d p.toProcess) _

/-- A density ceiling and the spacetime electric energy suffice, independently
of any pointwise momentum or field radius. -/
theorem high_energy (d : Cuts.Regular D) (p : Dynamics D s i P) (u : ℝ) {b N : ℝ}
    (hb : 0 < b) (n : ∀ᵐ z ∂Occupation.Variable.slab D univ, number s i z ≤ N) :
    P.real (high (u+b)) ≤ (incoming D s i 0 10).real (large u) +
      10 * (Collar.coupling i)^2 * N * electricEnergy D s / b^2 :=
  (high_le d p u hb).trans
    (add_le_add le_rfl (div_le_div_of_nonneg_right (expenditure_le d n) (sq_nonneg _)))

end WallTail
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
