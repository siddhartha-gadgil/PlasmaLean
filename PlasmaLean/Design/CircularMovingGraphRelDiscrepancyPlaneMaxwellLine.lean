/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelDiscrepancyPlaneMaxwellGauss
public import PlasmaLean.Design.CircularMovingGraphRelColumnConvectionFields
public import PlasmaLean.Design.CircularMovingGraphRelColumnEndpointSolution

/-! # Signed Maxwell equations for the actual planar trajectory -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse.Discrepancy.Rays.Maxwell.Plane
open Fields MeasureTheory Set Filter Topology Real Metric
open scoped ENNReal ContDiff

open Planar Planar.Line
open scoped RealInnerProductSpace

open Column Column.Change Flight Flight.Species Rel.Kernel Kernel.Local.Reaction

variable {T e M P D Z L t : ℝ} {d : Calibrated} {par : Parameters}
    {angle : Fin 6 → ℝ → ℝ} {H : ℝ → Space} {l r₀ : Seed (charges e)}
    (r : Realization T e M P D Z L d par angle H l r₀)

def lineCharge := Kinetic.charge e L (linePhase r.b r.g)

/-- Both Maxwell equations, both Gauss laws and both endpoint terms
on every prefix of the same physical kinetic trajectory. -/
theorem realized (ht : t ∈ Icc 0 T) :
    LineLaws t (Line.electric H (normalCurrent r)) (Line.magnetic H (normalCurrent r))
      (normalCurrent r) (lineCharge r) H := by
  have h := r.solution.throughout r.pt r.incident r.sing t ht
  exact line_laws ht.1 r.incident r.tangent (r.solution.bounds.phase.bounded e L)
    (h.chargeLaw (r.solution.bounds.prefix ht.2) (lineLaunch_neutral l r₀ Z))

theorem identified (ht : t ≤ T) :
    ∀ᵐ x ∂Planar.slab t, Line.electric H (normalCurrent r) x = signalE r x ∧
      Line.magnetic H (normalCurrent r) x = signalB r x :=
  (signal_eq r).filter_mono (ae_mono
    (Measure.prod_mono (Measure.restrict_mono (Ioc_subset_Ioc_right ht) le_rfl) le_rfl))


end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse.Discrepancy.Rays.Maxwell.Plane
