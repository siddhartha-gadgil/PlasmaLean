/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalLaunch
public import PlasmaLean.Design.CircularMovingGraphRelResolvedSetupUnits

/-! # Initial measured inventories on the auxiliary region -/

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

namespace WallPhysical
open Occupation.Variable Orbit

variable {τ β c ε M w Λ L F : ℝ} {v : Device τ β}
    {x : Zone v.a c 1} {y : Zone v.a c 0.9} {rate : Fin 6 → ℝ → ℝ}
    {S : ℝ → Ray.MatrixField} {u : Traces v} {J : Gaps u}
    {W : Set Space} {hi : Rel.Collision.A+7000 ≤ F}
    {b : Family J x (Spatial.chargeUnit ε) M 10}
variable {D U : Set Space} {i : Fin 4} {E P : Measure Book}
variable {α : Fin 6 → ℝ} {d : BalancedPulse b W S w Λ L F hi (fun i t => α i/t^3)}

variable {r : Measurement d} {s : SI.System univ}

/-- The real mass of any SI sample with integrable number density is
exactly the spatial integral of that number density. -/
theorem sample_real {Z : Set Space} (t : ℝ) (s : SI.System Z) (i : Fin 4)
    (m : IntegrableOn ((s.u i).number t) D) :
    (Gross.Tree.Kinetic.sample D s i t).real univ = ∫ a in D, (s.u i).number t a := by
  have n := ae_of_all (volume.restrict D) (fun a => number_nonneg s i (t,a))
  have q := Crossing.snapshot s i D t (measurable_const (a:=(1:ℝ≥0∞)))
  simp only [lintegral_const,one_mul,phase_mass] at q
  rw [Measure.real,q]
  exact (integral_eq_lintegral_of_nonneg_ae n m.aestronglyMeasurable).symm

/-- Initial number density integrates over the entire physical space,
with the SI cubic volume factor already included. -/
theorem Global.inventory (g : Global r s) (i : Fin 4) :
    Integrable ((s.u i).number 0) ∧
      (∫ a, (s.u i).number 0 a) = Setup.particles r.cells i.castSucc.castSucc := by
  have h : (s.u i).number 0 =
      fun a => 10^20 * rawCount (Operation.restore r.cells 0 a) i.castSucc.castSucc :=
    funext (Operation.number g.thermal i 0)
  rw [h]
  exact ⟨(Setup.budget r.traces).measured.1 _,rfl⟩

/-- The auxiliary observation region captures the complete initial
inventory. This uses only the spatial support of the free pulse. -/
theorem Global.stock (g : Global r s) (i : Fin 4) :
    (Gross.Tree.Kinetic.sample (domain b.R Λ) s i 0).real univ =
      Setup.particles r.cells i.castSucc.castSucc := by
  rw [sample_real _ _ _ (g.inventory i).1.integrableOn,← (g.inventory i).2]
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro a e
  have u := g.vacant 0 (a:=a) (fun h => e (closedBall_subset_ball (lt_add_one _) h)) i
  rw [SI.phase_number,u]
  simp

/-- Restricting the initial count to any smaller observation sets can
only lower it. -/
theorem Global.stock_le (g : Global r s) (D : Set Space) (i : Fin 4) :
    (Gross.Tree.Kinetic.sample D s i 0).real univ ≤
      Setup.particles r.cells i.castSucc.castSucc := by
  rw [sample_real _ _ _ (g.inventory i).1.integrableOn,← (g.inventory i).2]
  exact setIntegral_le_integral (g.inventory i).1
    (ae_of_all _ (fun a => number_nonneg s i (0,a)))

end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
