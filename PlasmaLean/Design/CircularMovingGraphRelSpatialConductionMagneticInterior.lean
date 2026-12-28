/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialConductionMagneticSelection

/-! # Transferring the two-face comparison into the open core -/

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

namespace Conduction
open Rel.Transfer Rel.Kernel.Local.Reaction Planar.Kinetic

open Metric Axis

variable {τ b δ : ℝ}

/-- Squared-field cost in reference units. The two pressure drops
telescope to the full launch pressure. -/
def squareCost (δ : ℝ) := 2*pulsePermeability*512696.52288 + δ

/-- Continuity of the core-side representative moves the comparison
off the pressure interface. The same open ball works simultaneously
for every point of the outer surface. -/
theorem comparison_ball (d : Device τ b)
    (cmp : TraceComparison pulsePermeability 512696.52288 δ d.v d.H) :
    ∃ (w : Space) (r : ℝ), 0 < r ∧ closedBall w r ⊆ core d.v.R d.v.z ∧
      ∀ y ∈ ball w r, ∀ q, (d.l*‖d.F q‖)^2 < ‖d.v.field d.H y‖^2 + squareCost δ := by
  classical
  obtain ⟨u,h⟩ := cmp
  obtain ⟨q,_,mq⟩ := outer_max d
  let z := torusMap d.v.R d.v.z u
  have m : z ∈ closure (core d.v.R d.v.z) := by
    unfold z
    rw [← d.wall.first,← d.wall.inner,← d.Ψ.image_closure,d.i.closure_core_eq d.wall.ref.oi]
    exact ⟨_,Or.inr (mem_range_self u),rfl⟩
  have c := d.v.coreVac.contDiffOn.continuousOn.continuousAt
    (d.v.coreVac.isOpen.mem_nhds (d.v.dom.first m))
  let S := {x | (d.l*‖d.F q‖)^2 < ‖d.v.F x‖^2 + squareCost δ}
  have p := d.wall.pressure.1
  have b : (d.l*‖d.F q‖)^2 < ‖d.v.F z‖^2 + squareCost δ := by
    rw [squareCost,show d.v.F z = _ from d.v.trace₁ u,norm_smul,Real.norm_of_nonneg p.le]
    linarith only [h q]
  have nh : S ∈ 𝓝 z := ((c.norm.pow 2).add continuousAt_const).eventually (lt_mem_nhds b)
  obtain ⟨w,hw,i⟩ := mem_closure_iff_nhds.mp m (interior S)
    (interior_mem_nhds.mpr nh)
  obtain ⟨r,pr,sub⟩ := nhds_basis_closedBall.mem_iff.mp
    ((isOpen_interior.inter d.v.dom.oi).mem_nhds ⟨hw,i⟩)
  refine ⟨w,r,pr,sub.trans inter_subset_right,?_⟩
  intro y hy t
  have e := sub (ball_subset_closedBall hy)
  rw [TraceVacuum.field,piecewise_eq_of_mem _ _ _ e.2]
  refine lt_of_le_of_lt ?_ (show (d.l*‖d.F q‖)^2 < ‖d.v.F y‖^2 + squareCost δ from
    interior_subset e.1)
  gcongr
  exact mq t

end Conduction
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
