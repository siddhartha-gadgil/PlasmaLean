/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastSourceCurve

/-! # Hilbert-valued source histories for the actual physical evolution -/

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
variable {α : Fin 6 → ℝ}

namespace Fast
open Angular
variable {d : Loaded b W S w Λ} {η ρ s : ℝ} {χ ψ : Weight} {Y : ℝ → RelJump.Square}

namespace Charged

def SourceAt (a : Calibrated) (P : Parameters) (u : Space → Cell)
    (F : RelJump.Square) : Prop :=
  ∀ᵐ z, ∀ᵐ p ∂Species.μ, F (z,p) = rawLaw a P (u z) p

variable {X : Total} {K : ℝ}
theorem Population.spectrum (m : Population b L X) (a : TrialSource b hi) :
    ∃ V : RelJump.Square, ⇑V =ᵐ[Species.ν] Angular.collision a 0 X := by
  obtain ⟨C,p,g⟩ := costAt b L hi
  have k := (collision_cost g p a m.square m.trunc (self_bound m.square) 0).mem
  exact ⟨k.toLp _,k.coeFn_toLp⟩

theorem Population.spectrum_at (m : Population b L X) (a : TrialSource b hi) (f : L ≤ F)
    {V : RelJump.Square} (i : ⇑V =ᵐ[Species.ν] Angular.collision a 0 X) :
    SourceAt v.a.p b.P (atPoint X) V := by
  filter_upwards [Measure.ae_ae_of_ae_prod i,m.raw a f] with z h q
  exact EventuallyEq.trans h q

theorem actual_source (r : Physical d L hi α K) (n : ∀ i, 0 ≤ α i) (f : L ≤ F) :
    ∃ V : ℝ → RelJump.Square, StronglyMeasurable V ∧
      ∀ t ∈ Icc (0:ℝ) 10, SourceAt v.a.p b.P (r.cells t) (V t) := by
  obtain ⟨X,m,x,j⟩ := actual_curve r n
  obtain ⟨a⟩ := b.source F hi
  choose V i using fun t => (x t).spectrum a
  refine ⟨V,?_,?_⟩
  · have c : Continuous (a.spatial 0) :=
      (RelFiber.lift_lip ENNReal.one_ne_top a.joint a.lip a.zero 0).continuous
    exact same_square ((c.comp_stronglyMeasurable m).sub
      (m.const_smul (b.P.loss+shift b.P))) fun t => (i t).symm
  intro t p
  filter_upwards [(x t).spectrum_at a f (i t),j t p] with z u w
  rwa [w] at u

end Charged

end Fast

end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
