/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastNeutronRates

/-! # The net gated source depends only on the charged inputs -/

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

namespace Fast
open RelFiber
open Kernel.Local
namespace SameGas
variable {u v : Cell} (h : SameGas u v)
include h

/-- Both the raw birth law and the three sensor outputs are independent
of the neutron density after cancellation of the constant linear shift. -/
theorem source (s : Sensors) (b : Calibrated) (P : Parameters) (t : ℝ) :
    combined P (s.theta b) (s.gain b P) t u - (P.loss+shift P) • u =
      combined P (s.theta b) (s.gain b P) t v - (P.loss+shift P) • v := by
  have a : activated P (Or.inl rfl) (s.theta b) t u =
      activated P (Or.inl rfl) (s.theta b) t v := by
    rw [activated,activated,h.signed_reaction P]
    exact congrArg (fun r : ℝ => r • raw P (Or.inl rfl) v) (h.gate s.v b t)
  have r : shift P = ((s.alphaRate b).max : ℝ) +
      (((s.coldRate b P).max : ℝ) + ((s.hotRate b).max : ℝ)) := rfl
  unfold Mild.combined Mild.reaction Reaction.shifted Sensors.gain Transfer.Rate.gain
  rw [r,a,h.alpha s b t,h.cold s b P t,h.hot s b t]
  simp only [add_smul]
  abel

theorem source_ae (s : Sensors) (b : Calibrated) (P : Parameters) (t : ℝ) :
    ∀ᵐ y ∂Species.μ, combined P (s.theta b) (s.gain b P) t u y - (P.loss+shift P) * u y =
      combined P (s.theta b) (s.gain b P) t v y - (P.loss+shift P) * v y := by
  let f := combined P (s.theta b) (s.gain b P) t
  let ρ := P.loss+shift P
  have j : f u - ρ • u = f v - ρ • v := h.source s b P t
  filter_upwards [Lp.coeFn_sub (f u) (ρ • u),Lp.coeFn_sub (f v) (ρ • v),
    Lp.coeFn_smul ρ u,Lp.coeFn_smul ρ v] with y e a c d
  rw [j,a,Pi.sub_apply,Pi.sub_apply,c,d] at e
  exact e.symm

end SameGas

variable {τ β c ε M F : ℝ} {v : Device τ β}
    {x : Zone v.a c 1} {w : Traces v} {J : Gaps w}

/-- The physical gated gain with its compensating loss can be evaluated
on a cell with arbitrary neutron distribution, even outside the phase box. -/
theorem gain_without (b : Family J x (Spatial.chargeUnit ε) M 10)
    (hi : Rel.Collision.A+7000 ≤ F) {u v : Cell}
    (h : ∀ᵐ y ∂Species.μ, y.1 ≠ 5 → u y = v y) (t : ℝ) :
    ∀ᵐ y ∂Species.μ, gainFor b hi t u y - (b.P.loss+shift b.P)*u y =
      gainFor b hi t v y - (b.P.loss+shift b.P)*v y :=
  SameGas.source_ae h (Sensors.radial _ b.box F hi) _ b.P t

end Fast
end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
