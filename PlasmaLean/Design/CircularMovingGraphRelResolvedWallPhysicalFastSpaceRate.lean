/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastSpaceCell

/-! # Momentum sections of the full collision term including its loss -/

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
open Rel.Kernel.Local.Reaction Rel.Transfer RelJump
open MeteredRun Conduction Planar.Kinetic

namespace WallPhysical
open Angular Pulse.Every
open Discrepancy.Rays
open Average (Spacetime)

variable {τ β c ε M w Λ L F : ℝ} {v : Device τ β}
    {x : Zone v.a c 1} {y : Zone v.a c 0.9} {rate : Fin 6 → ℝ → ℝ}
    {S : ℝ → Ray.MatrixField} {u : Traces v} {J : Gaps u}
    {W : Set Space} {hi : Rel.Collision.A + 7000 ≤ F}
    {b : Family J x (Spatial.chargeUnit ε) M 10}
variable {α : Fin 6 → ℝ}

variable {K : ℝ} {d : Loaded b W S w Λ}
    {η τ₀ : ℝ} {χ : Weight}

namespace Fast
variable {Y Z : Pulse.Exterior.Profile} {U V : ℝ → Cell}
    {f g : Species.Momentum → ℝ} {s t ρ : ℝ} {z z' : Space}
    {A : Set Space} {ψ : Weight}
open Pulse.Exterior (value dt)

variable {P : Space → Pulse.Exterior.Profile} {B : Space → ℝ → Cell}
    {R h C : ℝ} {G : Space → Space → ℝ} {I : Finset Space}

theorem response_fiber (a : TrialSource b hi) (t : ℝ) (X : Total) :
    ∀ᵐ z, (fun y => collision a t X (z,y)) =ᵐ[Species.μ]
      ⇑(responseCell b hi t (atPoint X z)) := by
  filter_upwards [RelFiber.curry_ae ENNReal.one_ne_top X,
    RelFiber.lift_ae ENNReal.one_ne_top a.joint a.lip a.zero t X,
    Measure.ae_ae_of_ae_prod (collision_ae a t X)] with z x g u
  have e : ⇑(gainFor b hi t (atPoint X z)) =ᵐ[Species.μ] _ := g
  refine EventuallyEq.trans ?_ (response_eq b hi t (atPoint X z)).symm
  filter_upwards [x,e,u] with y i j l
  change gainFor b hi t (atPoint X z) y = a.spatial t X (z,y) at j
  change atPoint X z y = X (z,y) at i
  simp only [l,Pi.sub_apply,Pi.smul_apply,j,i]

theorem response_slope (r : ReferenceCell v.a (Sensors.radial _ b.box F hi) b.P 10 L Y U)
    (p : t ∈ Ioo 0 10) :
    ⇑(responseCell b hi t (U t)) =ᵐ[Species.μ] dt Y t := by
  refine (response_eq b hi t (U t)).trans ?_
  filter_upwards [r.ode t p] with y l
  exact l.symm

end Fast

end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
