/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltPriceCap

/-! # Testing the sheet with potentials on individual caps -/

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
open Mollifier Mollifier.Residual

variable {τ β c ε T M K₀ w Λ L F : ℝ} {v : Device τ β}
    {x : Zone v.a c 1} {e : ℝ} {rate : Fin 6 → ℝ → ℝ}
    {S : ℝ → Ray.MatrixField} {u : Traces v} {J : Gaps u}
    {W : Set Space} {hi : Rel.Collision.A+7000 ≤ F}


open Pulse MaxwellGroup RelJump
open Pulse.Spatial Cuts
variable {α : Fin 6 → ℝ} {b : Family J x (chargeUnit ε) M 10}


variable {d : BalancedPulse b W S w Λ L F hi rate} {C₀ K : ℝ} {D : Set Space}
  {y : Zone v.a c 0.9} {z : ℝ → Space → Cell}
open WaveZone MaxwellGroup.Kirchhoff Discrepancy.Exterior

variable {A B V : MaxwellGroup.State} {I : ℝ → MaxwellGroup.State} {s t δ : ℝ}

namespace Onset
open Angular

variable {dc : BalancedPulse b W S w Λ L F hi (fun i z => α i/z^3)}


namespace Sensor
open Real Forms

def linearHeight (v : Device τ β) (e : Space) (q : Plane) := ⟪e,chart v q⟫

theorem height_deriv (v : Device τ β) (e : Space) (q : Plane) :
    HasFDerivAt (linearHeight v e) ((innerSL ℝ e).comp (fderiv ℝ (chart v) q)) q :=
  (innerSL ℝ e).hasFDerivAt.comp q (chart_diff v q).hasFDerivAt

theorem height_periodic (v : Device τ β) (e : Space) : Periodic (linearHeight v e) := by
  have h := v.v.dom.outer.periodicTorus
  constructor
  · intro x y
    exact congrArg (fun z => ⟪e,z⟫) (by simpa [chart] using h.torusMap_add_θ (x,y))
  intro x y
  exact congrArg (fun z => ⟪e,z⟫) (by simpa [chart] using h.torusMap_add_φ (x,y))

/-- The exterior trace has a nonzero component in the direction of
the current, as happens when the two tangential traces span. -/
def Oblique (v : Device τ β) :=
  ∀ q, ⟪exterior v (chart v q),sheet v q⟫ ≠ 0

/-- The potential, possibly defined by a cut of a multivalued
primitive, is required to be differentiable only on this cap. -/
def CapPotential (v : Device τ β) (e : Space) :=
  ∃ a : ℝ, (∃ q, a < linearHeight v e q) ∧
    ∃ U : Plane → ℝ, Periodic U ∧ ∀ q, a < linearHeight v e q →
      DifferentiableAt ℝ U q ∧
      ∀ u, fderiv ℝ (chart v) q u = sheet v q →
        fderiv ℝ U q u = ⟪exterior v (chart v q),sheet v q⟫

theorem CapPotential.detect {e : Space} (u : CapPotential v e) (h : Oblique v) :
    ∃ q, ⟪e,sheet v q⟫ ≠ 0 := by
  obtain ⟨a,⟨p,l⟩,U,j,d⟩ := u
  obtain ⟨q,m,f⟩ := cap_critical (height_periodic v e) j
    (fun q => (height_deriv v e q).differentiableAt) (fun y k => (d y k).1) p l
  obtain ⟨w,r⟩ := sheet_tangent v q
  refine ⟨q,fun z => h q ?_⟩
  rw [← (d q m).2 w r]
  apply f
  rw [(height_deriv v e q).fderiv,ContinuousLinearMap.comp_apply,r]
  exact z

theorem Oblique.span (h : Oblique v) (a : ∀ e : Space, ‖e‖ = 1 → CapPotential v e) :
    SharpSpan v :=
  fun e n => (a e n).detect h

end Sensor
end Onset

end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
