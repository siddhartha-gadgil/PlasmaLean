/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedPassageMassSymmetric

/-! # Cancellation of odd terms in the flux pairing on the measured core -/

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
variable {τ β c ε M w Λ L F : ℝ} {v : Device τ β}
    {x : Zone v.a c 1} {y : Zone v.a c 0.9} {rate : Fin 6 → ℝ → ℝ}
    {S : ℝ → Ray.MatrixField} {u : Traces v} {J : Gaps u}
    {W : Set Space} {hi : Rel.Collision.A+7000 ≤ F}
    {b : Family J x (Spatial.chargeUnit ε) M 10} {a : Space} {z : ℝ → Space → Cell}

open Forms Contract

open Mild.Pulse.Spatial Cuts Bath.Burn.Retain
open Burn.Operating hiding I Layer SpatialLedger SpatialErrors
variable {α : Fin 6 → ℝ} {d : BalancedPulse b W S w Λ L F hi (fun i t => α i/t^3)}

variable {A D : Set Space} {i : Fin 4} {n : Space} {ℓ : ℝ}
open Gross.Tree.Kinetic
namespace Orbit.Magnetic.Passage


theorem integral_odd (r : Measurement d) (a : d.Preserved y r.cells)
    (reg : Cuts.Regular D) (i : Fin 4) {f : Gross.Tree.Kinetic.State → ℝ}
    (odd : ∀ s, f (reflect (protectedSI v W w Λ) s) = -f s) :
    (∫ s, f s ∂occupied D r.system i 0 10) = 0 := by
  have h := (symmetric r a reg i).integral_comp' f
  change (∫ s, f (reflect (protectedSI v W w Λ) s) ∂occupied D r.system i 0 10) = _ at h
  simp only [odd,integral_neg] at h
  linarith

theorem speed_reflect (i : Fin 4) (p : Space) : SI.speed i (-p) = -SI.speed i p := by
  simp [SI.speed,Cuts.Capped.speedField,Cuts.Capped.shellEnergy]

/-- The momentum reflection is measure preserving on the protected
portion and acts as the identity elsewhere. In an additive decomposition
of a flux the usual integrability hypotheses are needed for splitting. -/
theorem odd_flow (r : Measurement d) (a : d.Preserved y r.cells)
    (reg : Cuts.Regular D) (i : Fin 4) (h : Space → ℝ) (F : Space → Space)
    (off : ∀ z ∉ protectedSI v W w Λ, h z = 0 ∨ F z = 0) :
    (∫ s, h s.2.1 * ⟪SI.speed i s.2.2,F s.2.1⟫ ∂occupied D r.system i 0 10) = 0 := by
  apply integral_odd r a reg i
  rintro ⟨t,z,p⟩
  by_cases k : z ∈ protectedSI v W w Λ
  · simp [reflect,k,speed_reflect]
  rcases off z k with u | u <;> simp [reflect,k,u]

end Orbit.Magnetic.Passage
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
