/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedPassageMassSymmetric

/-! # Extracting a flux with the odd part removed -/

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


/-- Integrability of the full measured flux suffices. The half-sum
identity identifies the even part and preserves its measured integral. -/
theorem even_part (r : Measurement d) (h : d.Preserved y r.cells) (reg : Cuts.Regular D)
    (i : Fin 4) (f g : Gross.Tree.Kinetic.State → ℝ)
    (ig : Integrable f (occupied D r.system i 0 10))
    (e : ∀ s, f s + f (reflect (protectedSI v W w Λ) s) = 2 * g s) :
    Integrable g (occupied D r.system i 0 10) ∧
    (∫ s, f s ∂occupied D r.system i 0 10) = ∫ s, g s ∂occupied D r.system i 0 10 := by
  let z := reflect (protectedSI v W w Λ)
  have s := symmetric r h reg i
  have a : Integrable (fun p => f (z p)) (occupied D r.system i 0 10) :=
    s.integrable_comp_of_integrable ig
  have u : (∫ p, f (z p) ∂occupied D r.system i 0 10) = ∫ p, f p ∂occupied D r.system i 0 10 :=
    s.integral_comp' f
  have k : g = fun p => (2:ℝ)⁻¹ * (f p + f (z p)) := by
    ext p
    exact (by rw [show f p + f (z p) = 2 * g p from e p]; ring)
  rw [k]
  refine ⟨(ig.add a).const_mul _,?_⟩
  rw [integral_const_mul,integral_add ig a,u]
  ring

end Orbit.Magnetic.Passage
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
