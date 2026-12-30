/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedPassageMassBand
public import PlasmaLean.Design.CircularMovingGraphRelResolvedPassageMassIntegral

/-! # A uniform lower bound on occupation by transverse particles -/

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


variable {j : PulseSpecies}

theorem Band.lower (k : Band x j n) (r : Measurement d) (h : d.Preserved y r.cells)
    (reg : Cuts.Regular D) (m : MeasurableSet A)
    (q : Gross.region A (SI.light*Λ) ⊆ protectedSI v W w Λ)
    (g : Gross.region A (SI.light*Λ) ⊆ D)
    (f : Space → ℝ≥0∞) (mf : Measurable f) :
    ENNReal.ofReal (k.κ * (SI.light*Λ)^3) * (∫⁻ z in A, f z) ≤
      ∫⁻ s, test A (SI.light*Λ) (ball k.centre k.radius) f s
        ∂occupied D r.system (position j) 0 10 := by
  rw [weighted_occupation r h reg (mul_pos light_pos d.length) m measurableSet_ball
    q g f mf,ENNReal.ofReal_mul k.positive.le,mul_assoc,mul_comm (ENNReal.ofReal k.κ)]
  exact mul_le_mul_right k.mass _

end Orbit.Magnetic.Passage
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
