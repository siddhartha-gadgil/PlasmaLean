/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltExposureTestMisses
public import PlasmaLean.Design.CircularMovingGraphRelResolvedBoundaryLayerElectric

/-! # Simultaneous tests for total and directional energy in joules -/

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


namespace Exposure

def Obstruction (d : BalancedPulse b W S w Λ L F hi rate)
    (r : Measurement d) (δ t y η : ℝ) : Prop :=
  Misses (electricJoules d) t y η ∧
  ∀ D : Set Space, MeasurableSet D → Sensor.rim v w Λ δ ⊆ D → D ⊆ expand Λ v.W →
    ∀ E : Space, ‖E‖ = 1 → Misses (Sensor.measuredJoules d D E r) t y η

theorem obstruction {y η : ℝ} (u : 1 ≤ t) (p : 0 < y) (a : 5*t/y ≤ 10)
    (r : Measurement d)
    (m : Varies (fun s => ‖normalizedElectric d (s/y)‖^2) t η)
    (n : ∀ D : Set Space, Sensor.rim v w Λ δ ⊆ D → ∀ E : Space, ‖E‖ = 1 →
      Varies (fun s => ‖Sensor.probe D E (normalizedElectric d (s/y))‖^2) t η) :
    Obstruction d r δ t y η := by
  refine ⟨m.misses u p (fun _ _ => electric_exact d _),?_⟩
  intro D i j k E l
  apply (n D j E l).misses u p
  intro s g
  have q := g.mem u
  have h : s/y ∈ Icc (0:ℝ) 10 :=
    ⟨div_nonneg ((zero_le_one.trans u).trans q.1) p.le,
      (div_le_div_of_nonneg_right q.2 p.le).trans a⟩
  rw [Sensor.measured_eq d D E r i k h]
  exact directional_exact d D E _

end Exposure

end Onset
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
