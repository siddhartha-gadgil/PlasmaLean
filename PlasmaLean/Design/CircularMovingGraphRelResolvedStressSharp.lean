/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Theory.Fields.QSBallEstimate
public import PlasmaLean.Design.CircularMovingGraphRelResolvedStressTest

/-! # The radial references have the same charged stress at all times -/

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
open MeteredRun Column Rel.Kernel.Local.Reaction Stress
variable {r : Measurement d} {t : ℝ} {g : Radials b y L hi}


theorem Radials.stopped (g : Radials b y L hi) (ht : t ∈ Icc (0:ℝ) 10) (a : Space) :
    Discrepancy.Exterior.confined L (sharpCells x y Λ t a) := by
  unfold sharpCells
  split
  · exact g.core.ref.cap t ht
  split
  · exact g.shell.ref.cap t ht
  exact g.vacuum.ref.cap t ht

theorem sharp_stress (x : Zone v.a c 1) (y : Zone v.a c 0.9)
    (ht : t ∈ Icc (0:ℝ) 10) (Λ : ℝ) (X Y a : Space) :
    charged (sharpCells x y Λ t (Spatial.back a)) X Y =
      v.v.pressure 512696.52288 461426.870592
        (Dilation.back (SI.light*Λ) a) * ⟪X,Y⟫ := by
  rw [← CompleteRun.scale_back,TraceVacuum.pressure,sharpCells]
  by_cases p : Dilation.back Λ (Spatial.back a) ∈ PhaseData.core v.v.R v.v.z
  · rw [Set.piecewise_eq_of_mem _ _ _ p,ite_eq_left (show Spatial.back a ∈ expand Λ (Mollifier.inside v) from p),
      charged_inventory x ht]
    ring
  rw [Set.piecewise_eq_of_notMem _ _ _ p,ite_eq_right (show Spatial.back a ∉ expand Λ (Mollifier.inside v) from p)]
  by_cases q : Dilation.back Λ (Spatial.back a) ∈ PhaseData.core v.v.S v.v.w
  · rw [Set.piecewise_eq_of_mem _ _ _ q,ite_eq_left (show Spatial.back a ∈ expand Λ (outsideRegion v) from q),
      charged_inventory y ht]
    ring
  rw [Set.piecewise_eq_of_notMem _ _ _ q,ite_eq_right (show Spatial.back a ∉ expand Λ (outsideRegion v) from q),
    charged_zero,zero_mul]

end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
