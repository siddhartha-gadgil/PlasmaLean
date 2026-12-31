/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastWaveJetInductionStrong

/-! # Magnetic polarization of the induced generator -/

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

namespace Wave
open Onset
variable {K t : ℝ} {Z : Species.Phase → ℝ}


open WaveZone MaxwellGroup.Kirchhoff Discrepancy.Exterior
open Average
namespace Release
variable {a : Fin 6 → ℝ} {K₀ C : ℝ} {H : Species.Phase → ℝ}

open Onset.Exposure
open Onset.Relaxation
namespace Moment
open Spectral.Full (decay decay_cont)

variable {a₀ : Preparation} {Z₀ : Zone a₀ c 1} {q R G₀ : ℝ}
    {Ω : Set Space} {Y₀ : Data} (l : SpatialLaunch Z₀ q R G₀ K Ω Y₀)
    {X : Species.Phase → ℝ}

theorem induced_ae (i : Fin 6) (u : ℝ≥0∞) :
    ∀ᵐ z, induced l i u z = curlFull (impressed (packet l) q i u) z :=
  (curl_mem (packet_test l) q i u).coeFn_toLp

theorem induced_graph (i : Fin 6) (p : 0 ≤ s) :
    Graph (Relaxation.response l i s) (induced l i (ENNReal.ofReal s)) := by
  let U := impressed (packet l) q i (ENNReal.ofReal s)
  have k : HasCompactSupport U := ((packet_test l).compact.isCompact.image continuous_fst).of_isClosed_subset
     (isClosed_tsupport _) (impressed_support (packet_test l) q i _)
  refine classical_graph (impressed_diff (packet_test l) q i _) k ?_ (induced_ae _ _ _)
  simpa only [impressed,Function.comp_apply,speed_real q i p] using packet_read l i p

theorem crossed (v : Space) (x : Space) :
    Onset.select (MaxwellGroup.block v (injection x)) = 0 := by
  rw [Onset.select,ContinuousLinearMap.comp_apply]
  suffices h : readE (MaxwellGroup.block v (injection x)) = 0 from by rw [h,map_zero]
  ext j
  fin_cases j <;> simp [readE,MaxwellGroup.block,injection]

theorem induced_magnetic (i : Fin 6) (u : ℝ≥0∞) :
    Onset.project (induced l i u) = 0 := by
  apply Lp.ext
  filter_upwards [Onset.select.coeFn_compLpL (induced l i u),induced_ae l i u,
    Lp.coeFn_zero 2 volume (E:=MaxwellGroup.Fiber)] with z a b c
  rw [Onset.project,a,b,c]
  simp [curlFull,curlPart,impressed_deriv (packet_test l),crossed]

end Moment

end Release

end Wave
end Fast

end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
