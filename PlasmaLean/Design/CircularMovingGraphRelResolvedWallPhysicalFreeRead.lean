/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalTrialBound

/-! # Compact tests for the extracted fixed-geometry runs -/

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

namespace Physical
open Onset
variable {launch : Loaded b W S w Λ}

theorem run_reads (d : Physical launch L hi α K) (n : ℕ) :
    ∀ᵐ t ∂volume.restrict (Ioc (0:ℝ) (d.evolution.run (d.evolution.z n)).time),
      reads t L (fun i => centered d.evolution.Y (fun _ => 0) d.evolution.z i n)
        (⇑((d.evolution.run (d.evolution.z n)).f t)) := by
  let j := d.evolution.z n
  filter_upwards [ae_all_iff.mpr (fun i => d.evolution.sample.represents i j)] with t h
  filter_upwards [ae_all_iff.mpr h] with z e i
  filter_upwards [e i] with p u
  rw [cropped, centered, show Pulse.move 0 (WithLp.toLp 2 (t, z)) = WithLp.toLp 2 (t, z) by
    simp [Pulse.move, Pulse.offset, ← WithLp.toLp_add] ]
  rw [← u, Function.uncurry]
  by_cases a : p ∈ closedBall (0:Space) L
  · rw [indicator_of_mem a]
  rw [indicator_of_notMem a]
  exact d.evolution.sample.out i j _ p a

theorem sampled_runs (d : Physical launch L hi α K) :
    ∀ᵐ t ∂volume.restrict (Ioc (0:ℝ) 10),
      ∀ᶠ n in atTop, reads t L (fun i => centered d.evolution.Y (fun _ => 0) d.evolution.z i n)
        (⇑((d.evolution.run (d.evolution.z n)).f t)) := by
  filter_upwards [ae_restrict_of_ae (ae_all_iff.mpr fun n =>
    (ae_restrict_iff' measurableSet_Ioc).mp (run_reads d n)),
    ae_restrict_mem measurableSet_Ioc, ae_restrict_of_ae
      (show ∀ᵐ t ∂volume, t ≠ (10:ℝ) by simp [ae_iff])] with t e p a
  filter_upwards [d.evolution.sample.mono.tendsto_atTop.eventually
    (d.evolution.reach t (lt_of_le_of_ne p.2 a))] with n hn
  exact e n ⟨p.1, hn⟩

end Physical

end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
