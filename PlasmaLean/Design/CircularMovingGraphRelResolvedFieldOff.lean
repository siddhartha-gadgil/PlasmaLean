/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedCurrentOff

/-! # Exact electromagnetic field from the full nonlinear current -/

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
variable {τ β c e M w Λ L F : ℝ} {v : Device τ β}
    {x : Zone v.a c 1} {y : Zone v.a c 0.9} {rate : Fin 6 → ℝ → ℝ}
    {S : ℝ → Ray.MatrixField} {u : Traces v} {J : Gaps u}
    {W : Set Space} {hi : Rel.Collision.A+7000 ≤ F}
    {b : Family J x e M 10} {a : Space} {z : ℝ → Space → Cell}

open PlanarCap CompleteRun Rel.Kernel.Local.Reaction

namespace BalancedPulse
variable (d : BalancedPulse b W S w Λ L F hi rate)

variable (cover : Covers b y) (g : d.evolution.Traced z) (sg : Sample.Singular L rate)
include cover g sg

/-- The electric field is zero and the magnetic field is unaltered
outside the time-dependent collar, at every time through ten seconds. -/
theorem field_off {t : ℝ} (ht : t ∈ Icc 0 10) :
    ∀ᵐ a ∂volume, a ∉ cthickening (t+13) (modified v W w Λ) →
      forced (field v d.width d.length) (fun s => -d.evolution.J s) t a =
        field v d.width d.length a := by
  have st (a : Space) (r : ℝ)
      (hs : Disjoint (closedBall a r) (cthickening 13 (modified v W w Λ))) :
      WaveZone.Stationary (field v d.width d.length) a r := by
    apply field_quiet u d.width d.length
    intro x hx
    exact (away_modified (show x ∉ cthickening 13 (modified v W w Λ) from
      disjoint_left.mp hs (ball_subset_closedBall hx)) x (mem_closedBall_self (by norm_num))).2
  have j := WaveZone.static_support st (d.current_support cover g sg)
    d.evolution.whole.timeInt.neg ht
  exact j.mono fun _ hz h => hz fun m => h
    (cthickening_cthickening_subset ht.1 (by norm_num : (0:ℝ) ≤ 13) _ m)

theorem field_quiet_ae {t : ℝ} (ht : t ∈ Icc 0 10) :
    ∀ᵐ a ∂volume, a ∉ cthickening (t+13) (modified v W w Λ) →
      forced (field v d.width d.length) (fun s => -d.evolution.J s) t a =
        MaxwellGroup.magnetic (Traces.physical v w Λ a) := by
  filter_upwards [d.field_off cover g sg ht,d.matching.2.1] with a h k m
  exact (h m).trans k

end BalancedPulse

end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
