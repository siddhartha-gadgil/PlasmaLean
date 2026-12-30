/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularInitial

/-! # The strong angular expansion on the approximating sequence of the ten-second pulse -/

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


theorem initial_fields (d : BalancedPulse b W S w Λ L F hi rate) :
    FieldLimit (fun n => Species.E (d.evolution.k n) (by norm_num : (0:ℝ) ≤ 10)
      (d.evolution.run n).u)
      (fun n => Species.B (d.evolution.k n) (by norm_num : (0:ℝ) ≤ 10)
        (d.evolution.run n).D (d.evolution.run n).u)
      (LaunchStress.magnetic v w Λ) :=
  ⟨magnetic_cont d,fun A _ p => force_limit d A p⟩

theorem initial_truncated (d : BalancedPulse b W S w Λ L F hi rate) :
    ∀ᶠ n : ℕ in atTop, ∀ s ∈ Icc (0:ℝ) 1, Truncated L ((d.evolution.run n).f s) := by
  filter_upwards [d.evolution.reach 1 (by norm_num)] with n j s hs
  exact (d.evolution.run n).support s (Icc_subset_Icc_right j hs)

theorem comparison (dc : BalancedPulse b W S w Λ L F hi (fun i z => α i/z^3))
    (p : ∀ i, 0 ≤ α i) : ComparisonAtLaunch dc (regularSlope dc) := by
  intro η y
  exact Angular.expansion (a:=fun n => (dc.evolution.run n).source)
    (f:=fun n => (dc.evolution.run n).f) (κ:=dc.evolution.k)
    (D:=fun n => (dc.evolution.run n).D) (u:=fun n => (dc.evolution.run n).u)
    (h:=dc.evolution.meas) dc.profile.data p (fun n => (dc.evolution.run n).full)
    dc.evolution.pos dc.evolution.thin (Lift.physical L _ v.a.p b.P)
    (by norm_num) (initial_mem dc).1 (initial_mem dc).2 dc.profile.data.law
    (initial_truncated dc) (reaction₀_mem dc) (reaction₀_fixed dc) (initial_fields dc) y

end Onset
end Resolved

end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
