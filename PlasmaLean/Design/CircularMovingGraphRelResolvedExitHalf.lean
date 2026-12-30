/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedExitResidents

/-! # Kinetic exit mass bounded by half the gross fraction of the starting population -/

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

variable {A : Set Space} {X : Gross.Angle → Space} {U : Space} {R Z : ℝ → ℝ → ℝ}
    {δ ρ l frac joules : ℝ}

open Gross.Clock Gross.Cone
variable {D : Set Space}

namespace Measurement
variable (r : Measurement d)

variable (h : d.Preserved y r.cells)
variable (k : ObservationDomain v W w Λ A D)
include h k

open Crossing
variable {P : Measure Gross.Tree.Kinetic.Book}

/-- The launch inventory is precisely the mass of this set of active
histories. No normalization to unit total intensity is used. -/
theorem residents_at_zero {B : Set Space} (m : MeasurableSet B)
    (q : B ⊆ protectedSI v W w Λ) (i : PulseSpecies)
    (g : Gross.Tree.Kinetic.Process D r.system (position i) P) :
    P (residents B 0) = ENNReal.ofReal (Gross.population r.input.state.signals B i) := by
  have a : (0:ℝ) ∈ I := by norm_num [I]
  have b := q.trans k.inner
  have j : volume B ≠ ⊤ :=
    measure_ne_top_of_subset b k.regular.bd.measure_lt_top.ne
  have l : IsFiniteMeasure (Gross.phase x (position i) 0) :=
    (integrable_const_iff_isFiniteMeasure (one_ne_zero : (1:ℝ) ≠ 0)).mp
      (phase_integrable a _ continuous_const)
  have u : 0 < 10^20 * launchShare i := by cases i <;> norm_num [launchShare]
  rw [active_count g a m b,r.stock h m q,ENNReal.ofReal_mul' u.le,
    measureReal_def,ENNReal.ofReal_toReal j,mul_comm (volume B),← setLIntegral_const]
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem m] with z hz
  have e := (r.fixed_quiet h a (q hz)).number i
  rw [SI.phase_number,r.phase_quiet h a (q hz),SI.System.launch_number,mul_one] at e
  rw [r.phase_quiet h a (q hz),← e,measureReal_def,ENNReal.ofReal_toReal (measure_ne_top _ _)]

/-- The left hand side counts any history with at least one outward
passage on its lifetime. It includes entries after time zero. -/
theorem half_gross (p : 0 < ρ) (q : closure (ball U ρ) ⊆ protectedSI v W w Λ)
    (j : PulseSpecies) (g : Gross.Tree.Kinetic.Dynamics D r.system (position j) P)
    (u : Gross.amount x (Gross.sphereChart U ρ) (position j) (fun _ => 1) I ≤
      frac * Gross.population r.input.state.signals (ball U ρ) j) :
    P (Crossing.exits U ρ I) ≤ ENNReal.ofReal (frac/2) * P (residents (ball U ρ) 0) := by
  have e := r.exits_le_count h measurableSet_Icc Subset.rfl p q j g (σ:=1) (by norm_num)
  have f := (Gross.sphere_range U p).trans (frontier_subset_closure.trans q)
  have a := subset_closure.trans q
  have s : 0 < Gross.population r.input.state.signals (ball U ρ) j := by
    rw [r.stock h measurableSet_ball a]
    exact Gross.initial_pos (Gross.ball_volume_pos U p) j
  rw [r.count_half h f (Gross.ball_chart U p le_rfl).smooth (σ:=1) (by norm_num)
    measurableSet_Icc Subset.rfl] at e
  rw [r.residents_at_zero h k measurableSet_ball a j g.toProcess,← ENNReal.ofReal_mul' s.le]
  exact e.trans (ENNReal.ofReal_le_ofReal (by linarith only [u]))

end Measurement

end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
