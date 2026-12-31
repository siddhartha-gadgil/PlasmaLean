/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalShiftBoundLoss

/-! # Uniform spatial bounds for thermal occupation and termination -/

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

open Gross.Tree.Kinetic Gross.Tree.Kinetic.Joint Occupation.Variable Orbit
open WallDiffusion

namespace Shift
variable {U D : Set Space} {i : Fin 4} {P E : Measure Book} {δ l C : ℝ}
    {Q : Fin 4 → Measure Book}

variable {A R : Set Space}

/-- The total residence time over a spatial cell has the same density bound as
a snapshot multiplied by the ten-second duration. -/
theorem occupation_volume (r : Physical d L hi α K) (o : Cuts.Regular D)
    (m : MeasurableSet A) (i : Fin 4) :
    occupied D r.system i 0 10 (evaluated A) ≤ volume A * (10 * stockCap b L) := by
  have p : MeasurableSet (evaluated A) := m.preimage measurable_snd.fst
  rw [← lintegral_indicator_one p]
  have k := sweep r o m i (measurable_const (a:=(1 : ℝ≥0∞)))
  rw [lintegral_const,one_mul] at k
  refine le_trans ?_ (k.trans (mul_le_mul_left (measure_mono inter_subset_left) _))
  apply lintegral_mono
  intro z
  by_cases j : z.2.1 ∈ A <;> simp [Occupation.read,evaluated,j]

theorem occupancy_price (r : Physical d L hi α K) (o : Cuts.Regular D)
    (i : Fin 4) (m : MeasurableSet A) (u : volume A ≠ ⊤) :
    (occupied D r.system i 0 10).real {z | z.2.1 ∈ A} ≤
      volume.real A * (10 * stockCap b L).toReal := by
  have := stockCap_finite b L
  rw [measureReal_def,measureReal_def,← ENNReal.toReal_mul]
  exact ENNReal.toReal_mono (by finiteness) (occupation_volume r o m i)

/-- Terminations include both deaths during the pulse and the survivors
accounted for at ten seconds. -/
theorem exit_price (r : Physical d L hi α K) (o : Cuts.Regular D)
    (q : Process D r.system i P) (m : MeasurableSet A) (u : volume A ≠ ⊤) :
    P.real {z | (z last).2.1 ∈ A} ≤ volume.real A *
      (stockCap b L + ENNReal.ofReal (WallBirth.removal b.P) * (10 * stockCap b L)).toReal := by
  have p : MeasurableSet (evaluated A) := m.preimage measurable_snd.fst
  have k : P {z | (z last).2.1 ∈ A} = outgoing D r.system i 0 10 (evaluated A) := by
    rw [Gross.Tree.Kinetic.outgoing, ← q.removals, Measure.map_apply (measurable_pi_apply last) p]
    rfl
  have := stockCap_finite b L
  rw [measureReal_def,k,measureReal_def,← ENNReal.toReal_mul]
  apply ENNReal.toReal_mono (by finiteness)
  have h := loss_measure r o i 0 10 (evaluated A)
  rw [smul_apply,smul_eq_mul] at h
  rw [Gross.Tree.Kinetic.outgoing,add_apply,mul_add,mul_left_comm (volume A)
    (ENNReal.ofReal (WallBirth.removal b.P))]
  exact add_le_add (slice r D m i 10)
    (h.trans (mul_le_mul_right (occupation_volume r o m i) _))

end Shift
end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
