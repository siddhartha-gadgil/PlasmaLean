/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalQuadratic

/-! # Total thermal visits per electron at high angular scattering -/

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
open Gross.Tree.Kinetic Gross.Tree.Kinetic.Joint
open Rel.Kernel.Local.Reaction Rel.Transfer RelJump
open MeteredRun Conduction Planar.Kinetic

namespace WallPhysical
open Occupation.Variable Orbit

variable {τ β c ε M w Λ L F : ℝ} {v : Device τ β}
    {x : Zone v.a c 1} {y : Zone v.a c 0.9} {rate : Fin 6 → ℝ → ℝ}
    {S : ℝ → Ray.MatrixField} {u : Traces v} {J : Gaps u}
    {W : Set Space} {hi : Rel.Collision.A + 7000 ≤ F}
    {b : Family J x (Spatial.chargeUnit ε) M 10}
variable {D U : Set Space} {i : Fin 4} {E P : Measure Book}
variable {α : Fin 6 → ℝ} {d : BalancedPulse b W S w Λ L F hi (fun i t => α i / t ^ 3)}

variable {r : Measurement d} {s : SI.System univ} {δ γ θ R : ℝ}
variable {Q : Fin 4 → Measure Book}

def quadraticCost (b : Family J x (Spatial.chargeUnit ε) M 10) (S : ℝ → Ray.MatrixField)
    (w Λ L δ : ℝ) :=
  (∑ i, (2 * squareFee b S w Λ L δ i + 80 * WallBirth.bound b.P * squareFee b S w Λ L δ 2)) /
    count x J ε w Λ S

/-- The two rate powers are available on the original observation laws.
The faster decay uses the integrated field energy instead of a uniform
bound on the electric or magnetic field. -/
theorem Observed.decay (h : Observed r R s Q) (n : ∀ j, 0 ≤ α j)
    (pg : 0 < γ) (fl : Floor γ α) (pos : 0 < δ)
    (sep : ∀ a ∈ U, ∀ z ∈ launchSet v w Λ, δ ≤ dist a z) :
    impact Q U (count x J ε w Λ S) ≤ quadraticCost b S w Λ L δ / γ ^ 2 := by
  have pe : γ ≤ α 2 := fl 2
  have q (i : Fin 4) : Process (domain b.R Λ) s i (Q i) :=
    (h.brownian i).choose_spec.toProcess
  have k := WallBirth.bound_pos b.P
  have l (i : Fin 4) : 0 ≤ squareFee b S w Λ L δ i := by
    have m := h.free.paid (regular _ _) (q 2) n i
    exact WallDiffusion.squarePrice_nonneg i L pos (Process.slack_bounds k.le).1
      (measureReal_nonneg.trans m.entries)
      ((integral_nonneg (fun _ => sq_nonneg _)).trans m.force)
  unfold impact quadraticCost
  rw [div_right_comm _ _ (γ ^ 2)]
  conv_rhs => lhs; rw [Finset.sum_div]
  refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun i _ => ?_) (count_pos r).le
  refine (h.free.quadratic (regular _ _) (q i) (q 2) n (pg.trans_le (fl i))
    (pg.trans_le pe) pos sep).trans ?_
  rw [add_div, mul_div_assoc, mul_div_assoc (80 * _)]
  exact add_le_add
    (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left (l i) (by positivity)
      (pow_le_pow_left₀ pg.le (fl i) _)) (by norm_num))
    (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left (l 2) (by positivity)
      (pow_le_pow_left₀ pg.le pe _)) (by positivity))

end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
