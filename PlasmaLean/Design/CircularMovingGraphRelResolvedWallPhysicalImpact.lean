/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalPrice

/-! # Total thermal arrivals per initial electron -/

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

variable {r : Measurement d} {s : SI.System univ} {δ γ θ : ℝ}
variable {Q : Fin 4 → Measure Book}

/-- Total number of distinct thermal records visiting a set, per launch
electron. A continuing history is counted once, even on repeated visits.
A new record after a reaction can contribute again. -/
def impact (Q : Fin 4 → Measure Book) (U : Set Space) (n : ℝ) :=
  (∑ i, WallDiffusion.arrivals (Q i) U) / n

/-- One constant calculated from the launch for all target sets at gap
δ. It contains neither scattering coefficients nor the resulting fields. -/
def tariff (b : Family J x (Spatial.chargeUnit ε) M 10) (S : ℝ → Ray.MatrixField)
    (w Λ L δ : ℝ) :=
  (∑ i, (price b S w Λ L δ i + WallBirth.bound b.P * 10 * price b S w Λ L δ 2)) /
    count x J ε w Λ S

/-- Only the four thermal scattering coefficients need a positive floor. -/
def Floor (γ : ℝ) (α : Fin 6 → ℝ) := ∀ i : Fin 4, γ ≤ α i.castSucc.castSucc

/-- A bound on the total, allowing arbitrary relative thermal scattering
rates above γ and treating all four birth measures on the same solution. -/
theorem Global.impact_le (g : Global r s) (reg : Cuts.Regular D)
    (q : ∀ i, Process D s i (Q i)) (n : ∀ j, 0 ≤ α j)
    (pg : 0 < γ) (fl : Floor γ α) (pos : 0 < δ)
    (sep : ∀ a ∈ U, ∀ z ∈ launchSet v w Λ, δ ≤ dist a z) :
    impact Q U (count x J ε w Λ S) ≤ tariff b S w Λ L δ / γ := by
  have pe : γ ≤ α 2 := fl 2
  unfold impact tariff
  rw [div_right_comm _ _ γ]
  conv_rhs => lhs; rw [Finset.sum_div]
  refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun i _ => ?_) (count_pos r).le
  refine (g.arrivals reg (q i) (q 2) n (pg.trans_le (fl i)) (pg.trans_le pe) pos sep).trans ?_
  rw [add_div, mul_div_assoc]
  exact add_le_add
    (div_le_div_of_nonneg_left (price_nonneg r pos i) pg (fl i))
    (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left (price_nonneg r pos 2) pg pe)
      (mul_nonneg (WallBirth.bound_pos _).le (by norm_num)))

end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
