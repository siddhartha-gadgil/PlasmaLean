/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Theory.Fields.QSBallEstimate
public import PlasmaLean.Design.CircularMovingGraphRelResolvedFieldMajorant

/-! # Physical bulk estimates for the smooth preparation -/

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


namespace Measurement

/-- Squared changes are divided by the cube of the physical length,
uniformly over the closed pulse. All three observables use their own
actual time zero reading of the smoothed preparation. -/
structure Bulk (r : Measurement d) (E B Z : ℝ) : Prop where
  electric : ∀ t ∈ Icc (0:ℝ) 10, SquareBound (vesselSI v Λ) (SI.light*Λ) E
    (r.system.E t - r.system.E 0)
  magnetic : ∀ t ∈ Icc (0:ℝ) 10, SquareBound (vesselSI v Λ) (SI.light*Λ) B
    (r.system.B t - r.system.B 0)
  pressure : ∀ t ∈ Icc (0:ℝ) 10, ∀ X Y : Space, ‖X‖ ≤ 1 → ‖Y‖ ≤ 1 →
    SquareBound univ (SI.light*Λ) Z (r.stressSI t X Y - r.stressSI 0 X Y)

theorem bulk (g : Radials b y L hi)
    (u : Compared r.cells x y Λ (K*Λ^2)) (f : FieldsCompared d (K*Λ^2)) :
    Bulk r (eScale ε ^ 2 * SI.light^3 * K / SI.light^2)
      (bScale ε ^ 2 * SI.light^3 * K / SI.light^2)
      (stressBudget b.P b.N L * K / SI.light^2) := by
  constructor
  · intro t ht
    have m := (r.field_meas t).1.sub (r.field_meas 0).1
    exact Majorant.square_bound (r.field_cost f ht).1 d.length m.aestronglyMeasurable
      (le_of_eq (by ring))
  · intro t ht
    have m := (r.field_meas t).2.sub (r.field_meas 0).2
    exact Majorant.square_bound (r.field_cost f ht).2 d.length m.aestronglyMeasurable
      (le_of_eq (by ring))
  intro t ht X Y hx hy
  have m (t : ℝ) :=
    r.stress_test_meas t hx (Y:=fun _ => Y) continuous_const (fun _ => hy)
  exact Majorant.square_bound (pressure_cost g u ht hx hy) d.length ((m t).sub (m 0)).restrict
    (le_of_eq (by ring))

end Measurement

end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
