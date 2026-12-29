/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedGrossPhysicalBall

/-! # Inverse physical radius law for oriented count and heat -/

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

open Real

theorem unit_coefficients (x : Zone v.a c 1) :
    (∀ i, 0 < Gross.countCost x Gross.spherePoint (ball 0 1) i) ∧
    0 < Gross.energyCost x Gross.spherePoint (ball 0 1) := by
  have m : π ∈ Ioo (0:ℝ) (2*π) := ⟨pi_pos,by linarith [pi_pos]⟩
  have h := Gross.chart_positive x _ Gross.sphere_smooth (π,π) ⟨m,m⟩ Gross.sphere_normal
  have i := Gross.initial_pos (Gross.ball_volume_pos (0:Space) one_pos)
  exact ⟨fun j => div_pos (h j) (i j),div_pos (positive_heat Gross.sphere_smooth (h .electron)) (i _)⟩

theorem ratio_identity (a : ℝ) {b : ℝ} (p : 0 < b) (q : 0 < ρ) :
    (ρ^2 * a / 2) / (ρ^3 * b) = (a/b) / (2*ρ) := by
  field_simp

namespace Measurement
variable (r : Measurement d)
variable (h : d.Preserved y r.cells)
include h

/-- Here ρ is in metres and the center is (light·Λ)U. One direction
already has unbounded transport relative to the content of a small cell. -/
theorem sphere_ratios (k : v.Fits U δ) (j : ρ ∈ Ioc (0:ℝ) ((SI.light*Λ)*δ))
    {σ : ℝ} (s : |σ| = 1) :
    let o := (SI.light*Λ) • U
    let N := Gross.population r.input.state.signals (ball o ρ)
    let X := Gross.sphereChart o ρ
    (∀ i, r.count X i σ I / N i = Gross.countCost x Gross.spherePoint (ball 0 1) i / (2*ρ)) ∧
    r.joulesAt X σ I / N .electron = Gross.energyCost x Gross.spherePoint (ball 0 1) / (2*ρ) := by
  have f := r.physical_sphere h k j
  have c := (Gross.ball_chart ((SI.light*Λ) • U) j.1 le_rfl).smooth
  have a := Gross.initial_pos (Gross.ball_volume_pos (0:Space) one_pos)
  dsimp only
  constructor
  · intro i
    rw [r.count_half h f c s measurableSet_Icc Subset.rfl,r.ball_population h k j,
      Gross.sphereChart,Gross.amount_resize,ratio_identity _ (a i) j.1,Gross.countCost]
  rw [r.joules_half h f c s measurableSet_Icc Subset.rfl,r.ball_population h k j,
    Gross.sphereChart,Gross.energy]
  simp_rw [Gross.amount_resize]
  rw [← Finset.mul_sum,ratio_identity _ (a .electron) j.1,Gross.energyCost,Gross.energy]

end Measurement

end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
