/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastNeutronGates

/-! # Endpoint classification of first exits from convex regions -/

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

namespace Ballistic
open Pulse.Sample MaxwellGroup
variable {φ : Point → ℝ} {t T K : ℝ} {Z V : ℝ → RelJump.Square}

namespace Passage
variable {A : Set Space} {q : Space → ℝ} {R : Cloud}

theorem inside (a : Convex ℝ A) {z : Point} {u : ℝ}
    (x : z.1 ∈ A) (y : (shift (t-s) z).1 ∈ A) (h : u ∈ Icc s t) :
    (shift (u-s) z).1 ∈ A := by
  rcases (h.1.trans h.2).eq_or_lt with e|e
  · rw [show u = s by linarith [h.1,h.2],sub_self,shift_zero]
    exact x
  let b := (u-s)/(t-s)
  have p := sub_pos.mpr e
  have m : b ≤ 1 := (div_le_one p).mpr (sub_le_sub_right h.2 _)
  have n : 0 ≤ b := div_nonneg (sub_nonneg.mpr h.1) p.le
  convert a x y (sub_nonneg.mpr m) n (sub_add_cancel 1 b) using 1
  change z.1 + (u-s) • speed z.2 =
    (1-b) • z.1 + b • (z.1 + (t-s) • speed z.2)
  rw [smul_add,smul_smul,show b*(t-s) = u-s from div_mul_cancel₀ _ p.ne',
    sub_smul (1:ℝ) b,one_smul]
  abel

theorem first_exit (a : Convex ℝ A) (h : s ≤ t) (z : Point) :
    passed A true t s z ↔ z.1 ∈ A ∧
      ∃ u ∈ Icc s t, (shift (u-s) z).1 ∉ A := by
  change _ ∧ _ ↔ _
  constructor
  · exact fun k => ⟨k.1,t,⟨h,le_rfl⟩,k.2⟩
  rintro ⟨x,u,b,m⟩
  exact ⟨x,fun y => m (inside a x y b)⟩

end Passage

end Ballistic

end Fast

end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
