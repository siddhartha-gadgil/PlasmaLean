/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastInventoryJoint

/-! # One-sided variation of the energy stored as fast helium -/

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


namespace Inventory

variable {G V : ℝ → ℝ} {A t : ℝ}

/-- A storage account starts empty, receives energy at rate at most A,
and can lose at most three times its instantaneous value per second. -/
structure Store (G V : ℝ → ℝ) (A : ℝ) : Prop where
  cont : ContinuousOn G (Icc 0 10)
  slope : ContinuousOn V (Ioo 0 10)
  change : ∀ u ∈ Ioo 0 10, HasDerivAt G (V u) u
  empty : G 0 = 0
  nonneg : ∀ u ∈ Icc 0 10, 0 ≤ G u
  upper : ∀ u ∈ Ioo 0 10, V u ≤ A
  lower : ∀ u ∈ Ioo 0 10, -3 * G u ≤ V u

theorem Store.cap (h : Store G V A) (ht : t ∈ Icc 0 10) : G t ≤ A*t := by
  have m : MonotoneOn (fun u => A*u-G u) (Icc (0:ℝ) 10) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (f':=fun u => A-V u) (convex_Icc ..)
      ((continuous_const.mul continuous_id).continuousOn.sub h.cont) ?_ ?_
    · rw [interior_Icc]
      intro u v
      simpa only [mul_one] using! ((((hasDerivAt_id' u).const_mul A).sub (h.change u v)).hasDerivWithinAt
        (s:=Ioo (0:ℝ) 10))
    · rw [interior_Icc]
      exact fun u v => sub_nonneg.mpr (h.upper u v)
  have j := m ⟨le_rfl,ht.1.trans ht.2⟩ ht ht.1
  simpa [h.empty] using j

theorem Store.retain (h : Store G V A) (hs : s ∈ Icc 0 t) (ht : t ≤ 10) :
    G s - G t ≤ 3*(A*s)*(t-s) := by
  have m : MonotoneOn (fun u => Real.exp (3*u)*G u) (Icc (0:ℝ) 10) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg
      (f':=fun u => Real.exp (3*u)*3*G u+Real.exp (3*u)*V u)
      (convex_Icc ..) ((by fun_prop : Continuous (fun u : ℝ => Real.exp (3*u))).continuousOn.mul h.cont) ?_ ?_
    · rw [interior_Icc]
      intro u v
      simpa only [mul_one] using! ((((hasDerivAt_id' u).const_mul 3).exp.mul (h.change u v)).hasDerivWithinAt
        (s:=Ioo (0:ℝ) 10))
    rw [interior_Icc]
    intro u v
    linarith only [mul_le_mul_of_nonneg_left (h.lower u v) (Real.exp_pos (3*u)).le]
  have k : s ∈ Icc (0:ℝ) 10 := ⟨hs.1,hs.2.trans ht⟩
  have j := m k ⟨hs.1.trans hs.2,ht⟩ hs.2
  have u : Real.exp (3*s-3*t)*G s ≤ G t := by
    rw [Real.exp_sub,div_mul_eq_mul_div,div_le_iff₀ (Real.exp_pos _)]
    simpa only [mul_comm] using j
  linarith only [u,mul_le_mul_of_nonneg_right (Real.add_one_le_exp (3*s-3*t)) (h.nonneg s k),
    mul_le_mul_of_nonneg_right (h.cap k) (sub_nonneg.mpr hs.2)]

end Inventory
end Fast
end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
