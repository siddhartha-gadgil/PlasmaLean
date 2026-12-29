/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialRelaxComponent

/-! # Exact angular differences for successive annular moments -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Bath.Burn Bath.Burn.Rel Rel.Mild CoilControl
open Rel.Kernel.Local.Reaction (Parameters)
open Rel.Transfer (Sensors)
open Fields MeasureTheory Set Filter Topology Metric Flight Flight.Species
open Pulse Cuts PhaseData
open Burn.Operating hiding I Layer SpatialLedger SpatialErrors
open Spatial Stress Forms Contract Design.RationalStellarator PolynomialField
open Rel.Kernel Vacuum Bath.Burn.Retain MeteredRun
open scoped NNReal RealInnerProductSpace
open MaxwellGroup Column

open scoped ContDiff ENNReal
namespace Relaxation

namespace Window
open Bath Rel.Average Column.Change Conduction.Transit
variable (w : Window)

theorem lap (n : ℕ) (m : ℝ) (E p : Space) :
    AngleTest.lap (w.component n m E) p = -2 * w.component n m E p := by
  let k := w.weight n p * (Collision.H m p)⁻¹
  have e (v : Space) (h : ‖v‖ = ‖p‖) :
      w.component n m E v = k * Harmonic.linear E v := by
    simp only [component,V,real_inner_smul_left,k,weight,gate,q,Collision.H,h,
      Harmonic.linear,mul_assoc]
  have d (i : Fin 3) : AngleTest.curve (w.component n m E) i p =
      AngleTest.curve (fun v => k * Harmonic.linear E v) i p :=
    funext fun s => e _ ((axisRotation i s).norm_map _)
  have g : AngleTest.lap (w.component n m E) p =
      AngleTest.lap (fun v => k * Harmonic.linear E v) p := by simp only [AngleTest.lap,d]
  rw [g,Heat.lap_const,Harmonic.linear_lap,e p rfl,Harmonic.linear]
  ring

def strength (α : ℝ) := 2 * α / w.a^3

theorem strength_pos {α : ℝ} (pa : 0 < α) : 0 < w.strength α :=
  div_pos (by positivity) (pow_pos w.pa _)

/-- The singular generator is evaluated exactly. The identity includes
zero momentum, where the compact gate vanishes on a neighbourhood. -/
theorem angular (α : ℝ) (n : ℕ) (m : ℝ) (E p : Space) :
    α / ‖p‖^3 * AngleTest.lap (w.component n m E) p =
      -(w.strength α) * (w.component n m E p - w.component (n+1) m E p) := by
  rw [w.lap]
  have e : w.component (n+1) m E p = w.q p * w.component n m E p := by
    simp only [component,weight,pow_succ]
    ring
  rw [e,q,strength]
  have := w.pa
  rcases eq_or_ne p 0 with h|h
  · simp [h]
  have := norm_pos_iff.mpr h
  field_simp
  ring

end Window

end Relaxation
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
