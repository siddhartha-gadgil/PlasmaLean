/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularWallMotionEnergy

/-! # Physical pressure work of a moving interface -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow

open Set Fields Real
open PolynomialField Vacuum Design.RationalStellarator Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist

open Metric MeasureTheory Filter Topology

open MeasureTheory

def totalPressure (L μ p : ℝ) (X : Space → Space) (y : Space) : ℝ :=
  μ*p + ‖L • X y‖^2/2

namespace CurvedFace.Motion

variable {i : CurvedFace} (m : i.Motion)

def sweepIntegrand (P : Space → ℝ) (s : ℝ) (z : Plane) :=
  i.area z * ∫ r in (0:ℝ)..m.h z s, P (i.ray z r) * m.a z r

def swept (P : Space → ℝ) (s : ℝ) :=
  ∫ z, m.sweepIntegrand P s z ∂cellMeasure

def SweepIntegrable (P : Space → ℝ) (s : ℝ) : Prop :=
  Integrable (m.sweepIntegrand P s) cellMeasure ∧
    ∀ᵐ z ∂cellMeasure, IntervalIntegrable (fun r => P (i.ray z r) * m.a z r) volume 0 (m.h z s)

theorem sweep_work {L μ p q s : ℝ} (scale : L^2*m.t = μ*(p-q))
    (inside : m.SweepIntegrable (totalPressure L μ p i.X) s)
    (outside : m.SweepIntegrable (totalPressure L μ q i.Y) s) :
    2*((2*π)⁻¹)^2 * (m.swept (totalPressure L μ q i.Y) s -
      m.swept (totalPressure L μ p i.X) s) = L^2*m.work s := by
  have jump (z : Plane) (r : ℝ) :
      totalPressure L μ q i.Y (i.ray z r) * m.a z r -
        totalPressure L μ p i.X (i.ray z r) * m.a z r =
      L^2 * (i.difference m.t z r * m.a z r) := by
    simp only [totalPressure,difference,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs]
    linear_combination m.a z r * scale
  have eq : m.swept (totalPressure L μ q i.Y) s - m.swept (totalPressure L μ p i.X) s =
      L^2 * ∫ z, i.slab m.t m.a m.h s z ∂cellMeasure := by
    rw [swept,swept,← integral_sub outside.1 inside.1,← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [outside.2,inside.2] with z hy hx
    simp only [sweepIntegrand,slab]
    rw [← mul_sub,← intervalIntegral.integral_sub hy hx]
    simp only [jump,intervalIntegral.integral_const_mul]
    ring
  rw [eq,work,integral_const_mul]
  ring

end CurvedFace.Motion
end Persist

end PlasmaLean.Circular.Construction.Flow
