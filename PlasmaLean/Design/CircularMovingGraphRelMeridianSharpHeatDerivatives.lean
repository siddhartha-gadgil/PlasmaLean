/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelMeridianSharpHeatDiffusion

/-! # Derivatives of a moving Gaussian with a variable coefficient -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Bath.Burn Bath.Burn.Rel Rel.Mild CoilControl
open Rel.Kernel.Local.Reaction (Parameters)
open Rel.Transfer (Sensors)
open Fields MeasureTheory Set Filter Topology Metric Flight Flight.Species
open Pulse Cuts Real
open scoped RealInnerProductSpace Interval ContDiff NNReal
namespace Conduction.Transit.Heat

open Pulse Rel.Average Rel.Kernel Column.Change

variable {t u v s h b R r z x y L a A K : ℝ}


open Bath

def gradient (c d u v x y : ℝ) :=
  d * bell u x + c * (y * first u x + v * second u x)

def curvature (c d e u v w x y z : ℝ) :=
  e * bell u x + (2*d*y + c*z) * first u x +
    (2*d*v + c*(w+y^2)) * second u x +
    2*c*y*v * third u x + c*v^2 * fourth u x

variable {F U X f D E : ℝ → ℝ} {d e k m n l : ℝ}

theorem gradient_path (c : HasDerivAt F d t) (a : HasDerivAt U e t)
    (b : HasDerivAt X k t) (p : 0 < U t) :
    HasDerivAt (fun r => F r * bell (U r) (X r))
      (gradient (F t) d (U t) e (X t) k) t := c.fun_mul (bell_deriv a b p)

theorem curvature_path (c : HasDerivAt F (f t) t) (dc : HasDerivAt f m t)
    (a : HasDerivAt U (D t) t) (da : HasDerivAt D n t)
    (b : HasDerivAt X (E t) t) (db : HasDerivAt E l t)
    (p : 0 < U t) :
    HasDerivAt (fun r => gradient (F r) (f r) (U r) (D r) (X r) (E r))
      (curvature (F t) (f t) m (U t) (D t) n (X t) (E t) l) t := by
  have g := (dc.fun_mul (bell_deriv a b p)).fun_add (c.fun_mul
    ((db.fun_mul (first_deriv a b p)).fun_add (da.fun_mul (second_deriv a b p))))
  unfold gradient curvature
  convert g using 1
  ring

variable {W Y V : Space → ℝ} {i : Fin 3} {p : Space}

theorem rot_path (c : ContDiff ℝ ∞ W) (i : Fin 3) (p : Space) :
    HasDerivAt (AngleTest.curve W i p) (rot i W p) 0 := by
  have h := (c.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt 0 (orbit_tangent i p)
  rw [orbit_zero] at h
  rw [rot_fderiv (c.differentiable (by simp))]
  exact h

theorem gradient_rot (c : ContDiff ℝ ∞ W) (a : ContDiff ℝ ∞ Y)
    (b : ContDiff ℝ ∞ V) (pos : ∀ p, 0 < Y p) (i : Fin 3) (p : Space) :
    rot i (fun p => W p * bell (Y p) (V p)) p =
      gradient (W p) (rot i W p) (Y p) (rot i Y p) (V p) (rot i V p) := by
  have l : 0 < AngleTest.curve Y i p 0 := by simpa [AngleTest.curve,orbit_zero] using pos p
  have e := (gradient_path (rot_path c i p) (rot_path a i p) (rot_path b i p) l).deriv
  simp only [AngleTest.curve,Function.comp_apply,orbit_zero] at e
  exact e

theorem curvature_rot (c : ContDiff ℝ ∞ W) (a : ContDiff ℝ ∞ Y)
    (b : ContDiff ℝ ∞ V) (pos : ∀ p, 0 < Y p) (i : Fin 3) (p : Space) :
    rot i (rot i (fun p => W p * bell (Y p) (V p))) p =
      curvature (W p) (rot i W p) (rot i (rot i W) p)
        (Y p) (rot i Y p) (rot i (rot i Y) p) (V p) (rot i V p) (rot i (rot i V) p) := by
  have g {F : Space → ℝ} (cf : ContDiff ℝ ∞ F) :
      HasDerivAt (AngleTest.curve F i p) (AngleTest.curve (rot i F) i p 0) 0 := by
    simpa [AngleTest.curve,orbit_zero] using rot_path cf i p
  have ca {F : Space → ℝ} (cf : ContDiff ℝ ∞ F) : ContDiff ℝ ∞ (rot i F) :=
    rot_smooth (n:=∞) (by simpa using cf) _
  have l : 0 < AngleTest.curve Y i p 0 := by simpa [AngleTest.curve,orbit_zero] using pos p
  have e := (curvature_path (g c) (rot_path (ca c) i p) (g a) (rot_path (ca a) i p)
    (g b) (rot_path (ca b) i p) l).deriv
  simp only [AngleTest.curve,Function.comp_apply,orbit_zero] at e
  rw [funext (gradient_rot c a b pos i)]
  exact e

end Conduction.Transit.Heat
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
