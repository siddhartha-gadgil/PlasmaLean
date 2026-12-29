/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphAuditHalfInverse
public import PlasmaLean.Design.CircularMovingGraphAuditHalfRecover

/-! # Uniform derivative estimates under a prescribed frame bound -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

open PhaseData Stress Metric Persist

namespace Persist.GraphMetric.HalfAudit
open WallL2

open CoilControl SmoothBoundary Frequency CurvedFace Fields.QSRank
open scoped Classical ComplexConjugate RealInnerProductSpace ContDiff ENNReal

variable {f w r s : Label} {U V : Plane → Plane} {E M : ℝ}

def directionPrice (B : ℝ) := 4 * (price B)^2 * (10 + 2 * B^2 * (2*π)^2)

theorem direction_pos (B : ℝ) : 0 ≤ directionPrice B := by
  unfold directionPrice
  positivity

private theorem four (a b c d : ℝ) :
    (a+b-c-d)^2 ≤ 4*(a^2+b^2+c^2+d^2) := by
  nlinarith only [sq_nonneg (a-b),sq_nonneg (a+c),sq_nonneg (a+d),
    sq_nonneg (b+c),sq_nonneg (b+d),sq_nonneg (c-d)]

private theorem collect {A C B t : ℝ} (ac : A + C ≤ 10 * E) (p : 0 ≤ E)
    (m : 0 ≤ t) (v : 0 ≤ M) :
    4 * (A * price B ^ 2 * M + C * price B ^ 2 * M +
      t * ((price B * B)^2 * ((2*π)^2 * M)) +
      t * ((price B * B)^2 * ((2*π)^2 * M))) ≤ directionPrice B * (E+t) * M := by
  have e : A + C + 2 * B^2 * (2*π)^2 * t ≤ (10 + 2 * B^2 * (2*π)^2) * (E+t) := by
    linarith only [ac,m,mul_nonneg (show 0 ≤ 2 * B^2 * (2*π)^2 by positivity) p]
  unfold directionPrice
  exact (le_of_eq (by ring)).trans
    (le_trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left e (by positivity : 0 ≤ 4 * price B ^ 2)) v)
      (le_of_eq (by ring)))

variable {A C B : ℝ}

theorem direction (h : Square f) (u : BoundedFrame U V B)
    (x : Price f U A) (y : Price f V C) (ac : A + C ≤ 10 * E) (p : 0 ≤ E)
    {d : Plane} (hd : ‖d‖ ≤ 1) (S : Finset FaceMode) (a : Mode) :
    WallL2.response (fun _ => d) f (RealPoly S a) ^ 2 ≤
      directionPrice B * (E + mass f) * modeMass S a := by
  obtain ⟨r,s,cr,cs,eq⟩ := u.solve hd
  rw [recover (w := RealPoly S a) h u.cu.continuous u.cv.continuous cr.1 cs.1 (facePoly_real_smooth S a) eq]
  have er := error_bound h u.cu.continuous (fun q => (u.u q).1) cr S a
  have es := error_bound h u.cv.continuous (fun q => (u.v q).1) cs S a
  have nn : 0 ≤ modeMass S a := (Finset.sum_nonneg
    (fun k _ => sq_nonneg ‖a k‖)).trans (poly_le S a)
  exact (four _ _ _ _).trans ((mul_le_mul_of_nonneg_left
    (add_le_add (add_le_add (add_le_add (x r _ cr S a) (y s _ cs S a)) er) es)
    (by norm_num : (0:ℝ) ≤ 4)).trans (collect ac p (mass_nonneg f) nn))

end Persist.GraphMetric.HalfAudit
end PlasmaLean.Circular.Construction.Flow
