/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphAuditHalfFourier

/-! # An elementary integral formula for the half derivative -/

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

/-- Recover the half weight by integrating the quadratic resolvent. -/
def ratio (t : ℝ) (k : FaceMode) :=
  halfWeight k ^ 2 / (halfWeight k ^ 2 + t ^ 2)

def energy (S : Finset FaceMode) (a : Mode) (t : ℝ) :=
  ∑ k ∈ S, ratio t k * ‖a k‖^2

private def area := ∫ t : ℝ, (1+t^2)⁻¹

private theorem area_pos : 0 < area :=
  integral_pos_of_integrable_nonneg_ne_zero (x := 0)
    (by fun_prop (disch := intro t; positivity)) integrable_inv_one_add_sq
    (fun t => by simp only [Pi.zero_apply]; positivity) (by simp)

private theorem ratio_mass (k : FaceMode) :
    ∫ t : ℝ, ratio t k = area * halfWeight k := by
  have p := zero_lt_one.trans_le (halfWeight_one k)
  have eq : (fun t => ratio t k) = fun t => (1 + (t / halfWeight k)^2)⁻¹ := by
    funext t
    unfold ratio
    field_simp
  rw [eq,Measure.integral_comp_div (fun t => (1+t^2)⁻¹),abs_of_pos p,smul_eq_mul,mul_comm]
  rfl

private theorem ratio_int (k : FaceMode) :
    Integrable (fun t : ℝ => ratio t k) volume :=
  Integrable.of_integral_ne_zero (by
    rw [ratio_mass]
    exact (mul_pos area_pos (zero_lt_one.trans_le (halfWeight_one k))).ne')

private theorem integrable (S : Finset FaceMode) (a : Mode) :
    Integrable (energy S a) volume :=
  integrable_finsetSum S fun k _ => (ratio_int k).mul_const _

private theorem integral (S : Finset FaceMode) (a : Mode) :
    (∫ t : ℝ, energy S a t) = area * cost S a := by
  unfold energy
  rw [integral_finsetSum S (fun k _ => (ratio_int k).mul_const (‖a k‖^2)),cost,Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ => by rw [integral_mul_const,ratio_mass,mul_assoc]

theorem integrate {S T : Finset FaceMode} {a b : Mode}
    (e : ∀ t, energy T b t ≤ M * energy S a t) : cost T b ≤ M * cost S a := by
  have h := integral_mono (integrable T b) ((integrable S a).const_mul M) e
  rw [integral,integral_const_mul,integral,mul_left_comm] at h
  exact le_of_mul_le_mul_left h area_pos

end Persist.GraphMetric.HalfAudit
end PlasmaLean.Circular.Construction.Flow
