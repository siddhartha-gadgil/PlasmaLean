/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphAuditHalfEndpoints
public import PlasmaLean.Design.CircularMovingGraphAuditHalfInterpolate

/-! # The C¹ multiplier estimate at half order -/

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

private theorem coeff_lin {f g : Label} (h : Square f) (l : Square g) (s : ℝ) :
    loadCoeff (s • f + g) = s • loadCoeff f + loadCoeff g := by
  funext k
  have p : 2*(π:ℂ) ≠ 0 := mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr pi_pos.ne')
  apply mul_left_cancel₀ (pow_ne_zero 2 p)
  rw [Pi.add_apply,Pi.smul_apply,Complex.real_smul,mul_add,mul_left_comm _ (s:ℂ),
    ← coeff_integral h k,← coeff_integral l k,← coeff_integral ((h.const_smul s).add l) k,
    ← integral_const_mul,← integral_add ((wave_int h k).const_mul _) (wave_int l k)]
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,Complex.ofReal_add,Complex.ofReal_mul,
    add_mul,mul_assoc]

theorem output_lin (S : Finset FaceMode) (c : Continuous r)
    (s : ℝ) (a b : Mode) : output S r (s • a + b) = s • output S r a + output S r b := by
  have h (a : Mode) : Square (r * RealPoly S a) :=
    mem (c.mul (facePoly_real_smooth S a (n:=1)).continuous) 2
  have e : r * RealPoly S (s • a + b) = s • (r * RealPoly S a) + r * RealPoly S b := by
    ext q
    have v : facePoly S (s • a + b) q = s • facePoly S a q + facePoly S b q := by
      simp only [facePoly,Pi.smul_apply,Pi.add_apply,add_mul,smul_mul_assoc,
        Finset.sum_add_distrib,Finset.smul_sum]
    simp only [Pi.add_apply,Pi.smul_apply,Pi.mul_apply,RealPoly,Function.comp_apply,
      v,map_add,map_smul,smul_eq_mul]
    ring
  unfold output
  rw [e,coeff_lin (h a) (h b)]

theorem multiplier (b : C1 r M) (S : Finset FaceMode) (a : Mode) :
    Summable (fun k => halfWeight k * ‖loadCoeff (r * RealPoly S a) k‖^2) ∧
    halfCost (loadCoeff (r * RealPoly S a)) ≤ 5 * M^2 * modeMass S a := by
  apply total
  intro T
  have h := interpolate S T (output_lin S b.1.continuous)
    (zero_bound b S T) (one_bound b S T) a
  exact h.trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum
    (fun k _ => mul_le_mul_of_nonneg_right (weight_bound k) (sq_nonneg _))) (by positivity))

end Persist.GraphMetric.HalfAudit
end PlasmaLean.Circular.Construction.Flow
