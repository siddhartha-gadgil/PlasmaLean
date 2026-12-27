/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphCutInventoryTransfer

/-! # Directed velocity corrections at vacuum in clipped measuring cells -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist.GraphMetric
open PhaseData Frequency CoilControl CoilControl.SmoothBoundary CurvedFace
open scoped RealInnerProductSpace ContDiff
open Fields.QSRank
namespace Cuts

namespace Cube
open Bath.Burn.Retain
open scoped NNReal

/-- Whole-cell and clipped moments of a species. Use velocities scaled
by the square root of half the particle mass, so the kinetic diagnostic
integrand before centering is the squared norm. -/
structure Sample where
  N : ℝ
  P : Space
  n : ℝ
  p : Space

namespace Sample

def center (x : Sample) : Space := x.N⁻¹ • x.P

def directed (x : Sample) : ℝ := 2*⟪x.center,x.p⟫ - x.n*‖x.center‖^2

structure Capped (x : Sample) (V : ℝ) : Prop where
  full : ‖x.P‖ ≤ x.N*V
  cut : ‖x.p‖ ≤ x.n*V
  positive : 0 ≤ x.n
  part : x.n ≤ x.N

variable {x y : Sample} {V : ℝ}

theorem Capped.center (a : x.Capped V) (pv : 0 ≤ V) : ‖x.center‖ ≤ V := by
  rcases (a.positive.trans a.part).eq_or_lt with h|h
  · simpa [Sample.center,← h] using pv
  rw [Sample.center,norm_smul,Real.norm_of_nonneg (inv_pos.mpr h).le,inv_mul_le_iff₀ h]
  exact a.full

theorem Capped.total (a : x.Capped V) : x.N • x.center = x.P := by
  rcases (a.positive.trans a.part).eq_or_lt with h|h
  · have p : x.P = 0 := norm_eq_zero.mp (le_antisymm
      (by simpa only [← h,zero_mul] using a.full) (norm_nonneg _))
    rw [← h,zero_smul,p]
  rw [Sample.center,smul_inv_smul₀ h.ne']

/-- Only the mean multiplied by a count needs to be Lipschitz through vacuum. -/
theorem Capped.weighted (a : x.Capped V) (b : y.Capped V) (pv : 0 ≤ V) :
    y.n * ‖x.center - y.center‖ ≤ ‖x.P-y.P‖ + |x.N-y.N| *V := by
  have e : y.N • (x.center - y.center) = x.P-y.P + (y.N-x.N) • x.center := by
    rw [smul_sub,b.total,sub_smul,a.total]
    abel
  apply le_trans (mul_le_mul_of_nonneg_right b.part (norm_nonneg _))
  conv_lhs => rw [← Real.norm_of_nonneg (b.positive.trans b.part),← norm_smul,e]
  refine (norm_add_le _ _).trans (add_le_add le_rfl ?_)
  rw [norm_smul,Real.norm_eq_abs,abs_sub_comm]
  exact mul_le_mul_of_nonneg_left (a.center pv) (abs_nonneg _)

theorem Capped.square (a : x.Capped V) (b : y.Capped V) (pv : 0 ≤ V) :
    |‖x.center‖^2 - ‖y.center‖^2| ≤ ‖x.center - y.center‖*(2*V) := by
  rw [sq_sub_sq,abs_mul,abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _)),mul_comm]
  exact mul_le_mul (abs_norm_sub_norm_le _ _) (by linarith only [a.center pv,b.center pv])
    (by positivity) (norm_nonneg _)

theorem Capped.pair (a : x.Capped V) (b : y.Capped V) (pv : 0 ≤ V) :
    |⟪x.center,x.p⟫-⟪y.center,y.p⟫| ≤
      V*‖x.p-y.p‖ + y.n*‖x.center-y.center‖*V := by
  have e : ⟪x.center,x.p⟫-⟪y.center,y.p⟫ =
      ⟪x.center,x.p-y.p⟫ + ⟪x.center-y.center,y.p⟫ := by
    rw [inner_sub_right,inner_sub_left]
    ring
  rw [e]
  apply (abs_add_le _ _).trans
  refine add_le_add ((abs_real_inner_le_norm _ _).trans
    (mul_le_mul_of_nonneg_right (a.center pv) (norm_nonneg _))) ?_
  exact (abs_real_inner_le_norm _ _).trans
    ((mul_le_mul_of_nonneg_left b.cut (norm_nonneg _)).trans_eq (by ring))

theorem Capped.scalar (a : x.Capped V) (b : y.Capped V) (pv : 0 ≤ V) :
    |x.n*‖x.center‖^2-y.n*‖y.center‖^2| ≤
    |x.n-y.n| * V^2 + y.n*‖x.center-y.center‖*(2*V) := by
  rw [show x.n*‖x.center‖^2-y.n*‖y.center‖^2 =
    (x.n-y.n)*‖x.center‖^2 + y.n*(‖x.center‖^2-‖y.center‖^2) by ring]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul,abs_of_nonneg (sq_nonneg ‖x.center‖),abs_of_nonneg b.positive,mul_assoc y.n]
  exact add_le_add
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (a.center pv) 2)
      (abs_nonneg _))
    (mul_le_mul_of_nonneg_left (a.square b pv) b.positive)

/-- The singular-looking quotient in the mean causes no singularity in
the clipped directed correction. No positive lower bound on density. -/
theorem Capped.difference (a : x.Capped V) (b : y.Capped V) (pv : 0 ≤ V) :
    |x.directed-y.directed| ≤
      2*V*‖x.p-y.p‖ + V^2 * |x.n-y.n| + 4*V*(‖x.P-y.P‖ + |x.N-y.N| * V) := by
  have e := mul_le_mul_of_nonneg_right (a.weighted b pv) pv
  have u := abs_le.mp (a.pair b pv)
  have v := abs_le.mp (a.scalar b pv)
  unfold directed
  rw [abs_le]
  constructor <;> linarith only [e,u.1,u.2,v.1,v.2]

end Sample

end Cube
end Cuts
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
