/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphAuditHalfDensity

/-! # Intrinsic half-derivative estimate, uniform on a prescribed class of frames -/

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

variable {i : CurvedFace} {A B m : ℝ}

/-- Tangent vector fields have label components U and V. The surface pairing
contains exactly one factor of area density. -/
def integral (i : CurvedFace) (f : Label) (U : Plane → Plane) (w : Label) :=
  ∫ q, i.area q * f q * fderiv ℝ w q (U q) ∂cellMeasure

def Hypothesis (i : CurvedFace) (f : Label) (U V : Plane → Plane) (m : ℝ) :=
  ∀ w : Label, ContDiff ℝ ∞ w → Periodic w →
    |integral i f U w| + |integral i f V w| ≤ m * √(halfCost (loadCoeff w))

theorem response (i : CurvedFace) (f : Label) (U : Plane → Plane) (w : Label) :
    WallL2.response (i.area • U) f w = integral i f U w := by
  unfold WallL2.response integral
  apply integral_congr_ae
  filter_upwards with q
  rw [Pi.smul_apply',map_smul,smul_eq_mul]
  ring

theorem Hypothesis.squared (hp : Hypothesis i f U V m) :
    Tests f (i.area • U) (m^2) ∧ Tests f (i.area • V) (m^2) := by
  constructor
  all_goals
    intro w cw pw
    rw [response]
    have t := hp w cw pw
    have cost : 0 ≤ halfCost (loadCoeff w) :=
      tsum_nonneg fun k => mul_nonneg (zero_le_one.trans (halfWeight_one k)) (sq_nonneg _)
    have s := pow_le_pow_left₀ (add_nonneg (abs_nonneg _) (abs_nonneg _)) t 2
    rw [mul_pow,Real.sq_sqrt cost] at s
    apply le_trans _ s
    rw [← sq_abs]
    apply pow_le_pow_left₀ (abs_nonneg _)
    first | exact le_add_of_nonneg_right (abs_nonneg _) | exact le_add_of_nonneg_left (abs_nonneg _)

def C₀ (A B : ℝ) := constant (2*A*B) * A

theorem C₀_pos (g : Geometry i A) (B : ℝ) : 0 < C₀ A B :=
  mul_pos (constant_pos _) (zero_lt_one.trans_le g.one)

theorem physical (g : Geometry i A) (h : Square f) (p : 0 ≤ E)
    (x : Estimate f (constant (2*A*B) * (E + mass f))) :
    Estimate f (C₀ A B * E + C₀ A B * weightedRow i f f) := by
  refine x.weaken ?_
  rw [← mul_add,C₀,mul_assoc (constant _),mul_add A]
  exact mul_le_mul_of_nonneg_left (add_le_add (le_mul_of_one_le_left p g.one) (g.mass h))
    (constant_pos _).le

/-- Both the unweighted label L² convention and the surface L² convention
are uniform. The upper bounds A and B may be fixed before choosing the
surface, the two fields, the height and the test constant. -/
theorem half (g : Geometry i A) (u : BoundedFrame U V B) (h : Square f)
    (hp : Hypothesis i f U V m) :
    Estimate f (constant (2*A*B) * (m^2 + mass f)) ∧
    Estimate f (C₀ A B * m^2 + C₀ A B * weightedRow i f f) := by
  have x := intrinsic h (g.control u) hp.squared.1 hp.squared.2 (sq_nonneg _)
  exact ⟨x,physical g h (sq_nonneg _) x⟩

theorem uniform (i : CurvedFace) (B : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (U V : Plane → Plane) (f : Label) (m : ℝ),
      BoundedFrame U V B → Square f → Hypothesis i f U V m →
      Estimate f (C * (m^2 + weightedRow i f f)) := by
  obtain ⟨A,g⟩ := geometry i
  refine ⟨C₀ A B,C₀_pos g B,?_⟩
  intro U V f m u h hp
  rw [mul_add]
  exact (half g u h hp).2

end Persist.GraphMetric.HalfAudit
end PlasmaLean.Circular.Construction.Flow
