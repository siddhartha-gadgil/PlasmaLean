/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteLiftDerivative

/-! # Reference area and the cubic height estimate -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist.GraphMetric
open Metric PhaseData CoilControl CoilControl.SmoothBoundary
open Fields.QSRank
open scoped RealInnerProductSpace ContDiff
open CurvedFace Frequency
namespace FiniteLift


theorem mass_row (i : CurvedFace) :
    ∃ B ≥ (0:ℝ), ∀ f : Label, Continuous f → Load.traceMass f ≤ B * weightedRow i f f := by
  have ca : Continuous i.area := jac_cont i.toClockFace
  have p (q : Plane) : 0 < i.area q := jac_positive i.toClockFace q
  have cp : IsCompact angularCell := isCompact_Icc.prod isCompact_Icc
  obtain ⟨M,k⟩ := cp.exists_bound_of_continuousOn (ca.inv₀ (fun q => (p q).ne')).continuousOn
  have t := two_pi_pos
  refine ⟨|M|/(2*π)^2,by positivity,?_⟩
  intro f c
  rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity),mul_comm (Load.traceMass f)]
  erw [←Load.trace_parseval,cell_eq (c.pow 2),weightedRow,←integral_const_mul]
  apply integral_mono_ae (cell_integrable (c.pow 2))
    (cell_integrable (continuous_const.mul ((ca.mul c).mul c)))
  have m : cellMeasure = (volume : Measure Plane).restrict angularCell := by
    rw [cellMeasure,Measure.restrict_congr_set Ioc_ae_eq_Icc,Measure.prod_restrict,
      Measure.volume_eq_prod ℝ ℝ]
    rfl
  rw [m]
  filter_upwards [ae_restrict_mem cp.measurableSet] with q hq
  have b : (i.area q)⁻¹ ≤ |M| :=
    (le_abs_self _).trans ((k q hq).trans (le_abs_self _))
  have d : 1 ≤ |M| * i.area q := by
    rw [←div_le_iff₀ (p q),one_div]
    exact b
  change f q ^ 2 ≤ |M| * (i.area q * f q * f q)
  exact (le_mul_of_one_le_left (sq_nonneg (f q)) d).trans_eq (by ring)

theorem cubic_row (i : CurvedFace) :
    ∃ K ≥ (0:ℝ), ∀ f : Label, Regular f →
      size 1 f ^ 3 ≤ K * size 7 f * weightedRow i f f := by
  obtain ⟨B,b,k⟩ := mass_row i
  refine ⟨B*lattice,mul_nonneg b lattice_nonneg,?_⟩
  intro f u
  exact u.interpolate.trans ((mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (k f u.continuous) lattice_nonneg)
      (size_nonneg 7 f)).trans_eq (by ring))


end FiniteLift
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
