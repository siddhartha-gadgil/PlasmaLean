/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularWallLoadFourier

/-! # Wall estimates for independent continuous normal heights -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist
open Metric


open PhaseData
open CoilControl CoilControl.SmoothBoundary
open scoped ComplexConjugate
namespace CurvedFace


/-- Recover the physical squared surface norm with the given field scale. -/
theorem loadTolerance (i : CurvedFace) {L a : ℝ} (pl : 0 < L) (pa : 0 < a) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ (f : Plane → ℝ) (R : ℝ), Continuous f →
      i.loadMass f ≤ ε * normalizeCost L R → a * weightedRow i f f ≤ R/8 := by
  have cp : IsCompact angularCell := isCompact_Icc.prod isCompact_Icc
  have ne : angularCell.Nonempty := ⟨(0,0),⟨le_rfl,two_pi_pos.le⟩,⟨le_rfl,two_pi_pos.le⟩⟩
  have c : Continuous i.area := jac_cont i.toClockFace
  have t : Continuous (fun q => i.area q * i.speed q^2) := c.mul (i.an.continuous.pow 2)
  obtain ⟨p,_,small⟩ := cp.exists_isMinOn ne t.continuousOn
  let b := i.area p * i.speed p^2
  have pb : 0 < b := mul_pos (jac_positive i.toClockFace p) (sq_pos_of_pos (i.pos.trans_le (i.le p)))
  refine ⟨b*L^2/(8*a),by positivity,?_⟩
  intro f R cf h
  let w := fun q => i.area q * f q * i.speed q
  have cw : Continuous w := (c.mul cf).mul i.an.continuous
  have m : i.loadMass f = Load.traceMass w := by
    unfold loadMass ClockFace.mass Load.traceMass
    apply congrArg faceCost
    funext q
    simp [ClockFace.weighted,density,loadNormalSpeed,w]
  have bound : b * weightedRow i f f ≤ (2*π)^2 * i.loadMass f := by
    rw [m,← Load.trace_parseval]
    erw [weightedRow,cell_eq (cw.pow 2),← integral_const_mul]
    apply integral_mono_ae (cell_integrable (continuous_const.mul ((c.mul cf).mul cf)))
      (cell_integrable (cw.pow 2))
    have cm : cellMeasure = (volume : Measure Plane).restrict angularCell := by
      rw [cellMeasure,Measure.restrict_congr_set Ioc_ae_eq_Icc,Measure.prod_restrict,
        Measure.volume_eq_prod ℝ ℝ]
      rfl
    rw [cm]
    filter_upwards [ae_restrict_mem cp.measurableSet] with q hq
    have nn := mul_nonneg (jac_positive i.toClockFace q).le (sq_nonneg (f q))
    have lo : b ≤ i.area q * i.speed q^2 := small hq
    change b * (i.area q * f q * f q) ≤ w q^2
    rw [mul_assoc (i.area q),← sq]
    exact (mul_le_mul_of_nonneg_right lo nn).trans_eq (by unfold w area; ring)
  have d := bound.trans (mul_le_mul_of_nonneg_left h (sq_nonneg _))
  apply le_of_mul_le_mul_left _ pb
  rw [mul_left_comm b]
  apply (mul_le_mul_of_nonneg_left d pa.le).trans
  unfold normalizeCost
  exact le_of_eq (by field_simp)

end CurvedFace
end Persist
end PlasmaLean.Circular.Construction.Flow
