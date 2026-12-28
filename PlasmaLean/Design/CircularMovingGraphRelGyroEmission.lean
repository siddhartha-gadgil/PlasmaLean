/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelGyroMoment

/-! # Numerical power bounds from the two calibrated electron moments -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel

open MeasureTheory Set PlasmaLean.Contract
open scoped NNReal

open Fields Real
open scoped RealInnerProductSpace

open PlasmaLean.Circular.Construction.Flow.Persist.Burn
open GraphMetric GraphMetric.Cuts Mild.Pulse.Spatial

namespace Gyro

variable {u : ℝ}

def emission (p : Profile (restEnergy Bosch.electron) 55) :=
  coefficient epsVac * p.mean (properSq (restEnergy Bosch.electron))

theorem floor (p : Profile (restEnergy Bosch.electron) 55)
    (hu : 0 ≤ u) (h : u ≤ p.pressure) :
    66 * (2 * (510+u)*u/511^2) ≤ emission p := by
  have lo := mass_bounds.1
  have hi := mass_bounds.2.1
  have pe : 0 < restEnergy Bosch.electron := by linarith
  have w : 2 * (510+u)*u/511^2 ≤ p.mean (properSq (restEnergy Bosch.electron)) := by
    apply le_trans _ (lower p pe hu h)
    gcongr
  exact mul_le_mul coefficient_range.1 w (by positivity)
    (le_trans (by norm_num) coefficient_range.1)

theorem ceiling (p : Profile (restEnergy Bosch.electron) 55)
    (h : p.pressure ≤ 30.035) : emission p ≤ 8.65 := by
  have lo := mass_bounds.1
  have hi := mass_bounds.2.1
  have pe : 0 < restEnergy Bosch.electron := by linarith
  have pv := (p.observation (by norm_num : (0:ℝ) < 510) lo.le)
  have pu := pv.nonneg.trans pv.upper
  have pp := upper p pe
  refine le_trans (mul_le_mul_of_nonneg_left pp
    (le_trans (by norm_num) coefficient_range.1)) ?_
  refine le_trans (b:=66.1 * (2*((511+55)/510^2)*30.035)) ?_ (by norm_num)
  have a := coefficient_range.2
  have a' : 0 ≤ 2 * ((restEnergy Bosch.electron + 55) / restEnergy Bosch.electron ^ 2) * p.pressure :=
    mul_nonneg (by positivity) pu
  gcongr

variable (c : Control) {t : ℝ}

theorem rate (h : t ∈ Icc 0 10) :
    emission (c.profile h) ∈ Icc (4.45:ℝ) 8.65 := by
  have g := c.u_range h
  have a := (c.values h).1
  refine ⟨le_trans (by norm_num) (floor _ (by norm_num : (0:ℝ) ≤ 16.74) (g.1.le.trans_eq a.symm)),
    ceiling _ ?_⟩
  rw [a]
  linarith only [g.2,(c.s.transferred h).1]

theorem launch : 6.9 ≤ emission (c.profile (t:=0) (by norm_num)) := by
  have h : 25.5 ≤ c.u 0 := by
    rw [Control.u,Control.ash,c.s.zl,c.s.zw,c.s.zb,c.s.zf]
    linarith only [c.fuel.2]
  exact le_trans (by norm_num) (floor _ (by norm_num : (0:ℝ) ≤ 25.5)
    (h.trans_eq (c.values (by norm_num)).1.symm))

end Gyro
end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel
