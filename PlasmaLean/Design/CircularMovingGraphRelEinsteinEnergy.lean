/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelEinsteinMoment
public import PlasmaLean.Design.CircularMovingGraphRelGreyKinetic

/-! # Comparison with both calibrated electron moments -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel

open MeasureTheory Set PlasmaLean.Contract
open scoped NNReal

open Fields Real
open scoped RealInnerProductSpace

open PlasmaLean.Circular.Construction.Flow.Persist.Burn
open GraphMetric GraphMetric.Cuts Mild.Pulse.Spatial

namespace Einstein

open Gyro Filter Topology

variable {m cap : ℝ} (p : Profile m cap)

/-- The lower estimate uses the variance of kinetic energy, the
upper one uses the support bound. -/
theorem kinetic_bounds (hm : 0 < m) :
    p.energy*(2*m+p.energy) ≤ p.mean (properSq m) * m^2 ∧
    p.mean (properSq m) * m^2 ≤ p.energy*(2*m+cap) := by
  have i := p.window.product (shellK_smooth hm).continuous
  have z := (proper_integrable p).mul_const (m^2)
  have j := p.window.integrable
  have lo (x) : (2*m+2*p.energy)*(p.density x*shellK m x) - p.energy^2*p.density x ≤
      p.density x * properSq m (shellK m x) * m^2 := by
    rw [mul_assoc,properSq,div_mul_cancel₀ _ (by positivity)]
    nlinarith only [mul_nonneg (p.window.nonneg x) (sq_nonneg (shellK m x-p.energy))]
  have hi (x) : p.density x * properSq m (shellK m x) * m^2 ≤
      (p.density x*shellK m x)*(2*m+cap) := by
    by_cases h : cap ≤ shellK m x
    · simp [p.window.cutoff x h]
    rw [mul_assoc,properSq,div_mul_cancel₀ _ (by positivity),← mul_assoc]
    exact mul_le_mul_of_nonneg_left (add_le_add_right (not_le.mp h).le _)
      (mul_nonneg (p.window.nonneg x) (shellK_nonneg _ _))
  have a := integral_mono ((i.const_mul _).sub (j.const_mul _)) z lo
  simp only [Pi.sub_apply] at a
  rw [integral_sub (i.const_mul _) (j.const_mul _),integral_mul_const,
      integral_const_mul,integral_const_mul,p.unit] at a
  have b := integral_mono z (i.mul_const _) hi
  rw [integral_mul_const,integral_mul_const] at b
  refine ⟨?_,b⟩
  exact le_trans (by change _ ≤ (2*m+2*p.energy)*p.energy - p.energy^2*1; linarith) a

variable (c : Control) {t : ℝ}

/-- Absorbed power in keV per second per keV of incident brightness
and per square tesla of magnetic field. -/
def response (t : ℝ) :=
  coefficient epsVac * (3*(mass+c.k t) + 2*c.u t) / mass^2

/-- Brightness at which the integrated classical radiative exchange
vanishes. This is a ratio of measured moments in keV. -/
def temperature (t : ℝ) := gross c t / response c t

theorem response_bounds (h : t ∈ Icc 0 10) : response c t ∈ Icc (0.4:ℝ) 0.43 := by
  have em : mass ∈ Ioo (510:ℝ) 511 := ⟨mass_bounds.1,mass_bounds.2.1⟩
  have a := Grey.kinetic c h
  have b := c.u_range h
  have l : 1613.7 ≤ 3*(mass+c.k t) + 2*c.u t := by linarith only [a.1,b.1,em.1]
  have u : 3*(mass+c.k t) + 2*c.u t ≤ 1688.02 := by
    linarith only [a.2,b.2,em.2,(c.s.transferred h).1]
  have p := mass_pos
  have q : 0 ≤ coefficient epsVac := le_trans (by norm_num) coefficient_range.1
  have v : 0 ≤ 3*(mass+c.k t) + 2*c.u t := le_trans (by norm_num) l
  unfold response
  constructor
  · refine le_trans (b := 66*1613.7/511^2) (by norm_num) ?_
    have r := coefficient_range.1
    have z := em.2.le
    gcongr
  refine le_trans (b := 66.1*1688.02/510^2) ?_ (by norm_num)
  have r := coefficient_range.2
  have z := em.1.le
  gcongr

theorem response_pos (h : t ∈ Icc 0 10) : 0 < response c t :=
  lt_of_lt_of_le (by norm_num) (response_bounds c h).1

end Einstein
end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel
