/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelMatchedNormalized

/-! # The calibrated radial pressure coefficient is exactly 32 -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace

open Layer
namespace Matched

open Flight.Species Kernel

variable {a : Preparation} {c N : ℝ} (z : Zone a c N)

theorem pressure_R (μ : Measure Space) (m : ℝ) :
    R μ m 1 = 2/3 * pressureMoment μ m := by
  have e (u : Space) :
      pressureAt m (shellK m u) = (‖u‖^2 / Collision.H m ((1:ℝ) • u)) / 2 := by
    rw [(Profile.physical_pair m _).1,Profile.speedVector,real_inner_smul_right,
      real_inner_self_eq_norm_sq,shellK,add_sub_cancel,one_smul,Collision.H,div_eq_inv_mul
        (‖u‖ ^ 2)]
  rw [R_eq,pressureMoment]
  simp_rw [e,integral_div]
  ring

theorem scale_R (μ : Measure Space) (m l : ℝ) {w : ℝ} (p : 0 ≤ w) :
    R (ENNReal.ofReal w • μ) m l = w * R μ m l := by
  rw [R_eq,R_eq,integral_smul_measure,ENNReal.toReal_ofReal p,smul_eq_mul]
  ring

theorem calibrated_pressure :
    pressureMoment (initialLaw z 0) (masses 0) + pressureMoment (initialLaw z 1) (masses 1) +
      pressureMoment (initialLaw z 2) (masses 2) = 48 := by
  have h : (0:ℝ) ∈ Icc 0 10 := by norm_num
  obtain ⟨d,t⟩ := fuel_laws a.ht z.d h
  have e := (z.profile_laws h).2.moment
  have f := z.pressure h
  have ash : z.control.ash 0 = 0 := by
    change z.s.burn 0 - z.s.fast 0 = 0
    rw [z.s.zb,z.s.zf,sub_zero]
  change pressureMoment (survivorLaw a.ht Bosch.D z.u 0) Collision.D +
    pressureMoment (survivorLaw a.ht Bosch.Tm z.v 0) Collision.T +
    pressureMoment (z.electronFlow 0) (restEnergy Bosch.electron) = 48
  rw [d.moment,t.moment,z.electronFlow_eq h,e]
  rwa [ash,z.s.zw,mul_zero,add_zero,add_zero,survivorU] at f

theorem calibrated_total : ((calibrated z).moments 1).total = 32 := by
  change (R (ENNReal.ofReal 2 • initialLaw z 0) (masses 0) 1 +
    R (ENNReal.ofReal 2 • initialLaw z 1) (masses 1) 1) / 2 +
    R (ENNReal.ofReal 1 • initialLaw z 2) (masses 2) 1 = 32
  rw [scale_R _ _ _ zero_le_two,scale_R _ _ _ zero_le_two,scale_R _ _ _ zero_le_one,
    pressure_R,pressure_R,pressure_R]
  linarith only [calibrated_pressure z]

end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
