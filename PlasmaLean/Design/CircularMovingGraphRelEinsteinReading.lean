/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelEinsteinTemperature

/-! # Actual kinetic moment for unit incident brightness -/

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

open Kernel

/-- The SI electron measure is a number density in momentum space.
Divide by the initial core density to obtain a response per electron. -/
def read (B : Space) (μ : Measure Space) :=
  (∫ v, powerFactor B * weight mass (shellK mass v) ∂μ) / 10^20

def returnPower (P : ℝ → Measure ℝ) (θ : ℝ → ℝ) (μ : Measure Space) :=
  (∫ v, heating mass P θ (shellK mass v) ∂μ) / 10^20

variable {a : Preparation} {c t : ℝ} (x : Zone a c 1)

theorem read_core (h : t ∈ Icc 0 10) (B : Space) :
    read B (Gross.phase x 2 t) = response x.control t * ‖B‖^2 := by
  rw [read,Gross.phase_eq x 2 h,integral_smul_measure,smul_eq_mul,
    ENNReal.toReal_ofReal (by positivity)]
  change (10^20*(1:ℝ)) * (∫ v, powerFactor B * weight mass (shellK mass v)
    ∂(x.control.profile h).law) / 10^20 = _
  rw [integral_const_mul,← (x.control.profile h).mean_eq,mean_weight _ mass_pos,
    (x.control.values h).1,(x.control.values h).2.1,response,powerFactor]
  ring

theorem return_core (h : t ∈ Icc 0 10) {B : Space} {P : ℝ → Measure ℝ}
    {θ : ℝ → ℝ} {T : ℝ} (f : Flat B P θ T) :
    returnPower P θ (Gross.phase x 2 t) = T * read B (Gross.phase x 2 t) := by
  rw [read_core x h,returnPower,Gross.phase_eq x 2 h,integral_smul_measure,smul_eq_mul,
    ENNReal.toReal_ofReal (by positivity)]
  change (10^20*(1:ℝ)) * (∫ v, heating mass P θ (shellK mass v)
    ∂(x.control.profile h).law) / 10^20 = _
  rw [f.mean,(x.control.values h).1,(x.control.values h).2.1,response,powerFactor]
  ring

end Einstein
end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel
