/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelCooling

/-! # Exact energy balance of the pressure controller on an arbitrary prefix -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel

open MeasureTheory Set PlasmaLean.Contract Fields Real
open scoped NNReal RealInnerProductSpace
open PlasmaLean.Circular.Construction.Flow.Persist.Burn

namespace Control

variable (c : Control) {t : ℝ}

/-- All three cumulative energies are in keV per initial electron. -/
def controllerOutput (t : ℝ) := ∫ s in (0:ℝ)..t, c.C s

def radiatedEnergy (t : ℝ) := ∫ s in (0:ℝ)..t, c.B s

def convertedEnergy (t : ℝ) := ∫ s in (0:ℝ)..t, 3*c.s.energy s

def carrierDrop (t : ℝ) := c.k 0 - (c.k t + 22.5*c.ash t)

theorem usable {f : ℝ → ℝ} (h : t ∈ Icc 0 10) (e : ContinuousOn f (Icc 0 10)) :
    IntervalIntegrable f volume 0 t :=
  (e.mono (Icc_subset_Icc_right h.2)).intervalIntegrable_of_Icc h.1

theorem continuous_convertedRate : ContinuousOn (fun s => 3*c.s.energy s) (Icc 0 10) :=
  continuousOn_const.mul (fun v h => (c.s.de v h).continuousAt.continuousWithinAt)

/-- Conversion counts the kinetic energy just before the ion is converted.
The ash share is part of the kinetic inventory of the thermal carriers. -/
theorem carrier_balance (h : t ∈ Icc 0 10) :
    c.controllerOutput t + c.radiatedEnergy t - c.convertedEnergy t = c.carrierDrop t := by
  let f := fun s => c.k s + 22.5*c.ash s
  let g := fun s => 3*c.s.energy s - c.B s - c.C s
  have dg (s : ℝ) (e : s ∈ uIcc 0 t) : HasDerivAt f (g s) s := by
    rw [uIcc_of_le h.1] at e
    have a := Icc_subset_Icc_right h.2 e
    convert (c.electron_balance a).add ((c.dash a).const_mul 22.5) using 1
    unfold g heat
    ring
  have i := usable h c.continuous_convertedRate
  have j := usable h c.continuous_B
  have k := usable h c.continuous_C
  have e := intervalIntegral.integral_eq_sub_of_hasDerivAt dg ((i.sub j).sub k)
  unfold g f at e
  rw [intervalIntegral.integral_sub (i.sub j) k,intervalIntegral.integral_sub i j,
    show c.ash 0 = 0 by simp [ash,c.s.zb,c.s.zf]] at e
  unfold controllerOutput radiatedEnergy convertedEnergy carrierDrop
  linarith only [e]

theorem carrier_formula (t : ℝ) :
    c.carrierDrop t =
      c.slope*(c.s.weight t-c.s.lost t)+(c.slope*c.p.ash.pressure-22.5)*c.ash t := by
  unfold carrierDrop k mix slope
  rw [c.launch]
  unfold u
  ring

theorem withdrawal_identity (h : t ∈ Icc 0 10) :
    c.controllerOutput t + c.radiatedEnergy t - c.convertedEnergy t =
      c.slope*(c.s.weight t-c.s.lost t)+(c.slope*c.p.ash.pressure-22.5)*c.ash t := by
  rw [c.carrier_balance h,c.carrier_formula]

end Control

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel
