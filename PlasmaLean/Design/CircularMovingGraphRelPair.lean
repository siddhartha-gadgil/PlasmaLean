/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelCooling
public import PlasmaLean.Design.CircularMovingGraphRelRadialTemperature

/-! # Simultaneous core and shell with physical temperatures and exact charged pressure -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel

open MeasureTheory Set PlasmaLean.Contract
open scoped NNReal

open Fields Real
open scoped RealInnerProductSpace

namespace Kernel

open PlasmaLean.Circular.Construction.Flow.Persist.Burn


namespace Zone

variable {a : Preparation} {c N t : ℝ} (z : Zone a c N)

/-- The electron velocity moment and thermal energy diagnostic per initial
electron are defined on the whole line by the affine mixture. -/
def electronV (t : ℝ) := mix (z.control.u t) a.p.low.velocity a.p.high.velocity
def measured (t : ℝ) := z.ion t+z.electronV t

/-- Radial pressure in pascals. The fast pressure stock is not a thermal inventory. -/
def pascal (t : ℝ) := (2/3)*(N*10^20)*Fusion.keV*(survivorU a.ht z.u z.v t +
    a.p.ash.pressure*z.control.ash t + mix (z.control.u t) 13 31 + z.s.weight t)

theorem pressure_constant (h : t ∈ Icc 0 10) :
    z.pascal t = 512696.52288*N := by
  have e := z.pressure h
  rw [(z.control.values h).1] at e
  rw [pascal,mix_target,e,Fusion.keV]
  ring

theorem diagnostic (h : t ∈ Icc 0 10) :
    2/3*z.electronV t ∈ Ioo 10.43 20.07 ∧ 38.35 < z.measured t := by
  have e := z.K6 h
  rw [(z.control.values h).2.2] at e
  change 10.43 < 2/3*z.electronV t ∧ 2/3*z.electronV t < 2*30.1/3 ∧
    38.35 < z.measured t at e
  exact ⟨⟨e.1,by linarith only [e.2.1]⟩,e.2.2⟩

/-- Joint conclusions on a single solution. The numerator in the lower
gain is the calibrated event output and the larger one is the physical
release. Both use the charged preparation energy. -/
structure Performance : Prop where
  initial : z.thermal 0 < 49.316
  physical : Book z.s z.fuel z.control.k z.neutron z.loss z.control.B z.control.C
  gain : 16.398 < 17589*z.s.burn 10/50 ∧ 17589*z.s.burn 10/50 < Q*z.s.burn 10/50
  cooling : 143.42 < ∫ t in (0:ℝ)..10, z.control.C t
  reserve : ∀ t ∈ Icc 0 10, 0.0111*t ≤ 3500*z.s.burn t - ∫ w in (0:ℝ)..t, 3*z.s.energy w
  pressure : ∀ t ∈ Icc 0 10, z.pascal t = 512696.52288*N
  counts : ∀ t ∈ Icc 0 10, fuelCount a.ht z.u t = 1/2-z.s.burn t ∧
    fuelCount a.ht z.v t = 1/2-z.s.burn t ∧ 0.4348 < 1/2-z.s.burn t
  temperatures : ∀ t ∈ Icc 0 10, centralTemp a.ht Bosch.D z.u t ∈ Ioo (2*17/3:ℝ) 17.25 ∧
    centralTemp a.ht Bosch.Tm z.v t ∈ Ioo (2*17/3:ℝ) 17.25 ∧
    2/3*z.electronV t ∈ Ioo 10.43 20.07 ∧ 38.35 < z.measured t
  electrons : ∀ t ∈ Icc 0 10, ∀ x : Space, HasDerivAt (fun r => z.control.g r x)
    (z.control.source t (z.control.g t x) (N*a.p.low.density x) (N*a.p.high.density x)) t

theorem performance : z.Performance := by
  refine ⟨z.initial,z.book,z.gain_pair,z.cooling_cost,fun _ => z.deposit,fun _ =>
    z.pressure_constant,?_,?_,fun _ h => z.control.equation h⟩
  · intro v h
    exact ⟨(z.fuels h).1,(z.fuels h).2,by linarith only [(z.s.counts h).2.2]⟩
  · intro v h
    obtain ⟨_,_,d,e⟩ := physical_temperatures z.fit a.ht z.d a.fuel h
    exact ⟨d,e,z.diagnostic h⟩

end Zone

/-- One fuel scale and three fixed profile densities, chosen independently
of the cross-section coefficient, supply both reference cells. -/
theorem paired :
    ∃ a : Preparation, ∀ c ∈ Icc (52000:ℝ) 52002,
    ∃ x : Zone a c 1, ∃ y : Zone a c 0.9,
      x.Performance ∧ y.Performance ∧
      ∀ t ∈ Icc (0:ℝ) 10, x.pascal t = 512696.52288 ∧ y.pascal t = 461426.870592 ∧
        x.pascal t-y.pascal t = 51269.652288 := by
  obtain ⟨a⟩ := preparation_exists
  refine ⟨a,fun _ b => ?_⟩
  obtain ⟨x⟩ := a.zone b (show (1:ℝ) ∈ Icc 0.9 1 by constructor <;> norm_num)
  obtain ⟨y⟩ := a.zone b (show (0.9:ℝ) ∈ Icc 0.9 1 by constructor <;> norm_num)
  refine ⟨x,y,x.performance,y.performance,fun _ h => ?_⟩
  rw [x.pressure_constant h,y.pressure_constant h]
  norm_num

end Kernel
end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel
