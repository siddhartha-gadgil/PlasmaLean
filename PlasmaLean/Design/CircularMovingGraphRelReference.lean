/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSharp
public import PlasmaLean.Design.CircularMovingGraphRelRadialPair
public import PlasmaLean.Design.CircularMovingGraphBurnRetainSpatialTransfer

/-! # Spatial estimates from the exact relativistic momentum observations -/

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


open Operating hiding I Layer SpatialLedger SpatialErrors
open Retain

def number : PulseSpecies → ℝ → ℝ
  | .deuterium => fuelCount a.ht z.u
  | .tritium => fuelCount a.ht z.v
  | .electron => fun _ => 1

def temperature : PulseSpecies → ℝ → ℝ
  | .deuterium => centralTemp a.ht Bosch.D z.u
  | .tritium => centralTemp a.ht Bosch.Tm z.v
  | .electron => fun s => 2/3*z.electronV s

def output : PulseRate 10 :=
  ⟨fun s => 17589*(rates z.fit a.ht z.d).rate s,
    ((rates z.fit a.ht z.d).cR.intervalIntegrable_of_Icc (by norm_num)).const_mul _⟩

def deposited : PulseRate 10 :=
  ⟨fun s => 3*z.s.energy s,by
    apply ContinuousOn.intervalIntegrable_of_Icc (by norm_num)
    exact fun w h => ((z.s.de w h).const_mul _).continuousAt.continuousWithinAt⟩

theorem released (h : t ∈ Retain.I) : z.output.total t = 17589*z.s.burn t := by
  rw [output,PulseRate.total,z.s.events h]
  exact intervalIntegral.integral_const_mul ..

theorem numbers (h : t ∈ Retain.I) (i : PulseSpecies) :
    charge i+0.00225 < z.number i t ∧ z.number i t ≤ 1 := by
  obtain ⟨d,w,l⟩ := z.performance.counts t h
  have b := (z.control.readout h).events.1
  change 0 ≤ z.s.burn t at b
  cases i <;> norm_num [number,charge] <;> constructor <;> linarith only [d,w,l,b]

theorem temperatures (ha : a.Sharp) (h : t ∈ Retain.I) (i : PulseSpecies) :
    z.temperature i t ∈ Ioo 10.3 18.2 := by
  obtain ⟨d,w,l,_⟩ := z.performance.temperatures t h
  cases i <;> simp only [temperature] <;>
    constructor <;> linarith only [d.1,d.2,w.1,w.2,l.1,(z.sharp ha h).2]

/-- No scalar comparison hypotheses are needed beyond the choice of the
two narrower electron windows. All observations come from the same zone. -/
def reference (ha : a.Sharp) : Retain.Reference where
  count := z.number
  temp := z.temperature
  thermal := z.measured
  release := z.output
  dep := z.deposited
  number_margin := fun h i => (z.numbers h i).1
  number_le := fun h i => (z.numbers h i).2
  temperature_margin := fun h => z.temperatures ha h
  storage := fun h => (z.sharp ha h).1
  available := by
    intro t h
    have e : 0.0111*t ≤ 3500*z.s.burn t-z.deposited.total t := z.deposit h
    rw [z.released h]
    linarith only [e,h.1]
  output := by
    rw [z.released (by constructor <;> norm_num)]
    linarith only [z.gain_pair.1]

end Zone

end Kernel
end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel
