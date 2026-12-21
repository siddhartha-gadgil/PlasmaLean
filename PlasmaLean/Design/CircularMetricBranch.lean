/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularPowerSelection

/-! # Azimuthal branch of the metric energy equation -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.CoilControl.Newton
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval

structure MetricData where
  a : Label
  b : Label
  c : Label
  e : Label

namespace MetricData
variable (g : MetricData)

def det (z : ℝ × ℝ) := g.a z * g.c z - g.b z ^ 2
def level (t : ℝ) (z : ℝ × ℝ) := g.e z + 2*t
def disc (t : ℝ) : Ham := fun z p => g.c z * g.level t z - g.det z * p^2
def root (t : ℝ) : Ham := fun z p => Real.sqrt (g.disc t z p)
def H (t : ℝ) : Ham := fun z p => (g.b z*p - g.root t z p) / g.c z
def V (t : ℝ) : Ham := fun z p => (g.b z + g.det z*p / g.root t z p) / g.c z
def Q (t : ℝ) : Ham := fun z p => g.det z * g.level t z / g.root t z p ^ 3

end MetricData

end PlasmaLean.Circular.CoilControl.Newton
