/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelColumnProjectTest
public import PlasmaLean.Design.CircularMovingGraphRelAngularLimitWeak
public import PlasmaLean.Design.CircularMovingGraphRelCapTransportShift

/-! # Separated spacetime and momentum tests for column projection -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild
open Fields MeasureTheory Set Filter Topology Real
open scoped RealInnerProductSpace ContDiff

open Metric MaxwellGroup Flight Flight.Species Average RelJump
open scoped NNReal ENNReal
open Cone Kernel.Local.Reaction Planar

namespace Column

def tensor (ψ : ℝ × Space → ℝ) (f : Species.Momentum → ℝ) : Pulse.Weight :=
  fun i z => ψ (z.1,z.2.1) * f (i,z.2.2)

def values (X Y : Space) : Pulse.Transport.Values := (Species.electric X,Y)

end Column
end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild
