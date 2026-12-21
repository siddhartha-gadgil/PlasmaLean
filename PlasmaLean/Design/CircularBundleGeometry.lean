/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularBundleDisk
public import PlasmaLean.Design.CircularCoilCircle

/-! # Circular filaments parametrized by a meridional disk -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.CoilControl
open Set Filter Topology Fields MeasureTheory Real
open scoped ContDiff Interval

def bundlePath (y u v w : Space) (R : ℝ) (p : DiskPoint) :=
  ringPath (y + p 1 • w) u v (R + p 0)

@[simp] theorem bundlePath_zero (y u v w : Space) (R : ℝ) :
    bundlePath y u v w R 0 = ringPath y u v R := by simp [bundlePath]

end PlasmaLean.Circular.CoilControl
