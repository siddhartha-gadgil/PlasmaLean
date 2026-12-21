/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularBundleCurrent
public import Mathlib.MeasureTheory.Function.Jacobian
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-! # Cartesian parameter space in radial, angular and axial order -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.CoilControl
open Set Filter Topology Fields MeasureTheory Real
open scoped ContDiff Interval

def split3 (x : Space) : DiskPoint × ℝ := (WithLp.toLp 2 ![x 0,x 2],x 1)

def Mount.chart (m : Mount) (x : Space) := m.path (split3 x).1 (split3 x).2

end PlasmaLean.Circular.CoilControl
