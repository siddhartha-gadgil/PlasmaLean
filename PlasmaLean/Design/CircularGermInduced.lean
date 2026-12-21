/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularGermExtension
public import PlasmaLean.Design.CircularGradientPeriods

/-! # The inverse metric and speed on an immersed angular cover -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.CoilControl.Newton
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval

open scoped RealInnerProductSpace
open PlasmaLean.Circular.Construction.Flow

abbrev Map3 := ℝ × ℝ → Space

def induced (K B : Map3) : MetricData :=
  let A := fun z => fderiv ℝ K z (1,0)
  let C := fun z => fderiv ℝ K z (0,1)
  let a := fun z => ⟪A z,A z⟫
  let b := fun z => ⟪A z,C z⟫
  let c := fun z => ⟪C z,C z⟫
  let D := fun z => a z * c z - b z ^ 2
  ⟨fun z => c z / D z, fun z => -b z / D z, fun z => a z / D z, fun z => ⟪B z,B z⟫⟩

def components (g : MetricData) (F : Label) (z : ℝ × ℝ) :=
  let p := fderiv ℝ F z (1,0)
  let q := fderiv ℝ F z (0,1)
  (g.a z*p + g.b z*q,g.b z*p + g.c z*q)

end PlasmaLean.Circular.CoilControl.Newton
