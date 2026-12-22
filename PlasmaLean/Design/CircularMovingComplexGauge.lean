/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingTarget
public import PlasmaLean.Design.CircularMetricCompat

/-! # Complex metric in coordinates relative to the intermediate potential -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.CoilControl.Newton
open Set Filter Topology Fields MeasureTheory Real
open scoped ContDiff Interval NNReal

open Metric




open JetData





namespace ComplexMetric

def relativeH (f : ComplexMetric) (t : ℂ) (P Q : Angular) : SliceHam :=
  fun z w => Q (w.1,z.2) + f.H t z (w.1,w.2+P (w.1,z.2))

def relativeV (f : ComplexMetric) (t : ℂ) (P : Angular) : SliceHam :=
  fun z w => f.V t z (w.1,w.2+P (w.1,z.2))

structure LiftPotential (P Q : Angular) (F : Label) : Prop where
  first : ∀ z, P (embedPoint z) = (fderiv ℝ F z (1,0) : ℂ)
  second : ∀ z, Q (embedPoint z) = (fderiv ℝ F z (0,1) : ℂ)

theorem relative_trace {f : ComplexMetric} {g : MetricData} {P Q : Angular} {F : Label}
    (ext : f.Extends g) (lift : LiftPotential P Q F) (t : ℝ) (z : ℝ × ℝ) (x p : ℂ)
    (hx : x.im = 0) (hp : p.im = 0)
    (hd : 0 < g.disc t (x.re,z.2) (p.re + fderiv ℝ F (x.re,z.2) (1,0))) :
    let y := (x.re,z.2)
    let m := p.re + fderiv ℝ F y (1,0)
    (f.relativeH t P Q (embedPoint z) (x,p)).re = fderiv ℝ F y (0,1) + g.H t y m ∧
    (f.relativeV t P (embedPoint z) (x,p)).re = g.V t y m := by
  let y := (x.re,z.2)
  have e : (x,(embedPoint z).2) = embedPoint y := Prod.ext (Complex.ext rfl hx) rfl
  have re : (p+P (x,(embedPoint z).2)).re = p.re + fderiv ℝ F y (1,0) := by
    rw [e,lift.first,Complex.add_re,Complex.ofReal_re]
  have im : (p+P (x,(embedPoint z).2)).im = 0 := by simp [e,lift.first,hp]
  obtain ⟨a,b⟩ := f.restrict ext t z x _ hx im (by rw [re]; exact hd)
  rw [re] at a b
  have v : (Q (x,(embedPoint z).2)).re = fderiv ℝ F y (0,1) := by
    rw [e,lift.second,Complex.ofReal_re]
  exact ⟨congrArg₂ (· + ·) v a,b⟩

end ComplexMetric
end PlasmaLean.Circular.CoilControl.Newton
