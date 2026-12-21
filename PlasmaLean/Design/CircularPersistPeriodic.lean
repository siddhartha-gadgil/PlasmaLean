/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularPersistInverse
public import PlasmaLean.Design.CircularShearTwist
public import PlasmaLean.Design.CircularSectionDet

/-! # Periodicity of the remembered section coordinates -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist

open Set Filter Topology Fields Real
open PolynomialField Vacuum Design.RationalStellarator Rotation
open Harmonic Axis Control Forms Contract
open scoped RealInnerProductSpace

variable {p : Poly} {F : Flow p (2*π)} {R z : ℝ → ℝ → ℝ} {ι : ℝ}

theorem chart_periodic (d : SectionWitness F R z ι) (x : Plane) :
    d.chart.C (x + ((2*π,0) : Plane)) = d.chart.C x ∧
    d.chart.R (x + ((2*π,0) : Plane)) = d.chart.R x + ((2*π,0) : Plane) := by
  obtain ⟨A,B,τ,s,r,l,_,_,_,_,_,_,_,_,_,step,coord⟩ := d.polar
  rw [show x + ((2*π,0) : Plane) = (x.1+2*π,x.2) by ext <;> simp,coord,step]
  constructor
  · exact congrArg (fun v : Plane => l.e.symm (s • v)) (polar_period A B x)
  · simp only [twistStep,l.sm.1 x,Prod.mk_add_mk,add_zero]
    congr 1
    ring

end PlasmaLean.Circular.Construction.Flow.Persist
