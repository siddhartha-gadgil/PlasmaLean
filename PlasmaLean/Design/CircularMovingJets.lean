/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingSheet

/-! # Straight metric seed coefficients at positive pressure -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.CoilControl.Newton
open Set Filter Topology Fields MeasureTheory Real
open scoped ContDiff Interval NNReal

open Metric




open JetData








namespace MetricSheet
variable {t m M β : ℝ} (S : MetricSheet t m M β)

def H := S.f.relativeH t S.P S.Q
def V := S.f.relativeV t S.P
def rootAt (s : ℂ) (v : Angles) := S.f.root s v (S.P v)
def energyCoef (v : Angles) := -2/(S.rootAt t v + S.rootAt 0 v)
def velocityCoef (v : Angles) :=
  -2*S.f.det v*S.P v/((S.rootAt t v + S.rootAt 0 v)*S.rootAt t v*S.rootAt 0 v)
def twistCoef (v : Angles) := S.f.det v*(S.f.e v+2*t)/(S.rootAt t v)^3

structure StraightAt (y : ℝ) (v : Angles) : Prop where
  before : S.f.Good 0 v (v.1,S.P v)
  after : S.f.Good t v (v.1,S.P v)
  dp : DifferentiableAt ℂ S.P v
  energy : S.f.H 0 v (v.1,S.P v) = -S.Q v
  speed : S.f.V 0 v (v.1,S.P v) = y

theorem coefficients {v : Angles} {y : ℝ} (h : S.StraightAt y v) :
    S.H v (v.1,0) = t*S.energyCoef v ∧ S.V v (v.1,0)-y = t*S.velocityCoef v ∧
    DifferentiableAt ℂ (S.V v) (v.1,0) ∧
    fderiv ℂ (S.V v) (v.1,0) (0,1) = S.twistCoef v := by
  obtain ⟨a,b,c⟩ := ComplexMetric.gauge_formulas h.before h.after h.energy h.speed
  have dp : DifferentiableAt ℂ (fun w : Angles => S.P (w.1,v.2)) (v.1,0) :=
    (show DifferentiableAt ℂ S.P ((v.1,(0:ℂ)).1,v.2) from h.dp).comp (f := fun w : Angles => (w.1,v.2)) (v.1,0) (by fun_prop)
  have reg := h.after.fixed.2
  have dv : DifferentiableAt ℂ (S.V v) (v.1,0) := by
    let W := fun w : Angles => (w.1,w.2+S.P (w.1,v.2))
    have e : W (v.1,0) = (v.1,S.P v) := by simp [W]
    rw [← e] at reg
    exact reg.comp _ (show DifferentiableAt ℂ W (v.1,0) from
      differentiableAt_fst.prodMk (differentiableAt_snd.add dp))
  refine ⟨?_,?_,dv,?_⟩
  · simp only [H,ComplexMetric.relativeH,zero_add,energyCoef,rootAt]
    rw [add_comm,a]
    ring
  · simp only [V,ComplexMetric.relativeV,zero_add,velocityCoef,rootAt,b]
    ring
  have line (p : ℂ) : HasDerivAt (fun z : ℂ => (v.1,z+p)) (0,1) 0 :=
    (hasDerivAt_const _ _).prodMk ((hasDerivAt_id' _).add_const p)
  have d := dv.hasFDerivAt
  have e := reg.hasFDerivAt
  have first := (show HasFDerivAt (S.V v) (fderiv ℂ (S.V v) (v.1,0)) (v.1,0+0) by simpa using d).comp_hasDerivAt
    (0:ℂ) (f := fun z : ℂ => (v.1,z+0)) (line 0)
  have second := (show HasFDerivAt (S.f.V t v) (fderiv ℂ (S.f.V t v) (v.1,S.P v))
    (v.1,0+S.P v) by simpa using e).comp_hasDerivAt
    (0:ℂ) (f := fun z : ℂ => (v.1,z+S.P v)) (line (S.P v))
  simp only [Function.comp_def,V,ComplexMetric.relativeV,add_zero] at first second
  exact (first.unique second).trans c

end MetricSheet
end PlasmaLean.Circular.CoilControl.Newton
