/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularPrepareJet

/-! # Pointwise analytic hypotheses in a fixed neighborhood of the seed -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.CoilControl.Newton
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval

open Metric JetData
namespace Setup

abbrev Field := ℂ → Angles → State5 → ℂ

def momentum (v : State5) := v.2.2.2.2 / v.2.2.1
def position (v : State5) := (v.1,momentum v)
def turn : State5 := (2*(π:ℂ),0,0,0,0)

def IsReal (v : State5) :=
  v.1.im = 0 ∧ v.2.1.im = 0 ∧ v.2.2.1.im = 0 ∧ v.2.2.2.1.im = 0 ∧ v.2.2.2.2.im = 0

variable {q : Plan} (u : Setup q)

def tube (t : ℂ) (z : Angles) (v : State5) :=
  t ∈ ball (0:ℂ) q.ρ ∧ z ∈ strip q.s ∧ dist v ((u.seed t).state z) ≤ q.r/2

structure AnalyticField (F : Field) : Prop where
  hol : ∀ t z v, u.tube t z v →
    DifferentiableAt ℂ (fun p : ℂ × Angles × State5 => F p.1 p.2.1 p.2.2) (t,z,v)
  xa : ∀ t a b v, F t (a+2*π,b) (v+turn) = F t (a,b) v
  xu : ∀ t a b v, F t (a,b+2*π) v = F t (a,b) v
  real : ∀ t (x y : ℝ) v, u.tube t (x,y) v → t.im = 0 → IsReal v → (F t (x,y) v).im = 0

def hval : Field := fun t z v => u.H t z (position v)
def vval : Field := fun t z v => u.V t z (position v)
def twist : Field := fun t z v => fderiv ℂ (u.V t z) (position v) (0,1) / v.2.2.1^2

structure Tube (ω : ℝ) : Prop where
  H : u.AnalyticField u.hval
  V : u.AnalyticField u.vval
  Q : u.AnalyticField u.twist
  ind : ∀ t (z : Angles) a, u.H t (a,z.2) = u.H t z ∧ u.V t (a,z.2) = u.V t z
  diff : ∀ t z v, u.tube t z v →
    DifferentiableAt ℂ (u.H t z) (position v) ∧ DifferentiableAt ℂ (u.V t z) (position v) ∧
    fderiv ℂ (u.H t z) (position v) (0,1) = u.vval t z v
  bounds : ∀ t z v, u.tube t z v →
    ‖v.2.2.1‖ ≤ q.L ∧ ‖momentum v‖ ≤ q.L ∧ ‖u.twist t z v‖ ≤ q.M
  lower : ∀ t (x y : ℝ) v, u.tube t (x,y) v → q.m ≤ (u.twist t (x,y) v).re
  localBound : ∀ t z v, u.tube t z v →
    LocalBound (energy (u.H t z)) v q.r q.B ∧ LocalBound (winding ω (u.V t z)) v q.r q.B

end Setup

end PlasmaLean.Circular.CoilControl.Newton
