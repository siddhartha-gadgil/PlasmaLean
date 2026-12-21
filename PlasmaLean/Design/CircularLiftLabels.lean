/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularLiftUpdate
public import PlasmaLean.Design.CircularLiftSecond

/-! # Pressure-dependent angular labels and their increments -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.CoilControl.Newton
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval

open Metric

structure Labels where
  X : Angular
  W : Angular
  b : ℂ
  c : ℂ

namespace Labels

def state (g : Labels) := readState g.X g.W

structure Smooth (g : Labels) (s : ℝ) : Prop where
  x : ∀ z ∈ strip s, ContDiffAt ℂ 2 g.X z
  w : ∀ z ∈ strip s, ContDiffAt ℂ 2 g.W z
  xa : ∀ a u : ℂ, g.X (a+2*π,u) = g.X (a,u)+2*π
  xu : ∀ a u : ℂ, g.X (a,u+2*π) = g.X (a,u)
  wa : ∀ a u : ℂ, g.W (a+2*π,u) = g.W (a,u)+2*π*g.b
  wu : ∀ a u : ℂ, g.W (a,u+2*π) = g.W (a,u)+2*π*g.c

def real (g : Labels) := RealTrace g.X ∧ RealTrace g.W

def advance (g : Labels) (ω : ℝ) (f : Sources) (j : Angles → JetData) : Labels where
  X := updateX g.X (fun z => (j z).J) f ω
  W := updateW g.W (fun z => (j z).J) (fun z => (j z).P) f ω
  b := g.b + f.beta ω
  c := g.c + f.kappa ω

end Labels

abbrev Lift := ℂ → Labels

structure OnDisc (g : Lift) (ρ s : ℝ) : Prop where
  smooth : ∀ t ∈ ball (0:ℂ) ρ, (g t).Smooth s
  real : ∀ t ∈ ball (0:ℂ) ρ, t.im = 0 → (g t).real
  period : DifferentiableOn ℂ (fun t => (g t).b) (ball 0 ρ)
  values : ∀ z ∈ strip s, DifferentiableOn ℂ (fun t => (g t).state z) (ball 0 ρ)
  potential : ∀ z ∈ strip s, DifferentiableOn ℂ (fun t => (g t).W z) (ball 0 ρ)

end PlasmaLean.Circular.CoilControl.Newton
