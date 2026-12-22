/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularWallSubtraction

/-! # Subtraction of the transported total pressure in a reference region -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist
open Metric

structure RegionStep (γ : ℝ) where
  ν : Measure Space
  p : ℝ
  B : Space → Space
  X : Space → Space
  Y : Space → Space
  J : Space → ℝ
  ib : Integrable (fun y => J y * ‖B y‖^2) ν
  ix : Integrable (fun y => J y * ‖X y‖^2) ν
  meas : AEStronglyMeasurable (fun y => J y * inner ℝ (B y) (X y)) ν
  pair : (∫ y, J y * inner ℝ (B y) (X y) ∂ν) = ∫ y, ‖Y y‖^2 ∂ν
  internal : Integrable (fun y => p*((J y)^(1-γ)-1)/(γ-1)) ν
  volumeChange : Integrable (fun y => p*(J y-1)) ν

namespace RegionStep
variable {γ : ℝ} (u : RegionStep γ)

def energy (μ : ℝ) :=
  (∫ y, u.J y * ‖u.B y‖^2 ∂u.ν) - (∫ y, ‖u.Y y‖^2 ∂u.ν) +
  2*μ*(∫ y, u.p*((u.J y)^(1-γ)-1)/(γ-1) ∂u.ν)

def bulk (μ : ℝ) :=
  (∫ y, u.J y * ‖u.B y - u.X y‖^2 ∂u.ν) +
  2*μ*(∫ y, (u.p*((u.J y)^(1-γ)-1)/(γ-1)+u.p*(u.J y-1)) ∂u.ν)

def pressureChange (μ : ℝ) :=
  (∫ y, u.J y * ‖u.X y‖^2 ∂u.ν) - (∫ y, ‖u.Y y‖^2 ∂u.ν) +
  2*μ*(∫ y, u.p*(u.J y-1) ∂u.ν)

theorem subtract (μ : ℝ) : u.energy μ = u.bulk μ - u.pressureChange μ := by
  unfold energy bulk pressureChange
  rw [magnetic_subtraction u.ib u.ix u.meas u.pair,integral_add u.internal u.volumeChange]
  ring

end RegionStep

end Persist

end PlasmaLean.Circular.Construction.Flow
