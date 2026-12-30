/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedPassageRiceLateWidth

/-! # A quadratic penalty localizes the visit detector in time -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace
open Layer Flight.Species Kernel
namespace Matched.Resolved

open Rel.Mild Mild.Pulse Spatial Cuts MaxwellGroup
open scoped Classical Interval
namespace Orbit
open Gross.Tree.Kinetic
open Bath.Burn.Retain

open Gross Gross.Tree Transition
open Rel.Mild.Column.Change Rel.Mild.Column.Change.Harmonic
namespace Magnetic.Passage.Rice.Wait
open Magnetic.Rapid

variable {W D U : Set Space} {y : SI.System W} {i : Fin 4}
    {B : Space → Space} {k : Collar B} {ℓ r P V t L : ℝ} {s : Phase}

variable {m : Mask k} {C : ℝ}

variable {Δ a z : ℝ}

def timeLoss (r Δ a z : ℝ) := r^2/(4*Δ^2)*(z-a)^2

def delay (r Δ a : ℝ) (u : Jet Phase) : Jet Phase :=
  u + (fun s => timeLoss r Δ a s.1, fun s => r^2/(2*Δ^2)*(s.1-a), 0)

theorem timeLoss_deriv (r Δ a z : ℝ) :
    HasDerivAt (timeLoss r Δ a) (r^2/(2*Δ^2)*(z-a)) z := by
  have h := (((hasDerivAt_id' z).sub_const a).pow 2).const_mul (r^2/(4*Δ^2))
  convert h using 1
  · rfl
  norm_num
  ring

theorem delay_mem (r Δ a : ℝ) {u : Jet Phase} (e : u ∈ tests y i) :
    delay r Δ a u ∈ tests y i := by
  have d : ContDiff ℝ ∞ (timeLoss r Δ a) := by unfold timeLoss; fun_prop
  have h := tensor_mem y i d (φ:=1) (ψ:=1) contDiff_const contDiff_const
  rw [tensor_time] at h
  exact Submodule.add_mem _ e (by simpa only [(timeLoss_deriv _ _ _ _).deriv] using h)

theorem delay_square (r Δ a : ℝ) (v : Phase → ℝ) (u : Jet Phase) :
    Jet.bracket v (delay r Δ a u) (delay r Δ a u) = Jet.bracket v u u := by
  funext s
  simp [delay,Jet.bracket]

end Magnetic.Passage.Rice.Wait
end Orbit
end Matched.Resolved
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
