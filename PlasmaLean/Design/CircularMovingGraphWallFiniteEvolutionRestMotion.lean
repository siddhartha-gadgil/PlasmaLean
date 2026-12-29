/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionRestJump

/-! # The stationary identity motion and its Eulerian fields -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist.GraphMetric
open Metric PhaseData CoilControl CoilControl.SmoothBoundary
open Fields.QSRank
open scoped RealInnerProductSpace ContDiff
open CurvedFace Frequency
namespace WallPath.Nonlinear

namespace Evolution

open Material WallVacuum

variable {i o : CurvedFace} {Ψ : Space ≃ₜ Space}
    {U J D K W : Set Space} {l μ p q b C : ℝ} {j : Jet K 0}
    {A M G F : Map3} {H : Space → Space}
    {v : TraceVacuum l j A M G F} (u : WallData v H μ p q b i o U J D W Ψ C)
variable {ρ σ γ t s : ℝ} {I : Set ℝ} {Y : Space → Space}


/-- The unperturbed plasma and the gap chart stay fixed at all times. -/
def rest : Paths := ⟨fun _ => Homeomorph.refl _,fun _ => Homeomorph.refl _,
  fun _ => Homeomorph.refl _⟩

namespace Rest

theorem chart (W : Set Space) : Chart W 0 (Homeomorph.refl _) := by
  refine ⟨fun x => (add_zero x).symm,contDiff_id,contDiff_id,?_,?_,fun _ _ => rfl,image_id _⟩
  · intro x
    simp [pathJac,Homeomorph.refl,ContinuousLinearMap.det]
  intro x
  simp [pathJac,ContinuousLinearMap.det]

theorem motion (v : TraceVacuum l j A M G F) (W : Set Space) (I : Set ℝ) :
    MotionOn v W rest I := by
  have c : Regular rest.inner := contDiff_snd
  have z (t : ℝ) (D : Set Space) : Oriented rest.inner t D := by
    intro x _
    simp [Material.J,Material.F,rest,Homeomorph.refl,ContinuousLinearMap.det]
  refine ⟨c,c,c,fun t _ => z t _,fun t _ => z t _,?_,fun _ _ => rfl,fun _ _ => rfl⟩
  intro t _
  rw [show displacement rest.gap t = 0 from funext fun x => sub_self x]
  exact chart W

theorem stationary (t : ℝ) :
    velocity rest.inner t = 0 ∧ spatialAcceleration rest.inner t = 0 := by
  constructor
  · funext x
    simp [rest,Material.velocity]
  funext x
  simp [rest,spatialAcceleration,acceleration,Material.velocity]

theorem work (B X : Space → Space) (μ p ρ γ t : ℝ) :
    spatialWork B rest.inner μ p ρ γ t X = first X B (μ*p) := by
  have d : density (Homeomorph.refl Space) = fun _ => 1 := by
    funext x
    simp [density,Homeomorph.refl,ContinuousLinearMap.det]
  funext x
  rw [spatialWork,(stationary t).2,show rest.inner t = Homeomorph.refl _ from rfl,
    d,transport]
  simp

end Rest

end Evolution

end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
