/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionHomologyOuterLaunchShellPair
public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionHomologyOuterLaunchFourierStokes

/-! # Angular shell trace regularity from the conserved magnetic periods -/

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

namespace Homology

open Hyperbolic Interior

namespace Outer

namespace LaunchTest

open Outer.Affine Outer.Slip

variable {i o : CurvedFace} {Ψ : Space ≃ₜ Space}
    {U J D K W : Set Space} {l μ p q b C : ℝ} {j : Jet K 0}
    {A M G F : Map3} {H : Space → Space}
    {v : TraceVacuum l j A M G F} (u : WallData v H μ p q b i o U J D W Ψ C)
variable {ρ σ γ t s : ℝ} {I : Set ℝ} {Y : Space → Space}

variable {m : Paths} {R : ℝ → Space ≃ₜ Space} {δ L r N : ℝ}
    {V X Z : Space → Space} {Ω : Set Space} {x : Space}

variable {φ : Space → ℝ} {f : ℝ → ℝ × Space}


def shellAction (u : WallData v H μ p q b i o U J D W Ψ C) (T : Plane → Space) :=
  ∫ z, ⟪edgeVector u z,T z⟫ ∂cellMeasure

include u

theorem shell_action :
    AngularAction Ψ o (W \ closure (core v.R v.z)) (shellAction u) := by
  intro e
  obtain ⟨R,s,q⟩ := shell_sweep u e
  obtain ⟨A,c,h⟩ := s.curl_action (middle_side u) (MaterialPath.middle_noThrough u)
  refine ⟨A,c.of_le (by norm_num),?_⟩
  filter_upwards [h] with t ht Z z d G g
  obtain ⟨a,b⟩ := s.toSmoothClock.compose_test z d t
  have k : EqOn (Z ∘ (R t).symm) 0 (range (Forms.torusMap v.R v.z)) := by
    intro x hx
    apply b
    exact fun j => j.2 (frontier_subset_closure ((Faces.first u).subset hx))
  rw [← ht Z z G g,stokes u a k,shellAction]
  simp only [Function.comp_apply,q]

/-- The tangential field on the outer shell is C⁵ in the angular
coordinates, even though the initial volume field is only assumed C¹.
The fixed-domain period argument supplies the angular derivatives. -/
theorem field_five : ContDiff ℝ 5 (v.G ∘ movedPoint Ψ o) := by
  obtain ⟨f,c,d,j⟩ := (shell_action u).vector_density u.reg
    (u.wall.op.sdiff isClosed_closure) (shell_axes u)
  exact edge_regular u f c d j

theorem stretch_five (c : ContDiff ℝ 14 V) : ContDiff ℝ 5 (stretch u V) := by
  have d : ContDiff ℝ 5 (movedPoint Ψ o) := (u.reg.point_smooth o).of_le (by norm_num)
  have t := field_five u
  exact t.inner ℝ (((c.fderiv_right (by norm_num)).comp d).clm_apply t)

end LaunchTest

end Outer

end Homology

end Evolution

end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
