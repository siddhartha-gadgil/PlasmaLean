/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelCapLaunch
public import PlasmaLean.Design.CircularMovingGraphRelGateReleased

/-! # Uniform launch bounds on every member of the controlled winding family -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist.GraphMetric
open PhaseData Frequency CoilControl CoilControl.SmoothBoundary CurvedFace
open scoped RealInnerProductSpace ContDiff
open Fields.QSRank


open Burn.Operating Bath.Burn
open Bath.Burn.Rel.Kernel



open Rel.Flight.Species Rel.Mild RelBackground MaxwellGroup
open Rel.Kernel.Local.Reaction (Parameters Activation)


theorem WeakCoilFamily.with_cap {μ p q τ : ℝ} {r : CoilRequirement}
    (h : WeakCoilFamily μ p q τ r) :
    WeakCoilFamily μ p q τ (fun v H => r v H ∧ ∃ C, LaunchCap.Bounds v H C) := by
  obtain ⟨l,P,x,y,K,pl,w,e,c,i,o,m,u,b,pb,N,q',t,f⟩ := h
  refine ⟨l,P,x,y,K,pl,w,e,c,i,o,m,u,b,pb,N,q',t,?_⟩
  filter_upwards [f] with ρ a
  obtain ⟨I,a,b,c,j,A,B,D,F,v,a₁,a₂,a₃,a₄,a₅,a₆,a₇,a₈,
    m₁,m₂,m₃,m₄,m₅,m₆,m₇,m₈,m₉,m₁₀,g⟩ := a
  refine ⟨I,a,b,c,j,A,B,D,F,v,a₁,a₂,a₃,a₄,a₅,a₆,a₇,a₈,
    m₁,m₂,m₃,m₄,m₅,m₆,m₇,m₈,m₉,m₁₀,g,?_⟩
  obtain ⟨_,_,_,_,_,_,_,e,_,_,_,_,_,_,h,_⟩ := m₁₀ 1 zero_lt_one
  have z := LaunchCap.winding v e
  rw [funext h] at z
  simpa using z


/-- The bound may vary with the chosen winding. It applies to every
dilation, every smoothing radius up to one and every angular step. -/
theorem coil_local (μ τ b : ℝ) (hp : 0 < μ) (pt : 0 < τ) (pb : 0 < b) :
    ∃ a : Preparation, a.Sharp ∧
      (∀ c ∈ Icc (52000:ℝ) 52002, ∃ x : Zone a c 1, ∃ y : Zone a c 0.9,
        Homogeneous x ∧ Homogeneous y) ∧
      WeakCoilFamily μ 512696.52288 461426.870592 τ (fun v H =>
        ControlledWall a μ b v H ∧ ∃ C, LaunchCap.Bounds v H C) := by
  obtain ⟨a,p,q,h⟩ := coil_controlled μ τ b hp pt pb
  exact ⟨a,p,q,h.with_cap⟩

end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
