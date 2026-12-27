/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelMildWall

/-! # A common winding for the launch and self-consistent spatial approximations -/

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


theorem WeakCoilFamily.finite_energy {μ p q τ : ℝ} {r : CoilRequirement}
    (h : WeakCoilFamily μ p q τ r) :
    WeakCoilFamily μ p q τ (fun v H => r v H ∧ MemLp H 2 volume) := by
  obtain ⟨l,P,x,y,K,pl,w,e,c,i,o,m,u,b,pb,N,q',t,f⟩ := h
  refine ⟨l,P,x,y,K,pl,w,e,c,i,o,m,u,b,pb,N,q',t,?_⟩
  filter_upwards [f] with ρ a
  obtain ⟨I,a,b,c,j,A,B,D,F,v,a₁,a₂,a₃,a₄,a₅,a₆,a₇,a₈,
    m₁,m₂,m₃,m₄,m₅,m₆,m₇,m₈,m₉,m₁₀,g⟩ := a
  refine ⟨I,a,b,c,j,A,B,D,F,v,a₁,a₂,a₃,a₄,a₅,a₆,a₇,a₈,
    m₁,m₂,m₃,m₄,m₅,m₆,m₇,m₈,m₉,m₁₀,g,?_⟩
  simpa using spatial_mem m₁₀ zero_lt_one

def SmoothedWall (a : Preparation) (μ b : ℝ) : CoilRequirement :=
  fun v H => KineticWall a μ b v H ∧
    ∀ {c : ℝ} (x : Zone a c 1) (y : Zone a c 0.9), ∀ e d, 0 < d → SmoothedBurn x y v H e d

/-- The two pressure levels and the common launch wall are unchanged.
For every positive dilation the coupled kinetic and field equations
hold with the exact reaction and the prescribed regularizations. -/
theorem coil_smoothed (μ τ b : ℝ) (hp : 0 < μ) (pt : 0 < τ) (pb : 0 < b) :
    ∃ a : Preparation, a.Sharp ∧
      (∀ c ∈ Icc (52000:ℝ) 52002, ∃ x : Zone a c 1, ∃ y : Zone a c 0.9,
        Homogeneous x ∧ Homogeneous y) ∧
      WeakCoilFamily μ 512696.52288 461426.870592 τ (SmoothedWall a μ b) := by
  obtain ⟨a,h,z,r⟩ := coil_kinetic μ τ b hp pt pb
  refine ⟨a,h,z,r.finite_energy.mono ?_⟩
  intro K l j A B D E v H g
  refine ⟨g.1,?_⟩
  obtain ⟨i,o,U,V,Z,W,Ψ,C,d,_⟩ := g.1
  exact fun {_} x y => smoothed_burn v d g.2 x y

end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
