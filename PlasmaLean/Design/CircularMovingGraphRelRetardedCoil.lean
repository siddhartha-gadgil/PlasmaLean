/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelRetardedShort
public import PlasmaLean.Design.CircularMovingGraphRelCapFamily
public import PlasmaLean.Design.CircularMovingGraphRelMildFamily
public import PlasmaLean.Design.CircularMovingGraphRelBackgroundContinuous

/-! # The actual coil family with positive-time self-consistent transport -/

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


theorem WeakCoilFamily.incident {μ p q τ : ℝ} {r : CoilRequirement}
    (h : WeakCoilFamily μ p q τ r) :
    WeakCoilFamily μ p q τ (fun v H => r v H ∧ Continuous H ∧ Tendsto H (cocompact Space) (𝓝 0)) := by
  obtain ⟨l,P,x,y,K,pl,w,e,c,i,o,m,u,b,pb,N,q',t,f⟩ := h
  refine ⟨l,P,x,y,K,pl,w,e,c,i,o,m,u,b,pb,N,q',t,?_⟩
  filter_upwards [f] with ρ a
  obtain ⟨I,a,b,c,j,A,B,D,F,v,a₁,a₂,a₃,a₄,a₅,a₆,a₇,a₈,
    m₁,m₂,m₃,m₄,m₅,m₆,m₇,m₈,m₉,m₁₀,g⟩ := a
  refine ⟨I,a,b,c,j,A,B,D,F,v,a₁,a₂,a₃,a₄,a₅,a₆,a₇,a₈,
    m₁,m₂,m₃,m₄,m₅,m₆,m₇,m₈,m₉,m₁₀,g,?_⟩
  obtain ⟨_,_,_,_,_,_,_,e,_,_,cp,_,off,_,h,_⟩ := m₁₀ 1 zero_lt_one
  have z := And.intro (winding_cont e cp off) (winding_decay e cp off)
  rw [funext h] at z
  simpa using z

def ShortWall (a : Preparation) (μ b : ℝ) : CoilRequirement :=
  fun v H => ControlledWall a μ b v H ∧ MemLp H 2 volume ∧ Continuous H ∧
    Tendsto H (cocompact Space) (𝓝 0) ∧ (∃ C, LaunchCap.Bounds v H C) ∧
    ∀ {c : ℝ} (x : Zone a c 1) (y : Zone a c 0.9) (e : ℝ), ShortBurn x y v H e 10

/-- A common thin-coil family with a true whole-space solution on a
positive common time interval for all sufficiently large dilations.
The guarantee is for a prefix of the ten-unit target interval. -/
theorem coil_short (μ τ b : ℝ) (hp : 0 < μ) (pt : 0 < τ) (pb : 0 < b) :
    ∃ a : Preparation, a.Sharp ∧
      (∀ c ∈ Icc (52000:ℝ) 52002, ∃ x : Zone a c 1, ∃ y : Zone a c 0.9,
        Homogeneous x ∧ Homogeneous y) ∧
      WeakCoilFamily μ 512696.52288 461426.870592 τ (ShortWall a μ b) := by
  obtain ⟨a,p,q,h⟩ := coil_local μ τ b hp pt pb
  refine ⟨a,p,q,h.finite_energy.incident.mono ?_⟩
  intro K l j A B D E v H g
  obtain ⟨⟨⟨z,bd⟩,m⟩,cH,dH⟩ := g
  refine ⟨z,m,cH,dH,bd,?_⟩
  obtain ⟨C,b₀⟩ := bd
  obtain ⟨i,o,U,V,Z,W,Ψ,J,w,_⟩ := z.1
  exact fun {_} x y e => (z.2 x y e).short (by norm_num) w b₀ m cH.measurable

end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
