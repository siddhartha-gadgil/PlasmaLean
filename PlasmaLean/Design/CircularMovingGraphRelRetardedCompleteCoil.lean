/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelRetardedCoil
public import PlasmaLean.Design.CircularMovingGraphRelRetardedCompleteBurn

/-! # A complete ten-unit pulse on the positive-thickness winding -/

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


def CompleteWall (a : Preparation) (μ b : ℝ) : CoilRequirement :=
  fun v H => ControlledWall a μ b v H ∧ MemLp H 2 volume ∧ Continuous H ∧
    Tendsto H (cocompact Space) (𝓝 0) ∧ (∃ C, LaunchCap.Bounds v H C) ∧
    ∀ {c : ℝ} (x : Zone a c 1) (y : Zone a c 0.9) (e : ℝ), CompleteBurn x y v H e 10 (by norm_num)

/-- The same calibrated winding that gives the two pressure sheets and
fixed-wall launch stability admits self-consistent six-species transport
through the full prescribed duration on all sufficiently large dilations. -/
theorem coil_full (μ τ b : ℝ) (hp : 0 < μ) (pt : 0 < τ) (pb : 0 < b) :
    ∃ a : Preparation, a.Sharp ∧
      (∀ c ∈ Icc (52000:ℝ) 52002, ∃ x : Zone a c 1, ∃ y : Zone a c 0.9,
        Homogeneous x ∧ Homogeneous y) ∧
      WeakCoilFamily μ 512696.52288 461426.870592 τ (CompleteWall a μ b) := by
  obtain ⟨a,p,q,h⟩ := coil_local μ τ b hp pt pb
  refine ⟨a,p,q,h.finite_energy.incident.mono ?_⟩
  intro K l j A B D E v H g
  obtain ⟨⟨⟨z,bd⟩,m⟩,cH,dH⟩ := g
  refine ⟨z,m,cH,dH,bd,?_⟩
  obtain ⟨C,b₀⟩ := bd
  obtain ⟨i,o,U,V,Z,W,Ψ,J,w,_⟩ := z.1
  exact fun {_} x y e => (z.2 x y e).complete (by norm_num) le_rfl w b₀ m cH dH

end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
