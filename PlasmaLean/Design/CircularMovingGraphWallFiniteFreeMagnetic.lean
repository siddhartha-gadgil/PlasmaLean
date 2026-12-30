/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphWallFiniteFreeOrthogonal
public import PlasmaLean.Design.CircularMovingGraphSolidWall

/-! # Solenoidality and finite energy for the whole corrected field -/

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

open WallPath.Nonlinear Stress Metric
open Liouville PlasmaLean.Design.ShapedWallSheet

open CurvedFace


/-- Global integrability and solenoidality also hold through the winding. -/
def GlobalMagnetic (B : Space → Space) :=
  MemLp B 2 volume ∧ WeakSolenoidal univ B

theorem GlobalMagnetic.sum {B E : Space → Space} (x : GlobalMagnetic B)
    (y : GlobalMagnetic E) : GlobalMagnetic (B+E) := by
  refine ⟨x.1.add y.1,?_⟩
  intro f c k sub
  obtain ⟨a,ea⟩ := x.2 f c k sub
  obtain ⟨b,eb⟩ := y.2 f c k sub
  simp only [Pi.add_apply,map_add]
  exact ⟨a.add b,by rw [integral_add a b,ea,eb,zero_add]⟩

theorem WallData.global_magnetic {i o : CurvedFace} {Ψ : Space ≃ₜ Space}
    {U J D K W : Set Space} {l μ p q b C : ℝ} {j : Jet K 0}
    {A M G F : Map3} {H : Space → Space} {v : TraceVacuum l j A M G F}
    (u : WallData v H μ p q b i o U J D W Ψ C) (g : GlobalMagnetic H) :
    GlobalMagnetic (v.field H) := by
  obtain ⟨_,_,⟨Ω,vac,sub,ej⟩,_⟩ := u.pressure
  have face : range (torusMap v.R v.z) ⊆ Ω := by
    rw [← (Solid.corrected_boundary u).1]
    exact frontier_subset_closure.trans (v.nested.trans (subset_closure.trans
      (v.inside.trans (interior_subset.trans sub))))
  have step : GlobalMagnetic (v.field H-H) :=
    ⟨MaxwellGroup.step_mem v vac sub,MaxwellGroup.weak_step v vac sub ej face⟩
  simpa only [sub_add_cancel] using step.sum g

theorem coil_global {K : Set Space} {N : ℕ} {m : Fin N → Mount} {ρ : ℝ}
    (ok : ∀ k, LoopOK K (m k).line) (clear : ∀ k, (m k).Clear K ρ)
    (μ : ℝ) (b : Fin N → ℝ) : GlobalMagnetic (volumeField μ (totalCurrent m ρ b)) :=
  ⟨RelBackground.finite_mem ok clear μ b,
    RelBackground.solenoidal (bounded_winding m clear μ b)⟩

end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
