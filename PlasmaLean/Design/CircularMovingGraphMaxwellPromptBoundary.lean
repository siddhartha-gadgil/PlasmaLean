/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphMaxwellPromptNormal

/-! # Field values off a sheet determine its transverse observations -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open MaxwellGroup MaxwellGroup.Kirchhoff
open scoped RealInnerProductSpace ContDiff Interval

open PhaseData CoilControl CoilControl.SmoothBoundary CurvedFace
open PolynomialField Vacuum Design.RationalStellarator Stress
open CoilControl.Newton Sheet
namespace Prompt

variable {Ψ : Space ≃ₜ Space} {f : CurvedFace} {S : Set Space}
  {B X Y : Space → Space}

theorem boundary_follows (r : RegularMove Ψ) (o : f.Outward (core f.R f.z))
    (a : Continuous X) (b : Continuous Y)
    (e : Ψ '' core f.R f.z = S) (s : IsOpen S)
    (j : ∀ q, movedPoint Ψ f q ∈ frontier S)
    (l : ∀ q, ∀ᶠ x in 𝓝 (movedPoint Ψ f q), x ∈ S → B x = X x)
    (m : ∀ q, ∀ᶠ x in 𝓝 (movedPoint Ψ f q), x ∉ closure S → B x = Y x) :
    Follows B (boundary r f a b) := by
  intro q v hv
  obtain ⟨g,h⟩ := moved_sides r o e s (j q) (v:=v) hv
  let x := movedPoint Ψ f q
  refine ⟨X x,Y x,?_,?_,rfl⟩
  · refine ((a.tendsto x).comp (approach x v)).congr' ?_
    filter_upwards [g,(approach x v).eventually (l q)] with y hy ly
    exact (ly hy).symm
  refine ((b.tendsto x).comp (approach x (-v))).congr' ?_
  filter_upwards [h,(approach x (-v)).eventually (m q)] with y hy my
  exact (my hy).symm

end Prompt
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
