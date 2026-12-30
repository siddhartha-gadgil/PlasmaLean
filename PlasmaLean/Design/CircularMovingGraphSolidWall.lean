/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphSolidFilled

/-! # Solid tori for the realized and both stages of the pressure interfaces -/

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
namespace Solid

variable {R z S w : ℝ → ℝ → ℝ} {a t u : ℝ} {x y : ℂ}

/-- Each torus carrying the confining-core data bounds a solid torus. -/
theorem realized {p : Poly} {s : InteriorSeed p} {B : Space → Space} {b : ℝ}
    (t : s.RealizedTorus B R z) (c : ConfiningCore B R z a b) : Filled R z :=
  solid t.emb t.field.R_pos c.compact c.connected.nonempty

variable {i o : CurvedFace} {Ψ : Space ≃ₜ Space}
    {U J D K W : Set Space} {l μ p q b C : ℝ} {j : Jet K 0}
    {A M G F : Map3} {H : Space → Space} {v : TraceVacuum l j A M G F}

/-- Before applying any shape correction, both bounded pressure faces bound
solid tori with the reference labels. -/
theorem reference (u : WallData v H μ p q b i o U J D W Ψ C) :
    Filled i.R i.z ∧ Filled o.R o.z :=
  ⟨solid u.ref.dom.inner u.ref.pi u.ref.dom.ci ⟨_,u.axis⟩,
    solid u.ref.dom.outer u.ref.po u.ref.dom.co ⟨_,u.ref.nest (subset_closure u.axis)⟩⟩

/-- Applying the same ambient correction to the two solid tori transports both
boundary parametrizations and gives exactly the two final pressure cells. -/
theorem corrected (u : WallData v H μ p q b i o U J D W Ψ C) :
    Filled v.R v.z ∧ Filled v.S v.w :=
  ⟨(reference u).1.move Ψ u.inner u.first,(reference u).2.move Ψ u.outer u.last⟩

end Solid
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
