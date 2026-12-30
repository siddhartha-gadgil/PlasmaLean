/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteReviewPlasma

/-! # The two flux conditions on both corrected plasma regions -/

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

namespace Audit
open FiniteLift WallVacuum

variable {i o : CurvedFace} {Ψ : Space ≃ₜ Space}
    {U J D K W : Set Space} {l μ p q b C : ℝ} {j : Jet K 0}
    {A M G F : Map3} {H : Space → Space}
    {v : TraceVacuum l j A M G F} (u : WallData v H μ p q b i o U J D W Ψ C)

/-- The two test classes impose equivalent conditions in the open regions Ω₀
and Ω₁. The last equivalence includes the sheet in the middle cell, matching the
partition used by the finite energy comparison. -/
theorem plasma_classes (u : WallData v H μ p q b i o U J D W Ψ C) (X : Space → Space) :
    (NullFlux (core v.R v.z) X ↔ Preserved (core v.R v.z) X) ∧
    (NullFlux (core v.S v.w \ closure (core v.R v.z)) X ↔
      Preserved (core v.S v.w \ closure (core v.R v.z)) X) ∧
    (NullFlux (core v.S v.w \ core v.R v.z) X ↔
      Preserved (core v.S v.w \ core v.R v.z) X) := by
  have x := (inner_inwards i u.ref.oi u.ref.dom.ci).move u.reg
  have y := (middle_inwards i o u.ref.oi u.ref.oo u.ref.nest u.ref.dom.co).move u.reg
  rw [u.inner] at x
  rw [image_sdiff Ψ.injective,u.outer,u.inner] at y
  have z := y.openPart
  rw [sdiff_eq,interior_inter,v.dom.oo.interior_eq,interior_compl] at z
  have k := v.dom.co.of_isClosed_subset isClosed_closure
    (closure_mono (sdiff_subset : core v.S v.w \ closure (core v.R v.z) ⊆ core v.S v.w))
  have m := v.dom.oo.measurableSet.diff (isClosed_closure (s := core v.R v.z)).measurableSet
  exact ⟨⟨x.preserved (inner_side v).cp (inner_side v).md,Preserved.null⟩,
    ⟨z.preserved k m,Preserved.null⟩,
    ⟨y.preserved (middle_side u).cp (middle_side u).md,Preserved.null⟩⟩

end Audit
end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
