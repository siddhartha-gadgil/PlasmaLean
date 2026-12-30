/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallL2TraceGap

/-! # The uniform wall estimate for any four tangent traces -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

open PhaseData Stress Metric Persist

namespace Persist.GraphMetric.WallL2

open CoilControl SmoothBoundary Frequency CurvedFace Fields.QSRank
open scoped Classical ComplexConjugate RealInnerProductSpace ContDiff ENNReal

variable {i o : CurvedFace} {X Y Z : Space → Space} {Ψ : Space ≃ₜ Space}
    {K U V D W : Set Space} {l μ p q δ C E ε : ℝ} {f g : Label}
    {M : CurvedFace → ℝ → ℝ}

/-- A common way to read the physical L² flux assumption. -/
theorem loads_of_flux (r : ReferenceStack i o l μ p q U V D) (u : WallBuffer o K W)
    (m : Move Ψ W ε) (iv : ∀ x, (fderiv ℝ Ψ x).IsInvertible)
    (dist : ∀ x, |(fderiv ℝ Ψ x).det| * ‖(fderiv ℝ Ψ x).inverse‖^2 ≤ 2)
    {F G J : Space → Space}
    (h : Flux (movedPoint Ψ i) (movedPoint Ψ o) X Y Z
      (Ψ '' core i.R i.z) (Ψ '' core o.R o.z) W f g F G J) :
    PulledLoads i o (W \ core o.R o.z) (pullDensity i Ψ X)
      (pullDensity i Ψ Y) (pullDensity o Ψ Y) (pullDensity o Ψ Z) f g
      (magnetic (Ψ '' core i.R i.z) (Ψ '' core o.R o.z) W F G J) := by
  have ci : IsCompact (closure (Ψ '' core i.R i.z)) := by
    rw [← Ψ.image_closure]
    exact r.dom.ci.image Ψ.continuous
  have co : IsCompact (closure (Ψ '' core o.R o.z)) := by
    rw [← Ψ.image_closure]
    exact r.dom.co.image Ψ.continuous
  exact pull (h.tests ci co u.cp) r u m.smooth iv dist rfl rfl rfl rfl m.image

/-- No curl, divergence or ambient differentiability hypothesis on the
four traces. Curvatures use the second fundamental forms themselves. -/
theorem tangent_nearby (r : ReferenceStack i o l μ p q U V D) (u : WallBuffer o K W)
    (s : StableLoads M i o l W δ C) (pd : 0 < δ) (pl : 0 < l)
    (fi : FaceBound i l (M i l) i.toTestFace.map (i.X ∘ i.toTestFace.map) (i.Y ∘ i.toTestFace.map))
    (fo : FaceBound o l (M o l) o.toTestFace.map (o.X ∘ o.toTestFace.map) (o.Y ∘ o.toTestFace.map)) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ (Ψ : Space ≃ₜ Space) (X Y Z : Space → Space),
      Move Ψ W ε → TangentTraces i l Ψ ε X Y → TangentTraces o l Ψ ε Y Z →
      ∀ {f g : Label} {F G J : Space → Space},
      SurfaceL2 (movedPoint Ψ i) f → SurfaceL2 (movedPoint Ψ o) g →
      Flux (movedPoint Ψ i) (movedPoint Ψ o) X Y Z
        (Ψ '' core i.R i.z) (Ψ '' core o.R o.z) W f g F G J →
      CurvatureGap i o Ψ X Y Y Z f g C
        (magnetic (Ψ '' core i.R i.z) (Ψ '' core o.R o.z) W F G J) := by
  obtain ⟨ε,⟨d,a,b⟩,pe⟩ := ((distortion.and ((traces_control pl (half_pos pd) fi).and
    (traces_control pl (half_pos pd) fo))).and self_mem_nhdsWithin).exists
  refine ⟨ε,pe,?_⟩
  intro Ψ X Y Z m x y f g F G J hf hg h
  obtain ⟨iv,t⟩ := d Ψ W m
  exact trace_gap r u s pd (a Ψ W X Y m x) (b Ψ W Y Z m y)
    ((area_equiv i m.smooth iv).mp hf) ((area_equiv o m.smooth iv).mp hg)
    (loads_of_flux r u m iv t h)

end Persist.GraphMetric.WallL2
end PlasmaLean.Circular.Construction.Flow
