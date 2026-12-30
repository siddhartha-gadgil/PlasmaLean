/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallL2ProjectedLoads

/-! # Uniform fixed-wall estimate for unrestricted one-sided traces -/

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

/-- The outward second fundamental form is extended by tangential
projection. The *unprojected* fields occur in the flux hypothesis. -/
def AllTraces (i o : CurvedFace) (l : ℝ) (W : Set Space) (C : ℝ) : Prop :=
  ∃ ε : ℝ, 0 < ε ∧ ∀ (Ψ : Space ≃ₜ Space) (X Y Z : Space → Space),
    Move Ψ W ε → Traces i l Ψ ε X Y → Traces o l Ψ ε Y Z →
    ∀ {f g : Label} {F G J : Space → Space},
      SurfaceL2 (movedPoint Ψ i) f → SurfaceL2 (movedPoint Ψ o) g →
      Flux (movedPoint Ψ i) (movedPoint Ψ o) X Y Z
        (Ψ '' core i.R i.z) (Ψ '' core o.R o.z) W f g F G J →
      CompatibleHeights i o Ψ X Y Z f g ∧
      CurvatureGap i o Ψ (projected i Ψ X) (projected i Ψ Y)
        (projected o Ψ Y) (projected o Ψ Z) f g C
        (magnetic (Ψ '' core i.R i.z) (Ψ '' core o.R o.z) W F G J)

/-- In the entire fixed neighbourhood, the two inequalities hold
without assuming tangency, curl freeness, or extensions through the
surface. The weak load condition itself forces the normal component
times the height to vanish almost everywhere on each side. -/
theorem all_traces (r : ReferenceStack i o l μ p q U V D) (u : WallBuffer o K W)
    (s : StableLoads M i o l W δ C) (pd : 0 < δ) (pl : 0 < l)
    (fi : FaceBound i l (M i l) i.toTestFace.map (i.X ∘ i.toTestFace.map) (i.Y ∘ i.toTestFace.map))
    (fo : FaceBound o l (M o l) o.toTestFace.map (o.X ∘ o.toTestFace.map) (o.Y ∘ o.toTestFace.map)) :
    AllTraces i o l W C := by
  obtain ⟨ε,⟨d,a,b⟩,pe⟩ := ((distortion.and ((projected_control pl (half_pos pd) fi).and
    (projected_control pl (half_pos pd) fo))).and self_mem_nhdsWithin).exists
  refine ⟨ε,pe,?_⟩
  intro Ψ X Y Z m x y f g F G J hf hg h
  obtain ⟨iv,t⟩ := d Ψ W m
  have hf' := (area_equiv i m.smooth iv).mp hf
  have hg' := (area_equiv o m.smooth iv).mp hg
  have loads := loads_of_flux r u m iv t h
  have c := compatible_heights r u m.smooth iv x y hf' hg' loads
  exact ⟨c,trace_gap r u s pd (a Ψ W X Y m x) (b Ψ W Y Z m y) hf' hg' (c.project loads)⟩

end Persist.GraphMetric.WallL2
end PlasmaLean.Circular.Construction.Flow
