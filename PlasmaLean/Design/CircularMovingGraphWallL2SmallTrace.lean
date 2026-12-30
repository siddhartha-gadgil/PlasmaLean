/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallL2Jet

/-! # Piola transport preserves smallness of C¹ traces under C² perturbations -/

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

variable {i o : CurvedFace} {X Y Z : Space → Space}
    {A B : Map3} {δ ε l m : ℝ} {Ψ : Space ≃ₜ Space} {W : Set Space}

theorem small_density (i : CurvedFace) (cx : ContDiff ℝ 1 A) (p : 0 < δ) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ (Ψ : Space ≃ₜ Space) (W : Set Space) (B : Map3),
      Move Ψ W ε → ContDiff ℝ 1 B → Small ε (B - A) →
      Small δ (fun q => i.area q • A q - piolaTrace Ψ i B q) := by
  obtain ⟨a,t,pa⟩ := ((small_compose _ (densityDiff_smooth i cx) (densityDiff_zero i A) p).and
    self_mem_nhdsWithin).exists
  filter_upwards [change_small i pa,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds pa)] with ε s pe Ψ W B m cy b
  have d := change_smooth i m.smooth
  have u := t _ (d.prodMk (cy.sub cx)) ((s Ψ W m).pair (b.mono (le_of_lt pe)) d (cy.sub cx))
  rw [← funext (densityDiff_eq i A B m.smooth)]
  exact u

theorem trace_small (i : CurvedFace) (l : ℝ) (cx : ContDiff ℝ 1 (X ∘ i.toTestFace.map))
    (tx : ∀ q, ∃ u, fderiv ℝ i.toTestFace.map q u = X (i.toTestFace.map q)) (p : 0 < δ) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ (Ψ : Space ≃ₜ Space) (W : Set Space) (Y : Space → Space),
      Move Ψ W ε → ContDiff ℝ 1 (Y ∘ movedPoint Ψ i) →
      Small ε (Y ∘ movedPoint Ψ i - l • (X ∘ i.toTestFace.map)) →
      (∀ q, ∃ u, fderiv ℝ (movedPoint Ψ i) q u = Y (movedPoint Ψ i q)) →
      SmallTangential i (i.traceVector l X - piolaTrace Ψ i (Y ∘ movedPoint Ψ i)) δ := by
  obtain ⟨a,t,pa⟩ := ((small_tangent i p).and self_mem_nhdsWithin).exists
  have x : ContDiff ℝ 1 (l • (X ∘ i.toTestFace.map)) := (contDiff_const (c := l)).smul cx
  filter_upwards [small_density i x pa,distortion] with ε s d Ψ W Y m cy small ty
  have iv := (d Ψ W m).1
  have tr : ContDiff ℝ 1 (i.traceVector l X) := i.area_smooth.smul x
  refine t _ (tr.sub (piola_smooth i m.smooth iv cy)) (s Ψ W _ m cy small) ?_ ?_
  · intro q
    obtain ⟨u,hu⟩ := tx q
    obtain ⟨v,hv⟩ := piola_tangent i m.smooth iv (A := Y ∘ movedPoint Ψ i) ty q
    exact ⟨i.area q • (l • u) - v,by
      rw [map_sub,map_smul,map_smul,hu,hv]; rfl⟩
  intro d hd q
  have e := period i d hd
  simp only [Pi.sub_apply,traceVector,CurvedFace.area,jac_per e q,e q,
    piola_periodic i Ψ Y d hd q]

end Persist.GraphMetric.WallL2
end PlasmaLean.Circular.Construction.Flow
