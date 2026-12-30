/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphWallCoilMinimum
public import PlasmaLean.Design.CircularMovingGraphReferenceModes
public import PlasmaLean.Design.CircularMovingGraphWallL2Potential

/-! # One set of strict curvature bounds for the reference and all corrected sheets -/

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

/-- Strict inequalities at the undeformed reference. -/
def ReferenceBounds (i : CurvedFace) (l m : ℝ) :=
  FaceBound i l m i.toTestFace.map (i.X ∘ i.toTestFace.map) (i.Y ∘ i.toTestFace.map)

theorem strict_weights :
    ∃ M : CurvedFace → ℝ → ℝ, (∀ i l, 0 < M i l) ∧
      (∀ (i : CurvedFace) l, (∀ a b, 0 < i.R a b) → ReferenceBounds i l (M i l)) ∧
      ∀ (i o : CurvedFace) (l : ℝ), i.Outward (core i.R i.z) → o.Outward (core o.R o.z) →
      closure (core i.R i.z) ⊆ core o.R o.z →
      ∀ F : SurfacePair →ₗ[ℝ] (Space → Space),
      ContDiff ℝ 15 (fun p : SurfacePair × Space => F p.1 p.2) →
      NearTraces i o {z | CurvatureBound i o l (M i l) (M o l) F z} := by
  choose M p h using face_bound
  refine ⟨M,p,?_,?_⟩
  · intro i l pi
    obtain ⟨A,a⟩ := reference_modes (B := i.X) i pi (.inl fun _ => rfl)
    obtain ⟨B,b⟩ := reference_modes (B := i.Y) i pi (.inr fun _ => rfl)
    have ax : evaluated A = i.X ∘ i.toTestFace.map := funext a
    have by' : evaluated B = i.Y ∘ i.toTestFace.map := funext b
    have eq := (h i l 0 (by simp; exact contDiff_const) A B ax by').self_of_nhds
    have e : wallChart 0 i 0 = i.toTestFace.map := by
      funext q
      simp [wallChart]
    change FaceBound i l (M i l) (wallChart 0 i 0) (evaluated A) (evaluated B) at eq
    rw [e,ax,by'] at eq
    exact eq
  intro i o l oi oo nest F c A B C D a b e d
  have x : Continuous (fun z : TraceTuple => (z.1,z.2.1,z.2.2.1)) :=
    continuous_fst.prodMk (continuous_snd.fst.prodMk continuous_snd.snd.fst)
  have y : Continuous (fun z : TraceTuple => (z.1,z.2.2.2)) :=
    continuous_fst.prodMk continuous_snd.snd.snd
  filter_upwards [(x.tendsto (0,A,B,C,D)).eventually (h i l F c A B (funext a) (funext b)),
    (y.tendsto (0,A,B,C,D)).eventually (h o l F c C D (funext e) (funext d))] with z u v
  exact curvature_of_faces oi oo nest (z := z) u v


end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
