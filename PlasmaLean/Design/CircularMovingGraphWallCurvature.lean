/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallCurvatureBound

/-! # Curvature control by tangential derivatives of the physical traces -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton
open PhaseData Stress Metric Persist
namespace Persist.GraphMetric
open CoilControl SmoothBoundary Frequency CurvedFace
open scoped RealInnerProductSpace


/-- The constant at each interface depends only on its reference face and the
amplitude. It can be chosen before imposing any condition on the next gap. -/
theorem curvature_weights :
    ∃ M : CurvedFace → ℝ → ℝ, (∀ i l, 0 < M i l) ∧
      ∀ (i o : CurvedFace) (l : ℝ), i.Outward (core i.R i.z) → o.Outward (core o.R o.z) →
      closure (core i.R i.z) ⊆ core o.R o.z →
      ∀ F : SurfacePair →ₗ[ℝ] (Space → Space),
      ContDiff ℝ 15 (fun p : SurfacePair × Space => F p.1 p.2) →
      NearTraces i o {z | CurvatureBound i o l (M i l) (M o l) F z} := by
  choose M p h using face_bound
  refine ⟨M,p,?_⟩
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
