/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphSmoothIncident
public import PlasmaLean.Design.CircularMovingGraphReferenceSupport
public import PlasmaLean.Design.CircularMovingGraphShiftResponse

/-! # Joint differentiability of the fixed incident trace maps -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist.GraphMetric

open PhaseData Frequency CoilControl CoilControl.SmoothBoundary
open CurvedFace
open scoped RealInnerProductSpace
open AmbientShift
open scoped ContDiff

open Metric

theorem differentiable_incident_graphs (i o : CurvedFace) (pi : ∀ a b, 0 < i.R a b)
    (po : ∀ a b, 0 < o.R a b) {K U V : Set Space}
    (dom : Stress.StackDomains i.R i.z o.R o.z U V K)
    (oi : i.Outward (core i.R i.z)) (oo : o.Outward (core o.R o.z))
    (nest : closure (core i.R i.z) ⊆ core o.R o.z)
    (inside : closure (core o.R o.z) ⊆ interior K)
    {F G H : Space → Space}
    (cf : Reference19 (closure (core i.R i.z)) (interior K) F)
    (cg : Reference19 (closure (core o.R o.z) \ core i.R i.z) (interior K) G)
    (ch : Reference19 (core o.R o.z)ᶜ (interior K) H)
    {I : Space → Space} (ci' : ContDiffOn ℝ 2 I (interior K))
    (vi : ∀ x ∈ interior K, fieldCurl I x = 0 ∧ fieldDiv I x = 0)
    (a : HarmonicSide (core o.R o.z)ᶜ)
    (ma : MemLp a.Y 2 (volume.restrict (core o.R o.z)ᶜ))
    (base : EqOn H (I + a.Y) (core o.R o.z)ᶜ)
    (vf : ∀ x ∈ core i.R i.z ∩ interior K, fieldCurl F x = 0 ∧ fieldDiv F x = 0)
    (vg : ∀ x ∈ (core o.R o.z \ core i.R i.z) ∩ interior K, fieldCurl G x = 0 ∧ fieldDiv G x = 0)
    (vh : ∀ x ∈ (core o.R o.z)ᶜ ∩ interior K, fieldCurl H x = 0 ∧ fieldDiv H x = 0)
    (fi : ∀ q, F (i.toTestFace.map q) = i.X (i.toTestFace.map q))
    (gi : ∀ q, G (i.toTestFace.map q) = i.Y (i.toTestFace.map q))
    (go : ∀ q, G (o.toTestFace.map q) = o.X (o.toTestFace.map q))
    (ho : ∀ q, H (o.toTestFace.map q) = o.Y (o.toTestFace.map q))
    [CompactSpace ↥K] {n : ℕ} (l : ℝ) (j : Jet K n)
    (agree : ∀ y : K, jetValue j y = I y) :
    ∃ A B C D : SurfacePair → VectorModes,
      ContDiffAt ℝ 1 A 0 ∧ ContDiffAt ℝ 1 B 0 ∧ ContDiffAt ℝ 1 C 0 ∧ ContDiffAt ℝ 1 D 0 ∧
      (spectralTrace (s := 18) (by norm_num)).Reference i A B 0 ∧
      (spectralTrace (s := 18) (by norm_num)).Reference o C D 0 ∧
      ∀ᶠ x in 𝓝 (0 : SurfacePair),
        i.OnGraphs o l (l • j) (synthesis 19 x.1) (synthesis 19 x.2)
          (fun q => vectorEval (s := 18) (by norm_num) q (A x))
          (fun q => vectorEval (s := 18) (by norm_num) q (B x))
          (fun q => vectorEval (s := 18) (by norm_num) q (C x))
          (fun q => vectorEval (s := 18) (by norm_num) q (D x)) := by
  apply smooth_incident_graphs i o pi po dom oi oo nest inside cf cg ch ci' vi a ma base
    vf vg vh fi gi go ho l j agree
  intro D L cp sub c fix shift _ _ _ rf rg rh
  have inc : closure (core o.R o.z \ core i.R i.z) ⊆ closure (core o.R o.z) \ core i.R i.z :=
    closure_minimal (fun _ m => ⟨subset_closure m.1,m.2⟩) (isClosed_closure.sdiff dom.oi)
  obtain ⟨f,mf⟩ := reference_support cf (Subset.refl _) sub cp
  obtain ⟨g,mg⟩ := reference_support cg inc sub cp
  obtain ⟨h,mh⟩ := reference_support ch dom.oo.isClosed_compl.closure_eq.subset sub cp
  exact shift.regular_stack cp c fix oi oo nest f g h mf mg mh rf rg rh

end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
