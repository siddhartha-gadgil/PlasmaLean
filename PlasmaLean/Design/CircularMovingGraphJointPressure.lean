/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphJointControl
public import PlasmaLean.Design.CircularMovingGraphPointwiseIncident
public import PlasmaLean.Design.CircularMovingGraphIncidentPressure

/-! # Joint graph controls and both pressure derivatives -/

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


open Frequency



open Stress Fields.CylAlgebra

open TraceProduct

theorem joint_pressure_paths (i o : CurvedFace) (pi : ∀ a b, 0 < i.R a b)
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
    (agree : ∀ y : K, jetValue j y = I y)
    {μ p r s : ℝ} (pl : 0 < l) (ji : i.BaseJump l μ p r) (jo : o.BaseJump l μ r s)
    (ix : FaceVacuum i i.X) (iy : FaceVacuum i i.Y)
    (ox : FaceVacuum o o.X) (oy : FaceVacuum o o.Y)
    {J : Type} [NormedAddCommGroup J] [NormedSpace ℝ J] [CompleteSpace J]
    (L : J →ₗ[ℝ] Jet K n) (h : J) (baseJet : L h = l • j) (c : ℝ)
    (P : J → Space → Space)
    (reg : ∀ w, Reference19 (core o.R o.z)ᶜ (interior K) (P w))
    (curl : ∀ w x, x ∈ (core o.R o.z)ᶜ ∩ interior K → fieldCurl (P w) x = 0)
    (point : ∀ x ∈ (core o.R o.z)ᶜ ∩ interior K, ∃ R : J →L[ℝ] Space, ∀ w, R w = P w x)
    (tan : ∀ w q, ∃ y, fderiv ℝ o.toTestFace.map q y = P w (o.toTestFace.map q))
    (Q : J → Space → Space)
    (ci : ∀ w, ContDiffOn ℝ 2 (Q w) (interior K))
    (vac : ∀ w y, y ∈ interior K → fieldCurl (Q w) y = 0 ∧ fieldDiv (Q w) y = 0)
    (matchesJet : ∀ w (y : K), jetValue (L w) y = l • Q w y)
    (background : ∀ w, ∃ a : HarmonicSide (core o.R o.z)ᶜ,
      MemLp a.Y 2 (volume.restrict (core o.R o.z)ᶜ) ∧
      EqOn (P w) (Q w + a.Y) (core o.R o.z)ᶜ)
    (div : ∀ w y, y ∈ (core o.R o.z)ᶜ ∩ interior K → fieldDiv (P w) y = 0) :
    ∃ A B C D : (SurfacePair × ℝ) × J → VectorModes,
      ContDiffAt ℝ 1 A (0,h) ∧ ContDiffAt ℝ 1 B (0,h) ∧
      ContDiffAt ℝ 1 C (0,h) ∧ ContDiffAt ℝ 1 D (0,h) ∧
      (spectralTrace (s := 18) (by norm_num)).Reference i A B (0,h) ∧
      (spectralTrace (s := 18) (by norm_num)).Reference o C D (0,h) ∧
      (∀ d : SurfacePair,
        let y := spectral_shape i o oi oo dom.ci dom.co nest (le_refl 19) d
        (spectralTrace (s := 18) (by norm_num)).PressurePath i A B (shapePath h d)
          (synthesis 19 d.1) y.innerSide.Y y.shell.Y ∧
        (spectralTrace (s := 18) (by norm_num)).PressurePath o C D (shapePath h d)
          (synthesis 19 d.2) y.shell.Y y.outside.Y) ∧
      i.FieldChange (spectralTrace (s := 18) (by norm_num)) A B (periodPath SurfacePair h) (c • i.Y) ∧
      (∀ w, i.FieldChange (spectralTrace (s := 18) (by norm_num)) A B
        (incidentPath SurfacePair h w) 0 ∧
        o.FieldChange (spectralTrace (s := 18) (by norm_num)) C D
          (incidentPath SurfacePair h w) (P w)) ∧
      ∀ᶠ p : (SurfacePair × ℝ) × J in 𝓝 (0,h),
      i.OnGraphs o l (L p.2) (synthesis 19 p.1.1.1) (synthesis 19 p.1.1.2)
        (fun q => vectorEval (s := 18) (by norm_num) q (A p))
        (fun q => vectorEval (s := 18) (by norm_num) q (B p))
        (fun q => vectorEval (s := 18) (by norm_num) q (C p))
        (fun q => vectorEval (s := 18) (by norm_num) q (D p)) := by
  obtain ⟨A,B,C,D,ca,cb,cc,cd,ri,ro,paths,graphs⟩ :=
    incident_pressure_paths i o pi po dom oi oo nest inside cf cg ch ci' vi a ma base vf vg vh
      fi gi go ho l j agree pl ji jo ix iy ox oy
  obtain ⟨T,ct,t0,response⟩ := pointwise_incident_family i o pi po dom oi oo nest inside P
    reg curl point tan L Q ci vac matchesJet background div
  obtain ⟨u,v,w,z⟩ := smooth_controls h c A B C D T ca cb cc cd ct
  rw [← baseJet] at graphs
  refine ⟨innerControl A,shellControl c B,shellControl c C,outerControl h D T,u,v,w,z,
    ?_,?_,?_,shell_period i A B h c ri,?_,control_graphs h c A B C D T L graphs response⟩
  · intro q
    simpa only [innerControl,shellControl,Prod.fst_zero,Prod.snd_zero,zero_mul,add_zero,one_smul]
      using ri q
  · intro q
    simpa only [shellControl,outerControl,Prod.fst_zero,Prod.snd_zero,zero_mul,add_zero,one_smul,
      sub_self,map_zero] using ro q
  · intro d
    exact control_pressure h c A B C D T (paths d).1 (paths d).2
  · intro y
    exact ⟨shell_incident i A B h c y,outer_incident h c C D T o y (P y) (t0 y)⟩

end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
