/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphAuditPeriodBase

/-! # Joint pressure traces with exact scaling of both shell periods -/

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

namespace PeriodAudit

/-- Convert the solver's coordinate on the one-dimensional control space
to the relative perturbation of the physical field. -/
def relative (i : CurvedFace) (l t : ℝ) := t * (l⁻¹ * (flowPeriod i)⁻¹)

def Exact (i o : CurvedFace) (l : ℝ) (F G : Space → Space)
    (x : SurfacePair) (s : ℝ) (A B C : VectorModes) : Prop :=
  (∀ φ, tracePeriod i l (x.1,A) φ = Stress.meridional i.toTestFace.map (l • F) φ) ∧
  (∀ φ, tracePeriod i l (x.1,B) φ = (1+s) * Stress.meridional i.toTestFace.map (l • G) φ) ∧
  (∀ φ, tracePeriod o l (x.2,C) φ = (1+s) * Stress.meridional o.toTestFace.map (l • G) φ)

theorem loop_pressure_paths (i o : CurvedFace) (pi : ∀ a b, 0 < i.R a b)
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
    (h : loopSpan K n μ) (baseJet : h.val = l • j)
    {Ω : Set Space} (shell : VacuumField Ω i.Y)
    (mem : ∀ q, i.toTestFace.map q ∈ Ω) :
    ∃ (f : Space → ℝ) (a : loopSpan K n μ → HarmonicSide (core o.R o.z)ᶜ),
      ContDiff ℝ 2 f ∧
      (∀ w, MemLp (a w).Y 2 (volume.restrict (core o.R o.z)ᶜ)) ∧
      (∀ w q, ∃ y, fderiv ℝ o.toTestFace.map q y =
        (l⁻¹ • loop_field w + (a w).Y) (o.toTestFace.map q)) ∧
    ∃ A B C D : (SurfacePair × ℝ) × loopSpan K n μ → VectorModes,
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
      i.ProjectedChange (spectralTrace (s := 18) (by norm_num)) A B (periodPath SurfacePair h) (l⁻¹ • (longitudeField + gradient f)) ∧
      (∀ w, i.FieldChange (spectralTrace (s := 18) (by norm_num)) A B
        (incidentPath SurfacePair h w) 0 ∧
        o.FieldChange (spectralTrace (s := 18) (by norm_num)) C D
          (incidentPath SurfacePair h w) (l⁻¹ • loop_field w + (a w).Y)) ∧
      ∀ᶠ p : (SurfacePair × ℝ) × loopSpan K n μ in 𝓝 (0,h),
      i.OnGraphs o l p.2.val (synthesis 19 p.1.1.1) (synthesis 19 p.1.1.2)
        (fun q => vectorEval (s := 18) (by norm_num) q (A p))
        (fun q => vectorEval (s := 18) (by norm_num) q (B p))
        (fun q => vectorEval (s := 18) (by norm_num) q (C p))
        (fun q => vectorEval (s := 18) (by norm_num) q (D p)) ∧
        Exact i o l F G p.1.1 (relative i l p.1.2) (A p) (B p) (C p) := by
  let : CompleteSpace (loopSpan K n μ) :=
    (show IsClosed (loopSpan K n μ : Set (Jet K n)) from isClosed_closure).completeSpace_coe
  let Q := fun z : loopSpan K n μ => l⁻¹ • loop_field z
  have vac (z) : VacuumField (interior K) (Q z) :=
    (loop_field_vacuum z).smul l⁻¹
  have obs (x) (hx : x ∈ interior K) : ∃ R : loopSpan K n μ →L[ℝ] Space, ∀ z, R z = Q z x := by
    obtain ⟨R,e⟩ := loop_field_point (n := n) (μ := μ) x (interior_subset hx)
    exact ⟨l⁻¹ • R,fun z => by simp [Q,e]⟩
  obtain ⟨g,mg,reg,curl,div,point,tan⟩ := incident_background i o oi oo dom.co nest inside Q vac obs
  obtain ⟨_,f,cf',dir⟩ := shell_direction i pi shell mem
  obtain ⟨A,B,C,D,ca,cb,cc,cd,ri,ro,paths,graphs⟩ :=
    incident_pressure_paths i o pi po dom oi oo nest inside cf cg ch ci' vi a ma base vf vg vh
      fi gi go ho l j agree pl ji jo ix iy ox oy
  let c := l⁻¹ * (flowPeriod i)⁻¹
  let J := (loopSpan K n μ).subtype
  let P := fun z => Q z + (g z).Y
  obtain ⟨T,ct,t0,response⟩ := pointwise_incident_family i o pi po dom oi oo nest inside P
    reg curl point tan J Q (fun z => (vac z).contDiffOn)
      (fun z x m => ⟨(vac z).curl_eq_zero x m,(vac z).div_eq_zero x m⟩)
      (fun z y => by
        change jetValue z.val y = l • l⁻¹ • loop_field z y
        rw [loop_field_eval,smul_inv_smul₀ pl.ne'])
      (fun z => ⟨g z,mg z,fun _ _ => rfl⟩) div
  obtain ⟨u,v,w,z⟩ := smooth_controls h c A B C D T ca cb cc cd ct
  rw [← baseJet] at graphs
  refine ⟨f,g,cf',mg,tan,innerControl A,shellControl c B,shellControl c C,
    outerControl h D T,u,v,w,z,?_,?_,?_,⟨_,shell_period i A B h c ri,?_⟩,?_,?_⟩
  · intro q
    simpa only [innerControl,shellControl,Prod.fst_zero,Prod.snd_zero,zero_mul,add_zero,one_smul]
      using ri q
  · intro q
    simpa only [shellControl,outerControl,Prod.fst_zero,Prod.snd_zero,zero_mul,add_zero,one_smul,
      sub_self,map_zero] using ro q
  · intro d
    exact control_pressure h c A B C D T (paths d).1 (paths d).2
  · intro q
    simpa only [c,mul_smul,Pi.smul_apply,real_inner_smul_left] using
      congrArg (fun x : ℝ => l⁻¹ * x) (dir q).symm
  · intro y
    exact ⟨shell_incident i A B h c y,outer_incident h c C D T o y (P y) (t0 y)⟩
  have graph := control_graphs h c A B C D T J (graphs.mono fun _ t => t.1) response
  have tend : Tendsto (fun z : (SurfacePair × ℝ) × loopSpan K n μ => z.1.1) (𝓝 (0,h)) (𝓝 0) :=
    continuousAt_fst.fst
  filter_upwards [graph,tend.eventually graphs] with z gz hz
  refine ⟨gz,hz.2.1,?_,?_⟩
  · intro φ
    rw [shellControl,scale,hz.2.2.1]
    rfl
  · intro φ
    rw [shellControl,scale,hz.2.2.2]
    rfl

end PeriodAudit
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
