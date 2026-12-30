/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphAuditNormalPhysical
public import PlasmaLean.Design.CircularMovingGraphAuditIncidentSpan
public import PlasmaLean.Design.CircularMovingGraphReferenceCoils

/-! # The reference field and Neumann data from the incident-field split -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

open PhaseData Frequency CoilControl CoilControl.SmoothBoundary
open CurvedFace
open scoped RealInnerProductSpace
open AmbientShift
open scoped ContDiff

open Metric

namespace TraceAudit
open Stress Fields.CylAlgebra TraceProduct ShapeAudit CircleAudit
open scoped Classical

variable {i o : CurvedFace} {U V K L : Set Space} {F G H : Space → Space}
    {D : SurfacePair →ₗ[ℝ] (Space → Space)}
variable [CompactSpace ↥K] {n : ℕ} {μ l p q : ℝ} {j : loopSpan K n μ}

variable {N O : Set Space} {I : Space → Space} {a : HarmonicSide (core o.R o.z)ᶜ}

omit [CompactSpace ↥K] in
theorem germ_base (r : ReferenceStack i o l μ p q U V O) (pl : 0 < l)
    (g : IncidentAudit.Germ o O N I a)
    (inside : closure (core o.R o.z) ⊆ interior K) (sub : K ⊆ core o.R o.z ∪ N) :
    Base i o U V K i.X i.Y (I + a.Y) := by
  have edge : range o.toTestFace.map ⊆ K := by
    apply Subset.trans _ (inside.trans interior_subset)
    rw [o.closure_core_eq r.oo]
    exact subset_union_right
  have dom : StackDomains i.R i.z o.R o.z U V K :=
    { r.dom with outside := fun _ m => ⟨(r.dom.outside m).1,edge m⟩ }
  have vg (x) (hx : x ∈ core o.R o.z \ core i.R i.z) : x ∈ V :=
    r.dom.middle ⟨subset_closure hx.1,hx.2⟩
  have vi (x) (hx : x ∈ core i.R i.z) : x ∈ U := r.dom.first (subset_closure hx)
  have cov : (core o.R o.z)ᶜ ∩ interior K ⊆ N :=
    fun _ h => (sub (interior_subset h.2)).resolve_left h.1
  have v := (r.unscaled_vac pl).mono g.openN g.inD
  refine ⟨dom,r.oi,r.oo,r.nest,inside,
    ⟨U,r.vi.isOpen,inter_subset_left.trans r.dom.first,
      fun x hx => (r.vi.analyticOnNhd x hx).contDiffAt.contDiffWithinAt⟩,
    ⟨V,r.vg.isOpen,inter_subset_left.trans r.dom.middle,
      fun x hx => (r.vg.analyticOnNhd x hx).contDiffAt.contDiffWithinAt⟩,
    ⟨N,g.openN,cov,?_⟩,
    (fun x hx => ⟨r.vi.curl_eq_zero _ (vi x hx.1),r.vi.div_eq_zero _ (vi x hx.1)⟩),
    (fun x hx => ⟨r.vg.curl_eq_zero _ (vg x hx.1),r.vg.div_eq_zero _ (vg x hx.1)⟩),
    ?_,fun _ => rfl,fun _ => rfl,fun _ => by rw [r.same],
    fun y => (g.eq (g.surface (mem_range_self y))).symm⟩
  · exact (show ContDiffOn ℝ 19 o.Y N from
      fun x hx => (v.analyticOnNhd x hx).contDiffAt.contDiffWithinAt).congr g.eq.symm
  intro x hx
  have e := g.eq.eventuallyEq_of_mem (g.openN.mem_nhds (cov hx))
  rw [fieldCurl,fieldDiv,← e.fderiv_eq]
  exact ⟨v.curl_eq_zero x (cov hx),v.div_eq_zero x (cov hx)⟩

end TraceAudit

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
