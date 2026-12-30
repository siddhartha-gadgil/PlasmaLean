/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphAuditNormalGerm

/-! # Shape, detection and the joint response for the reference configuration -/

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

private theorem vacuum_on_boundary {i : CurvedFace} {B : Space → Space} {D : Set Space}
    (v : VacuumField D B) (sub : range i.toTestFace.map ⊆ D) : FaceVacuum i B :=
  ⟨fun q => (v.analyticOnNhd _ (sub (mem_range_self q))).differentiableAt,
   fun q => v.div_eq_zero _ (sub (mem_range_self q)),
   fun q => v.curl_eq_zero _ (sub (mem_range_self q))⟩

theorem germ_family (r : ReferenceStack i o l μ p q U V O) (pl : 0 < l) (hp : 0 < μ)
    (g : IncidentAudit.Germ o O N I a) (inside : closure (core o.R o.z) ⊆ interior K)
    (s : CurvedFace) (out : s.Outward (core s.R s.z))
    (cp : IsCompact (closure (core s.R s.z))) (radius : ∀ a u, 0 < s.R a u)
    (thin : ∀ x ∈ closure (core s.R s.z), infDist x mirrorAxis < 1)
    (sc : closure (core s.R s.z) ⊆ core o.R o.z ∪ N) (inc : K ⊆ core s.R s.z)
    (lift : Deformation i o K L D) (away : circle 0 ∉ L) (n : ℕ) :
    ∃ (j : loopSpan K n μ) (v : Values i o j) (d : Data i o (restrictJet K n μ j)),
      j.val = l • jet K n I ∧ Shared v d l ∧
      (∀ᶠ w in 𝓝 (0,restrictJet K n μ j), d.models l D L i.X i.Y (I + a.Y) w) ∧
      (∀ᶠ w in 𝓝 (0,j), Realized v l D L i.X i.Y (I + a.Y) w) ∧
      d.Result l μ p q ∧ v.physical l p q (0,j) = 0 ∧
      Shape i o (shapePart (v.physical l p q) j) ∧ Detected i o 1 (v.physical l p q) j := by
  have sub := inc.trans (subset_closure.trans sc)
  have base := germ_base r pl g inside sub
  let j : loopSpan K n μ := ⟨l • jet K n I,(loopSpan K n μ).smul_mem l
    (s.vacuum_jet_mem n out cp radius thin sc g.vac inc hp)⟩
  have vk := g.vac.mono isOpen_interior (interior_subset.trans sub)
  have e (y : ↥K) : jetValue j.val y = l • I y :=
    congrArg (l • ·) (jetValue_vacuum g.vac sub n y)
  have mem := fun y => (r.dom.inside (mem_range_self y)).2
  have pos := (shell_direction i r.pi r.vg mem).1
  obtain ⟨v,d,sh,model,real,f,b,cf,c,resp,motion⟩ :=
    base.full lift away r.pi vk.contDiffOn (fun x hx => ⟨vk.curl_eq_zero _ hx,vk.div_eq_zero _ hx⟩)
      a (g.finite.restrict _) (fun _ _ => rfl) e pl r.ji r.jo
      (vacuum_on_boundary r.vi (fun _ h => (r.dom.inside h).1))
      (vacuum_on_boundary r.vg (fun _ h => (r.dom.inside h).2))
      (vacuum_on_boundary (r.same.symm ▸ r.vg) (fun _ h => (r.dom.outside h).1))
      (vacuum_on_boundary (r.unscaled_vac pl) (fun _ h => (r.dom.outside h).2))
      r.vg mem pos
  obtain ⟨T,ξ,β,⟨mark⟩,irr,ran⟩ := r.mark
  have reg : Region i o := ⟨r.oi,r.oo,r.dom.ci,r.dom.co,r.nest⟩
  obtain ⟨_,zero,_,_,shape,det⟩ := v.physical_result mark irr reg ran
    (subset_closure.trans (inside.trans interior_subset))
    (fun x m => thin x (subset_closure (inc m))) r.pi r.po hp pl r.ji r.jo
    (fun _ => (cf.of_le (by norm_num)).contDiffAt) c resp motion pos
  exact ⟨j,v,d,rfl,sh,model,real,sh.result zero shape det,zero,shape,det⟩

end TraceAudit

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
