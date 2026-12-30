/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphAuditNormalFamily
public import PlasmaLean.Design.CircularMovingGraphTransportGradient
public import PlasmaLean.Design.CircularMovingGraphExteriorHarmonic

/-! # The single-valued correction on each of the two plasma regions -/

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
open Stress Fields.QSRank
open scoped Classical

variable {i o : CurvedFace} {U V K L : Set Space} {F G H : Space → Space}
    {D : SurfacePair →ₗ[ℝ] (Space → Space)}
variable {Φ : Space ≃ₜ Space} {Ω : Set Space} {μ : ℝ}

def Neumann (U : Set Space) (F P : Space → Space) :=
  (∃ w : gradientSpace U, w.val =ᵐ[volume.restrict U] P - F) ∧
    VacuumField (interior U) (P - F) ∧
    ∃ u : Space → ℝ, ∀ x ∈ interior U, HasFDerivAt u (innerSL ℝ (P x - F x)) x

theorem Deformation.inside (lift : Deformation i o K L D) (op : IsOpen Ω)
    (sub : closure U ⊆ Ω) :
    ∀ᶠ x in 𝓝 (0 : SurfacePair), ∀ Φ : Space ≃ₜ Space, (∀ y, Φ y = y + D x y) → Φ '' U ⊆ Ω := by
  let a (p : SurfacePair × Space) := p.2 + D p.1 p.2
  have ca : Continuous a := continuous_snd.add lift.reg.continuous
  have m : ({0} : Set SurfacePair) ×ˢ (closure U ∩ L) ⊆ a ⁻¹' Ω := by
    rintro ⟨t,y⟩ ⟨rfl : t = 0,hy⟩
    simpa [a] using sub hy.1
  obtain ⟨V,T,v,_,m',n,s⟩ := generalized_tube_lemma isCompact_singleton
    (lift.compact.inter_left isClosed_closure) (op.preimage ca) m
  filter_upwards [v.mem_nhds (m' (mem_singleton _))] with t ht Φ e
  rintro _ ⟨y,hy,rfl⟩
  rw [e]
  by_cases l : y ∈ L
  · exact s (show (t,y) ∈ V ×ˢ T from ⟨ht,n ⟨subset_closure hy,l⟩⟩)
  rw [lift.fix _ _ l,add_zero]
  exact sub (subset_closure hy)

theorem Deformation.neumann (lift : Deformation i o K L D)
    (m : MeasurableSet U) (vac : VacuumField Ω F) (sub : closure U ⊆ Ω) :
    ∀ᶠ x in 𝓝 (0 : SurfacePair), ∀ Φ : Space ≃ₜ Space, (∀ y, Φ y = y + D x y) → RegularMove Φ →
      ∀ (a : gradientSpace U) (S : Set Space) (P : Space → Space), Φ '' U ⊆ interior S →
        PhysicalRegion (Φ '' U) S (transported Φ (F + a.val)) P → Neumann (Φ '' U) F P := by
  have prim := uniform_transport_primitive D lift.compact lift.reg.continuous lift.fix
    isClosed_closure vac.isOpen (inter_subset_left.trans sub)
  filter_upwards [prim,lift.inside vac.isOpen sub] with x pr incl Φ e h a S P inc hp
  obtain ⟨ζ,c,k,d⟩ := pr Φ e h F vac.contDiffOn vac.curl_eq_zero
  obtain ⟨w,hw⟩ := h.transport_correction m lift.compact (fun y hy => (lift.unchanged e hy).1)
    a c k (B := F) (fun y hy => d y (image_mono subset_closure hy))
  have eq : w.val =ᵐ[volume.restrict (Φ '' U)] P - F := by
    filter_upwards [hw,hp.agrees,ae_restrict_mem (Φ.measurableEmbedding.measurableSet_image' m)]
      with y hy py my
    rw [hy,Pi.sub_apply,py (interior_subset (inc my))]
  have vp := hp.vacuum.mono isOpen_interior
    (subset_inter (Subset.refl _) (interior_subset.trans inc))
  have vf := vp.sub (vac.mono isOpen_interior (interior_subset.trans (incl Φ e)))
  refine ⟨⟨w,eq⟩,vf,?_⟩
  exact gradient_potential isOpen_interior interior_subset vf.contDiffOn.continuousOn
    (v := w) (ae_restrict_of_ae_restrict_of_subset interior_subset eq)

end TraceAudit

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
