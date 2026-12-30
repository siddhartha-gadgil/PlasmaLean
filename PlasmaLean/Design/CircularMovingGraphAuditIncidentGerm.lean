/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphAuditIncidentNormalize

/-! # An incident field with a harmonic exterior response on a two-sided collar -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Set Metric Harmonic Axis Fields CoilControl PhaseData SmoothBoundary
open Filter Topology MeasureTheory
open scoped RealInnerProductSpace Classical Topology

open PlasmaLean.Circular.Construction.Flow.Persist
open Stress Fields.QSRank SmoothBoundary Forms Control Newtonian
open InnerProductSpace Module
open scoped Laplacian
namespace IncidentAudit

structure Germ (i : CurvedFace) (D N : Set Space) (I : Space → Space)
    (a : HarmonicSide (core i.R i.z)ᶜ) : Prop where
  openN : IsOpen N
  surface : range i.toTestFace.map ⊆ N
  inD : N ⊆ D
  vac : VacuumField (core i.R i.z ∪ N) I
  eq : EqOn i.Y (I + a.Y) N
  grad : ∀ x ∈ (core i.R i.z)ᶜ ∪ N, HasFDerivAt a.u (innerSL ℝ (a.Y x)) x
  harmonic : ∃ C, IsCompact C ∧ C ⊆ core i.R i.z ∧ HarmonicOnNhd a.u Cᶜ
  finite : MemLp a.Y 2 volume
  decay : FarAudit.Decay a.u a.Y

theorem decompose (i : CurvedFace) (out : i.Outward (core i.R i.z))
    (cp : IsCompact (closure (core i.R i.z)))
    (po : ∀ a u, 0 < i.R a u)
    (thin : ∀ x ∈ closure (core i.R i.z), infDist x mirrorAxis < 1)
    {D : Set Space} (vac : VacuumField D i.Y) (sub : range i.toTestFace.map ⊆ D)
    (zero : poloidalPeriod i.Y i.R i.z 0 = 0) :
    ∃ N I a, Germ i D N I a := by
  have tan : TangentTrace i.R i.z i.Y := fun q => ⟨i.V q,i.components.2 q⟩
  obtain ⟨V,I,F,m,dV,oV,vi,vf,ef,R,C,dec⟩ := split i out cp vac sub tan
  have mc : range i.toTestFace.map ⊆ closure (core i.R i.z) := by
    rw [i.closure_core_eq out]
    exact subset_union_right
  have ih : closure (core i.R i.z) ⊆ core i.R i.z ∪ V := by
    rw [i.closure_core_eq out]
    exact union_subset_union (Subset.refl _) m
  have ph := core_poloidal i out (FarAudit.axis_inside i out) cp po
    (fun x hx => tube_domain (thin x hx) (le_refl (infDist x mirrorAxis))) vi ih
  have pf := i.residual_period vac vi sub (mc.trans ih) (ef.mono m) zero ph
  have outer : (core i.R i.z)ᶜ ⊆ V ∪ (closure (core i.R i.z))ᶜ := by
    intro x hx
    by_cases h : x ∈ closure (core i.R i.z)
    · exact Or.inl ((ih h).resolve_left hx)
    exact Or.inr h
  obtain ⟨U,ou,su,_,b,eb,mb⟩ := normalized i out cp vf outer po thin pf dec
  let a : HarmonicSide (core i.R i.z)ᶜ :=
    ⟨b.u,b.Y,b.cu,b.cy,b.decay,fun x h => b.grad x (su h),fun x h => b.harm x (su h)⟩
  let N := V ∩ U
  have mn : range i.toTestFace.map ⊆ N :=
    subset_inter m (fun _ hx => su (fun h => pathComponentIn_subset h hx))
  have eq : EqOn i.Y (I + a.Y) N := by
    intro x hx
    change i.Y x = I x + b.Y x
    rw [eb hx.2,ef hx.1,Pi.sub_apply]
    abel
  have cs : Uᶜ ⊆ core i.R i.z := by
    intro x h
    by_contra k
    exact h (su k)
  have op : IsOpen (core i.R i.z) :=
    i.emb.periodicTorus.isCompact_range_torusMap.isClosed.isOpen_compl.pathComponentIn _
  refine ⟨N,I,a,oV.inter ou,mn,inter_subset_left.trans dV,
    vi.mono (op.union (oV.inter ou)) (union_subset_union (Subset.refl _) inter_subset_left),
    eq,?_,⟨Uᶜ,cp.of_isClosed_subset ou.isClosed_compl (cs.trans subset_closure),cs,?_⟩,
    mb,FarAudit.incident i out cp a (mb.restrict _) vi ih (fun q => eq (mn (mem_range_self q)))⟩
  · intro x hx
    have h : x ∈ U := hx.elim (fun h => su h) And.right
    exact ((b.cu.differentiable one_ne_zero x).hasFDerivAt).congr_fderiv
      (ContinuousLinearMap.ext (b.grad x h))
  · rw [compl_compl]
    exact FarAudit.harmonic b ou Subset.rfl

end IncidentAudit

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
