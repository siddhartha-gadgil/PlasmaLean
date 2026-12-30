/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEndpointCells

/-! # A deformation taking every positive slice strictly inward -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist.GraphMetric
open Metric PhaseData CoilControl CoilControl.SmoothBoundary
open Fields.QSRank
open scoped RealInnerProductSpace ContDiff
open CurvedFace Frequency
namespace WallPath.Nonlinear

namespace Audit
open FiniteLift WallVacuum

open Endpoint

variable {D : Set Space} {V : Space → Space}

/-- The whole closure is mapped into the interior at each positive time,
which permits tests by forms closed only in the interior. -/
def Inwards (D : Set Space) : Prop :=
  ∃ R : ℝ × Space → Space, ContDiff ℝ 2 R ∧
    (∀ x, R (0,x) = x) ∧ ∀ t ∈ Ioc (0:ℝ) 1, ∀ x ∈ closure D, R (t,x) ∈ interior D

theorem inwards (a : Advances D V) (c : ContDiff ℝ 2 V)
    (cp : IsCompact (closure D)) : Inwards D := by
  let E := {p : ℝ × Space | p.2 ∈ closure D →
    0 < p.1 → p.2 + p.1 • V p.2 ∈ interior D}
  have h : ({0} : Set ℝ) ×ˢ closure D ⊆ interior E := by
    rintro ⟨t,x⟩ ⟨(ht : t = 0),hx⟩
    subst t
    exact mem_interior_iff_mem_nhds.mpr (a x hx)
  obtain ⟨U,A,op,_,zero,sub,ok⟩ := generalized_tube_lemma isCompact_singleton cp
    isOpen_interior h
  obtain ⟨r,pr,hr⟩ := Metric.mem_nhds_iff.mp (op.mem_nhds (zero (mem_singleton 0)))
  have push (t : ℝ) (ht : t ∈ Ioc (0:ℝ) 1) (x : Space) (hx : x ∈ closure D) :
      x + ((r/2)*t) • V x ∈ interior D := by
    have p : 0 < r/2*t := mul_pos (half_pos pr) ht.1
    have k : r/2*t ∈ U := by
      apply hr
      rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_pos p]
      exact (mul_le_of_le_one_right (half_pos pr).le ht.2).trans_lt (half_lt_self pr)
    have m : ((r/2)*t,x) ∈ E := interior_subset (ok (mem_prod.mpr ⟨k,sub hx⟩))
    exact m hx p
  refine ⟨fun p => p.2 + ((r/2)*p.1) • V p.2,
    contDiff_snd.add ((contDiff_const.mul contDiff_fst).smul (c.comp contDiff_snd)),
    fun x => by simp,push⟩

theorem Inwards.openPart (a : Inwards D) : Inwards (interior D) := by
  obtain ⟨R,c,z,m⟩ := a
  refine ⟨R,c,z,?_⟩
  rw [interior_interior]
  exact fun t ht x hx => m t ht x (closure_mono interior_subset hx)

theorem Inwards.move {Ψ : Space ≃ₜ Space} (a : Inwards D) (reg : RegularMove Ψ) :
    Inwards (Ψ '' D) := by
  obtain ⟨R,c,z,m⟩ := a
  have b : ContDiff ℝ 2 Ψ.symm := reg.backward.of_le (by norm_num)
  have f : ContDiff ℝ 2 Ψ := reg.smooth.of_le (by norm_num)
  refine ⟨fun p => Ψ (R (p.1,Ψ.symm p.2)),
    f.comp (c.comp (contDiff_fst.prodMk (b.comp contDiff_snd))),fun x => by simp [z],?_⟩
  rw [← Ψ.image_closure,← Ψ.image_interior]
  rintro t ht _ ⟨x,hx,rfl⟩
  simp only [Ψ.symm_apply_apply]
  exact mem_image_of_mem _ (m t ht x hx)

theorem inner_inwards (i : CurvedFace) (oi : i.Outward (core i.R i.z))
    (cp : IsCompact (closure (core i.R i.z))) : Inwards (core i.R i.z) := by
  obtain ⟨X,c,x,_⟩ := carrier i (-1) isClosed_empty (by simp)
  exact inwards (x.inside c.continuous oi) c cp

theorem middle_inwards (i o : CurvedFace) (oi : i.Outward (core i.R i.z))
    (oo : o.Outward (core o.R o.z)) (nest : closure (core i.R i.z) ⊆ core o.R o.z)
    (cp : IsCompact (closure (core o.R o.z))) :
    Inwards (core o.R o.z \ core i.R i.z) := by
  have dis : Disjoint (range i.toTestFace.map) (range o.toTestFace.map) := by
    have k : range i.toTestFace.map ⊆ closure (core i.R i.z) := by
      rw [i.closure_core_eq oi]
      exact subset_union_right
    exact disjoint_left.mpr fun _ hx => pathComponentIn_subset (nest (k hx))
  obtain ⟨X,cx,xi,xo⟩ := carrier i 1 o.emb.periodicTorus.isCompact_range_torusMap.isClosed
    dis.symm
  obtain ⟨Y,cy,yo,yi⟩ := carrier o (-1) i.emb.periodicTorus.isCompact_range_torusMap.isClosed
    dis
  have hi : Carries i (X+Y) 1 := by simpa using xi.add (zero_carrier yi)
  have ho : Carries o (X+Y) (-1) := by simpa using (zero_carrier xo).add yo
  have c := cx.add cy
  exact inwards ((ho.inside c.continuous oo).inter (hi.outside c.continuous oi)) c
    (cp.of_isClosed_subset isClosed_closure (closure_mono sdiff_subset))

end Audit
end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
