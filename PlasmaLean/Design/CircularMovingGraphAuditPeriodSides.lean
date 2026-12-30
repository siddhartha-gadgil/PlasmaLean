/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphAuditPeriodLoop
public import PlasmaLean.Design.CircularWallReadablePeriod

/-! # Approaching the two shell boundaries from their common interior -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Set Metric Harmonic Axis Fields CoilControl PhaseData SmoothBoundary
open Filter Topology MeasureTheory
open scoped RealInnerProductSpace Classical Topology

open PlasmaLean.Circular.Construction.Flow.Persist
open Stress Fields.QSRank SmoothBoundary Forms Control Newtonian
open InnerProductSpace Module Frequency CurvedFace
open scoped ContDiff Convolution
namespace PeriodAudit

theorem includes (i : CurvedFace) {U : Set Space} (op : IsOpen U)
    (inc : range i.toTestFace.map ⊆ U) :
    ∀ᶠ r in 𝓝 (0:ℝ), ∀ q, i.tube (r,q) ∈ U := by
  have cp : IsCompact angularCell := isCompact_Icc.prod isCompact_Icc
  have sub : ({0} : Set ℝ) ×ˢ angularCell ⊆ i.tube ⁻¹' U := by
    rintro ⟨r,q⟩ ⟨hr,_⟩
    change r = 0 at hr
    subst r
    change i.tube (0,q) ∈ U
    simpa [CurvedFace.tube,CurvedFace.ray] using inc (mem_range_self q)
  obtain ⟨u,v,ou,_,hu,hv,h⟩ := generalized_tube_lemma isCompact_singleton cp
    (op.preimage (i.tube_analytic i.normal_analytic).continuous) sub
  filter_upwards [ou.mem_nhds (hu (mem_singleton _))] with r hr q
  obtain ⟨p,hp,e⟩ := i.tube_cell r q
  rw [← e]
  exact h (show (r,p) ∈ u ×ˢ v from ⟨hr,hv hp⟩)

def Approach (i : CurvedFace) (U : Set Space) : Prop :=
   ∃ L : Filter ℝ, L.NeBot ∧ L ≤ 𝓝 0 ∧
     ∀ᶠ t in L, ∀ q, i.tube (t,q) ∈ interior U

theorem shell_sides (i o : CurvedFace) (oi : i.Outward (core i.R i.z))
    (oo : o.Outward (core o.R o.z)) (nest : closure (core i.R i.z) ⊆ core o.R o.z) :
    let U := core o.R o.z \ core i.R i.z
    Approach i U ∧ Approach o U := by
  intro U
  have op : IsOpen (core o.R o.z) :=
    o.emb.periodicTorus.isCompact_range_torusMap.isClosed.isOpen_compl.pathComponentIn _
  have sub : core o.R o.z ∩ (closure (core i.R i.z))ᶜ ⊆ interior U :=
    interior_maximal (fun _ h => ⟨h.1,fun j => h.2 (subset_closure j)⟩)
      (op.inter isClosed_closure.isOpen_compl)
  have inn : range i.toTestFace.map ⊆ core o.R o.z := by
    apply Subset.trans _ nest
    rw [i.closure_core_eq oi]
    exact subset_union_right
  have ong : range o.toTestFace.map ⊆ (closure (core i.R i.z))ᶜ :=
    fun _ h m => pathComponentIn_subset (nest m) h
  obtain ⟨r,pr,hr⟩ := oi
  obtain ⟨s,ps,hs⟩ := oo
  constructor
  · refine ⟨𝓝[>] 0,inferInstance,nhdsWithin_le_nhds,?_⟩
    filter_upwards [Ioo_mem_nhdsGT pr,(includes i op inn).filter_mono nhdsWithin_le_nhds]
      with t ht m q
    exact sub ⟨m q,(hr t ht q).2⟩
  · refine ⟨𝓝[<] 0,inferInstance,nhdsWithin_le_nhds,?_⟩
    filter_upwards [Ioo_mem_nhdsLT (neg_lt_zero.mpr ps),
      (includes o isClosed_closure.isOpen_compl ong).filter_mono nhdsWithin_le_nhds]
      with t ht m q
    apply sub
    have e := (hs (-t) ⟨neg_pos.mpr ht.2,neg_lt.mp ht.1⟩ q).1
    rw [neg_neg] at e
    exact ⟨e,m q⟩

end PeriodAudit

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
