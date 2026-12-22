/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingAnnular

/-! # Closure and extension domain for an annular variation -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist.CurvedFace

open PhaseData


variable (j i : CurvedFace)

theorem annulus_inner (oj : j.Outward (core j.R j.z))
    (nest : closure (core j.R j.z) ⊆ core i.R i.z) :
    range j.toTestFace.map ⊆ closure (j.annulus i) := by
  have sub : range j.toTestFace.map ⊆ core i.R i.z := by
    rw [j.closure_core_eq oj] at nest
    exact subset_union_right.trans nest
  have io := i.emb.periodicTorus.isCompact_range_torusMap.isClosed.isOpen_compl.pathComponentIn
    (circle 0)
  obtain ⟨a,pa,ray⟩ := oj
  obtain ⟨b,pb,small⟩ := j.small_strip io sub
  rintro _ ⟨q,rfl⟩
  have cont : Continuous (fun r : ℝ => j.tube (r,q)) :=
    (j.tube_analytic j.normal_analytic).continuous.comp (continuous_id.prodMk continuous_const)
  have lim : Tendsto (fun r : ℝ => j.tube (r,q)) (𝓝[>] 0) (𝓝 (j.toTestFace.map q)) := by
    simpa [tube,CurvedFace.ray] using (cont.tendsto 0).mono_left
      (nhdsWithin_le_nhds (s := Ioi 0))
  apply mem_closure_of_tendsto lim
  filter_upwards [self_mem_nhdsWithin, (eventually_lt_nhds pa).filter_mono nhdsWithin_le_nhds,
    (eventually_lt_nhds pb).filter_mono nhdsWithin_le_nhds] with r hr ra rb
  exact ⟨small r (by rw [abs_of_pos (show 0 < r from hr)]; exact rb.le) q,
    (ray r ⟨hr,ra⟩ q).2⟩

theorem closure_annulus (oj : j.Outward (core j.R j.z))
    (nest : closure (core j.R j.z) ⊆ core i.R i.z) :
    closure (j.annulus i) = closure (core i.R i.z) \ core j.R j.z := by
  have jo := j.emb.periodicTorus.isCompact_range_torusMap.isClosed.isOpen_compl.pathComponentIn
    (circle 0)
  apply Subset.antisymm
  · exact closure_minimal (fun _ hx => ⟨subset_closure hx.1,fun h => hx.2 (subset_closure h)⟩)
      (isClosed_closure.sdiff jo)
  rintro x ⟨hi,hj⟩
  by_cases h : x ∈ closure (core j.R j.z)
  · rw [j.closure_core_eq oj] at h
    exact j.annulus_inner i oj nest (h.resolve_left hj)
  exact closure_sdiff ⟨hi,by rwa [closure_closure]⟩

theorem annular_geometry (oj : j.Outward (core j.R j.z)) (oi : i.Outward (core i.R i.z))
    (nest : closure (core j.R j.z) ⊆ core i.R i.z)
    {V : Set Space} (op : IsOpen V) (sub : j.annulus i ⊆ V)
    (inc : range i.toTestFace.map ⊆ V) :
    ∃ U ⊆ V, IsOpen U ∧ IsPreconnected U ∧ j.annulus i ⊆ U ∧
      U ∩ frontier (j.annulus i) = range i.toTestFace.map := by
  let W := V \ closure (core j.R j.z)
  have ow : IsOpen W := op.sdiff isClosed_closure
  have sw : j.annulus i ⊆ W := fun _ hx => ⟨sub hx,hx.2⟩
  have off : Disjoint (range i.toTestFace.map) (closure (core j.R j.z)) :=
    Disjoint.mono_right nest i.core_off.symm
  have iw : range i.toTestFace.map ⊆ W :=
    fun _ hx => ⟨inc hx,disjoint_left.mp off hx⟩
  have cl : range i.toTestFace.map ⊆ closure (j.annulus i) := by
    rw [j.closure_annulus i oj nest,i.closure_core_eq oi]
    exact fun _ hx => ⟨Or.inr hx,fun m => disjoint_left.mp off hx (subset_closure m)⟩
  have conn := (j.annulus_connected i oj nest).subset_closure
    (subset_union_left (t := range i.toTestFace.map)) (union_subset subset_closure cl)
  let U := connectedComponentIn W (i.toTestFace.map 0)
  have h : j.annulus i ∪ range i.toTestFace.map ⊆ U :=
    conn.subset_connectedComponentIn (Or.inr (mem_range_self 0)) (union_subset sw iw)
  have cut : U ⊆ W := connectedComponentIn_subset _ _
  refine ⟨U,fun _ hx => (cut hx).1,ow.connectedComponentIn,isPreconnected_connectedComponentIn,
    subset_union_left.trans h,?_⟩
  rw [(j.annulus_open i).frontier_eq]
  apply Subset.antisymm
  · rintro x ⟨hx,hc,hn⟩
    have m := closure_mono (show j.annulus i ⊆ core i.R i.z from sdiff_subset) hc
    rw [i.closure_core_eq oi] at m
    exact m.resolve_left (fun f => hn ⟨f,(cut hx).2⟩)
  exact fun _ hx => ⟨h (Or.inr hx),cl hx,fun m => disjoint_left.mp i.core_off m.1 hx⟩

end Persist.CurvedFace
end PlasmaLean.Circular.Construction.Flow
