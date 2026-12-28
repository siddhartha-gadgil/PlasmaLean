/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialConductionSI

/-! # Positive cylindrical clearance from the immersion of the torus -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Bath.Burn Bath.Burn.Rel Rel.Mild CoilControl
open Rel.Kernel.Local.Reaction (Parameters)
open Rel.Transfer (Sensors)
open Fields MeasureTheory Set Filter Topology Metric Flight Flight.Species
open Pulse Cuts PhaseData
open Burn.Operating hiding I Layer SpatialLedger SpatialErrors

variable {K : Set Space} {l : ℝ} {j : Jet K 0} {A₀ B₀ D₀ E₀ : AnglePoint → Space}
    {a : Rel.Kernel.Preparation} {c ε : ℝ} {H : Space → Space}
    {v : TraceVacuum l j A₀ B₀ D₀ E₀} {x : Rel.Kernel.Zone a c 1} {y : Rel.Kernel.Zone a c 0.9}

open Bath.Burn.Retain PlasmaLean.Contract

open Spatial Stress Forms
open scoped RealInnerProductSpace

open Vacuum CoilControl.SmoothBoundary Real
open scoped ContDiff Interval
open MeteredRun
open Fields.QSRank MaxwellGroup Discrepancy.Rays.Maxwell.Actual
namespace Conduction


private theorem rises {R Z : ℝ → ℝ → ℝ} (e : EmbeddedTorus R Z)
    (q : AnglePoint) (hq : R q.1 q.2 = 0) :
    ∃ p : AnglePoint, R p.1 p.2 = 0 ∧ Z q.1 q.2 < Z p.1 p.2 := by
  let a := fun p : AnglePoint => R p.1 p.2
  let b := fun p : AnglePoint => Z p.1 p.2
  let Y := fun p : AnglePoint => cylPoint 1 p.2 0
  let T := fun p : AnglePoint => (a p,b p)
  let k := coordVec 2
  have ca : ContDiff ℝ 2 a := e.contDiff_R
  have cb : ContDiff ℝ 2 b := e.contDiff_z
  have cy : ContDiff ℝ 2 Y := by
    refine (contDiff_piLp 2).2 fun i => ?_
    fin_cases i <;> simp [Y,cylPoint] <;> fun_prop
  have form : torusMap R Z = a • Y + b • (fun _ => k) := by
    ext p i
    fin_cases i <;> simp [Forms.torusMap,a,b,Y,k,cylPoint,coordVec]
  have da := (ca.differentiable (by norm_num) q).hasFDerivAt
  have db := (cb.differentiable (by norm_num) q).hasFDerivAt
  have dy := (cy.differentiable (by norm_num) q).hasFDerivAt
  have dt := da.prodMk db
  have f := (da.smul dy).add (db.smul (hasFDerivAt_const k q))
  have zero : a q = 0 := hq
  have inj : Function.Injective (fderiv ℝ T q) := by
    intro u v h
    apply e.immersion q
    rw [form,f.fderiv,zero,zero_smul,zero_add,smul_zero,zero_add]
    rw [show fderiv ℝ T q = _ from dt.fderiv] at h
    have x : fderiv ℝ a q u = fderiv ℝ a q v := congrArg Prod.fst h
    have y : fderiv ℝ b q u = fderiv ℝ b q v := congrArg Prod.snd h
    simp [x,y]
  have ct : ContDiff ℝ 2 T := ca.prodMk cb
  have st := ct.contDiffAt.hasStrictFDerivAt
    (ct.differentiable (by norm_num) q).hasFDerivAt (by norm_num)
  have onto := (LinearMap.injective_iff_surjective
    (f := (fderiv ℝ T q).toLinearMap)).mp inj
  have nb : range T ∈ 𝓝 (T q) := by
    rw [← st.map_nhds_eq_of_surj (LinearMap.range_eq_top.mpr onto)]
    exact Filter.range_mem_map
  have ct' : Continuous (fun s : ℝ => ((0 : ℝ),s)) := continuous_const.prodMk continuous_id
  have n : ∀ᶠ s in 𝓝[>] (b q), ((0 : ℝ),s) ∈ range T := by
    apply (ct'.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).eventually
    rw [show T q = (0,b q) by simp [T,zero] ] at nb
    exact nb
  obtain ⟨s,⟨p,hp⟩,hs⟩ := (n.and (eventually_mem_nhdsWithin (a := b q) (s := Ioi _))).exists
  exact ⟨p,congrArg Prod.fst hp,show b q < b p from
    lt_of_lt_of_eq hs (congrArg Prod.snd hp).symm⟩

/-- The cylindrical coordinate radius cannot vanish on any immersed
doubly periodic torus of this form. At a hypothetical highest axial point
the radius-height map has full rank, giving a higher axial point. -/
theorem surface_axial {R Z : ℝ → ℝ → ℝ} (e : EmbeddedTorus R Z)
    (q : AnglePoint) : R q.1 q.2 ≠ 0 := by
  intro h
  let S := range (torusMap R Z) ∩ {x | x 0 ^ 2 + x 1 ^ 2 = 0}
  have c : IsCompact S :=
    e.periodicTorus.isCompact_range_torusMap.inter_right (isClosed_eq
      (by fun_prop) continuous_const)
  have ne : S.Nonempty := ⟨_,mem_range_self q,by
    change _ + _ = (0:ℝ)
    rw [torusMap_axis_dist,h]; norm_num⟩
  obtain ⟨_,⟨⟨p,rfl⟩,hz⟩,max⟩ := c.exists_isMaxOn ne
    (f := fun x : Space => x 2) (by fun_prop)
  change _ + _ = (0:ℝ) at hz
  rw [torusMap_axis_dist] at hz
  obtain ⟨u,hu,gt⟩ := rises e p (sq_eq_zero_iff.mp hz)
  have m : torusMap R Z u ∈ S := ⟨mem_range_self _,by
    change _ + _ = (0:ℝ)
    rw [torusMap_axis_dist,hu]; norm_num⟩
  exact gt.not_ge (max m)

/-- The compact body cannot touch the cylindrical axis either. -/
theorem body_axial (v : TraceVacuum l j A₀ B₀ D₀ E₀) {z : Space}
    (hz : z ∈ closure (core v.S v.w)) : 0 < z 0 ^ 2 + z 1 ^ 2 := by
  let S := closure (core v.S v.w) ∩ {x | x 0 ^ 2 + x 1 ^ 2 = 0}
  by_contra! h
  have ne : S.Nonempty := ⟨z,hz,h.antisymm (by positivity)⟩
  have c : IsCompact S := v.dom.co.inter_right (isClosed_eq (by fun_prop) continuous_const)
  obtain ⟨p,⟨hp,h₀⟩,max⟩ := c.exists_isMaxOn ne
    (f := fun x : Space => x 2) (by fun_prop)
  change p 0 ^ 2 + p 1 ^ 2 = 0 at h₀
  have hi : p ∈ core v.S v.w := by
    by_contra g
    have bd : p ∈ frontier (core v.S v.w) := ⟨hp,fun h => g (interior_subset h)⟩
    obtain ⟨q,eq⟩ := component_frontier
      v.dom.outer.periodicTorus.isCompact_range_torusMap.isClosed _ bd
    rw [← eq,torusMap_axis_dist] at h₀
    exact surface_axial v.dom.outer q (sq_eq_zero_iff.mp h₀)
  have a : Continuous (fun t : ℝ => p + t • coordVec 2) := by fun_prop
  have n : ∀ᶠ t in 𝓝[>] (0:ℝ), p + t • coordVec 2 ∈ core v.S v.w := by
    apply (a.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).eventually
    exact v.dom.oo.mem_nhds (by simpa using hi)
  obtain ⟨t,ht,pt⟩ := (n.and (eventually_mem_nhdsWithin (a := (0:ℝ)) (s := Ioi _))).exists
  have m : p + t • coordVec 2 ∈ S :=
    ⟨subset_closure ht,by simpa [coordVec] using h₀⟩
  have u := max m
  simp [coordVec] at u
  exact (show 0 < t from pt).not_ge u

end Conduction
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
