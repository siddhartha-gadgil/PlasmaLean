/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularStackAnalytic
public import PlasmaLean.Design.CircularStackFace
public import PlasmaLean.Design.CircularStackBoundary
public import PlasmaLean.Design.CircularStackPatch

/-! # One-sided Cauchy uniqueness on the outer face of an annulus -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.CoilControl
open Set Filter Topology Fields MeasureTheory Real
open scoped ContDiff Interval

open Vacuum

/-- The open set U reaches across the outer face but excludes the inner face.
Only the restriction to Ω is required to be vacuum. -/
structure AnnularVariation (Ω U : Set Space) (S : AnglePoint → Space)
    (B : Space → Space) : Prop where
  sub : Ω ⊆ U
  op : IsOpen U
  conn : IsPreconnected U
  face : U ∩ frontier Ω = range S
  ds : Differentiable ℝ S
  imm : ∀ p, Function.Injective (fderiv ℝ S p)
  sm : ContDiffOn ℝ 2 B U
  vac : VacuumField Ω B
  boundary : ContinuousOn B (closure Ω)

namespace AnnularVariation
variable {Ω U : Set Space} {B : Space → Space} {S : AnglePoint → Space}
  (a : AnnularVariation Ω U S B)

include a

theorem flat_two (z : ∀ p, B (S p) = 0) :
    ∀ x ∈ U ∩ frontier Ω, B x = 0 ∧ fderiv ℝ B x = 0 ∧ fderiv ℝ (fderiv ℝ B) x = 0 := by
  have mem (p) : S p ∈ U ∩ closure Ω := by
    have h : S p ∈ U ∩ frontier Ω := a.face.symm ▸ mem_range_self p
    exact ⟨h.1,frontier_subset_closure h.2⟩
  have db (p) := a.sm.contDiffAt (a.op.mem_nhds (mem p).1)
  have d (p) : fderiv ℝ B (S p) = 0 :=
    rank_at_face a.ds a.imm z p ((db p).differentiableAt (by norm_num))
      (boundary_equations a.sub a.op a.sm a.vac _ (mem p))
  rw [a.face]
  rintro _ ⟨p,rfl⟩
  refine ⟨z p,d p,?_⟩
  have fd := ((db p).fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  apply ContinuousLinearMap.ext
  intro u
  apply ContinuousLinearMap.ext
  intro v
  let ev := ContinuousLinearMap.apply ℝ Space v
  have der : HasFDerivAt (directional B v) (ev.comp (fderiv ℝ (fderiv ℝ B) (S p))) (S p) :=
    ev.hasFDerivAt.comp _ fd.hasFDerivAt
  have dv := rank_at_face a.ds a.imm (B := directional B v) (fun q => by simp [directional,d])
    p der.differentiableAt (boundary_direction a.sub a.op a.sm a.vac v _ (mem p))
  rw [der.fderiv] at dv
  exact DFunLike.congr_fun dv u

theorem unique (z : ∀ p, B (S p) = 0) : ∀ x ∈ closure Ω, B x = 0 := by
  obtain ⟨sm,d⟩ := patch_smooth a.op a.sm (a.flat_two z)
  have v : VacuumField U (Ω.indicator B) := by
    refine ⟨a.op,sm,?_,?_⟩
    · intro x hx
      rw [fieldDiv,d x hx]
      by_cases h : x ∈ Ω
      · rw [indicator_of_mem h]; exact a.vac.div_eq_zero _ h
      · simp [h,divOp]
    · intro x hx
      rw [fieldCurl,d x hx]
      by_cases h : x ∈ Ω
      · rw [indicator_of_mem h]; exact a.vac.curl_eq_zero _ h
      · rw [indicator_of_notMem h,Sanity.curlOp_eq_curl]
        exact map_zero curlCLM
  have mem (p) : S p ∈ U := (show S p ∈ U ∩ frontier Ω by rw [a.face]; exact mem_range_self p).1
  have zero := vacuum_unique a.conn a.ds a.imm mem (vacuum_analytic v) v
    (fun p => by simp [indicator,z])
  have eq : EqOn B (fun _ => 0) Ω := fun x hx =>
    (indicator_of_mem hx B).symm.trans (zero (a.sub hx))
  intro x hx
  have := mem_closure_iff_nhdsWithin_neBot.mp hx
  have t : Tendsto B (𝓝[Ω] x) (𝓝 (B x)) :=
    (a.boundary x hx).mono subset_closure
  exact tendsto_nhds_unique t (tendsto_const_nhds.congr'
    (eventually_mem_nhdsWithin.mono fun _ h => (eq h).symm))

end AnnularVariation

end PlasmaLean.Circular.CoilControl
