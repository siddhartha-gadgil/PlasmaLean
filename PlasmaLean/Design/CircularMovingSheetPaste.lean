/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingSheetSplit
public import PlasmaLean.Design.CircularStackLongitude

/-! # The exterior field of the plasma sheet extends through the plasma face -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist.CurvedFace
open CoilControl SmoothBoundary PhaseData
open scoped RealInnerProductSpace

variable (i : CurvedFace)

open Newtonian

open Metric

open scoped Classical

theorem paste_vacuum {U V : Set Space} {A B : Space → Space}
    (a : VacuumField U A) (b : VacuumField V B) (eq : EqOn A B (U ∩ V)) :
    ∃ F, VacuumField (U ∪ V) F ∧ EqOn F A U ∧ EqOn F B V := by
  let F := U.piecewise A B
  have ea : EqOn F A U := fun _ hx => piecewise_eq_of_mem _ _ _ hx
  have eb : EqOn F B V := by
    intro x hx
    by_cases h : x ∈ U
    · exact (ea h).trans (eq ⟨h,hx⟩)
    exact piecewise_eq_of_notMem _ _ _ h
  have loc {W : Set Space} {G : Space → Space} (v : VacuumField W G) (e : EqOn F G W)
      {x} (hx : x ∈ W) : ContDiffAt ℝ 2 F x ∧ fieldDiv F x = 0 ∧ fieldCurl F x = 0 := by
    have ev : F =ᶠ[𝓝 x] G := Filter.mem_of_superset (v.isOpen.mem_nhds hx) e
    refine ⟨(v.contDiffOn.contDiffAt (v.isOpen.mem_nhds hx)).congr_of_eventuallyEq ev,?_⟩
    rw [fieldDiv,fieldCurl,ev.fderiv_eq]
    exact ⟨v.div_eq_zero x hx,v.curl_eq_zero x hx⟩
  have both (x) (hx : x ∈ U ∪ V) := Or.elim hx (loc a ea) (loc b eb)
  exact ⟨F,⟨a.isOpen.union b.isOpen,fun x h => (both x h).1.contDiffWithinAt,
    fun x h => (both x h).2.1,fun x h => (both x h).2.2⟩,ea,eb⟩

theorem residual_period {B H F : Space → Space} {U V : Set Space}
    (vb : VacuumField U B) (vh : VacuumField V H)
    (sb : range i.toTestFace.map ⊆ U) (sh : range i.toTestFace.map ⊆ V)
    (ec : EqOn F (B-H) (range i.toTestFace.map))
    (pb : poloidalPeriod B i.R i.z 0 = 0) (ph : poloidalPeriod H i.R i.z 0 = 0) :
    poloidalPeriod F i.R i.z 0 = 0 := by
  have int {G : Space → Space} {W : Set Space} (v : VacuumField W G)
      (s : range i.toTestFace.map ⊆ W) :
      IntervalIntegrable (fun t => torusForm G i.R i.z (t,0) (1,0)) volume 0 (2*π) :=
    (((i.periodic_c2.continuous_torusForm (B := G)
      (fun q => v.contDiffOn.continuousOn.continuousAt
        (v.isOpen.mem_nhds (s (mem_range_self q))))).clm_apply
        (continuous_const (y := ((1,0) : ℝ × ℝ)))).comp
          (continuous_id.prodMk continuous_const)).intervalIntegrable _ _
  suffices poloidalPeriod F i.R i.z 0 = poloidalPeriod B i.R i.z 0 - poloidalPeriod H i.R i.z 0 by simp [this,pb,ph]
  unfold poloidalPeriod
  rw [← intervalIntegral.integral_sub (int vb sb) (int vh sh)]
  apply intervalIntegral.integral_congr
  intro t _
  let v := fderiv ℝ i.toTestFace.map (t,0) (1,0)
  change ⟪F (i.toTestFace.map (t,0)), v⟫ =
    ⟪B (i.toTestFace.map (t,0)), v⟫ - ⟪H (i.toTestFace.map (t,0)), v⟫
  rw [ec (mem_range_self _),Pi.sub_apply,inner_sub_left]

end Persist.CurvedFace
end PlasmaLean.Circular.Construction.Flow
