/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingChartPressure
public import PlasmaLean.Design.CircularMeridianPeriods

/-! # Removing circulation directly on the enclosing surface -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist.CurvedFace

variable (i : CurvedFace)

open CoilControl
open scoped RealInnerProductSpace

open PhaseData

open SmoothBoundary

open CoilControl

theorem trace_split {Ω : Set Space} {B : Space → Space}
    (vac : VacuumField Ω B) (mem : ∀ p, i.toTestFace.map p ∈ Ω)
    (zero : poloidalPeriod B i.R i.z 0 = 0) :
    ∃ f : Space → ℝ, ContDiff ℝ 2 f ∧ ∀ p, torusForm B i.R i.z p =
      fderiv ℝ (f ∘ i.toTestFace.map) p +
        (toroidalPeriod B i.R i.z 0 / (2*π)) • ContinuousLinearMap.snd ℝ ℝ ℝ := by
  obtain ⟨g,pg,qg,dg⟩ := i.periodic_c2.exists_periodic_potential_of_curl_eq_zero vac.isOpen
    (vac.contDiffOn.of_le (by norm_num)) vac.curl_eq_zero mem 0 0
  simp only [zero,zero_div,zero_smul,sub_zero] at dg
  have cb : ContDiff ℝ 1 (B ∘ i.toTestFace.map) :=
    contDiff_iff_contDiffAt.mpr fun p => (vac.analyticOnNhd _ (mem p)).contDiffAt.comp p
      (i.ak p trivial).contDiffAt
  have cf : ContDiff ℝ 1 (torusForm B i.R i.z) :=
    ((innerSL ℝ (E := Space)).contDiff.comp cb).clm_comp
      ((i.periodic_c2.contDiff_torusMap).fderiv_right (by norm_num))
  have cg : ContDiff ℝ 2 g := by
    rw [show (2 : WithTop ℕ∞) = 1+1 by norm_num,contDiff_succ_iff_fderiv]
    refine ⟨fun p => (dg p).differentiableAt,?_,?_⟩
    · simp
    · rw [show fderiv ℝ g = _ from funext fun p => (dg p).fderiv]
      exact cf.sub contDiff_const
  have de : i.Descends g := i.descends (fun x y => by simpa using pg (x,y))
    (fun x y => by simpa using qg (x,y))
  obtain ⟨f,reg,val⟩ := i.face_extension cg de
  refine ⟨f,reg,fun p => ?_⟩
  rw [show f ∘ i.toTestFace.map = g from funext val,(dg p).fderiv,sub_add_cancel]

theorem subtract_trace {Ω : Set Space} {B : Space → Space}
    (vac : VacuumField Ω B) (mem : ∀ p, i.toTestFace.map p ∈ Ω)
    (thin : Thin i.R i.z) (zero : poloidalPeriod B i.R i.z 0 = 0)
    {μ : ℝ} (pm : 0 < μ) :
    let I := toroidalPeriod B i.R i.z 0 / axisPeriod (linkField μ 1)
    ∃ f : Space → ℝ, ContDiff ℝ 2 f ∧ ∀ p, torusForm (B - linkField μ I) i.R i.z p =
      fderiv ℝ (f ∘ i.toTestFace.map) p := by
  intro I
  obtain ⟨f,cf,df⟩ := i.trace_split vac mem zero
  obtain ⟨mer,lon⟩ := link_periods i.periodic_c2 thin μ I 0 0
  obtain ⟨g,cg,dg⟩ := i.trace_split (B := linkField μ I) (link_vacuum μ I) (fun p => link_off (thin p)) mer
  have period := lon.trans (link_scaled pm _)
  refine ⟨f-g,cf.sub cg,fun p => ?_⟩
  have de : torusForm (B - linkField μ I) i.R i.z p =
      torusForm B i.R i.z p - torusForm (linkField μ I) i.R i.z p := by
    apply ContinuousLinearMap.ext
    intro v
    simp [torusForm]
  rw [de,df,dg,period,add_sub_add_right_eq_sub]
  exact (fderiv_sub ((cf.differentiable (by norm_num) _).comp p
    (i.ak p trivial).differentiableAt) ((cg.differentiable (by norm_num) _).comp p
    (i.ak p trivial).differentiableAt)).symm

end Persist.CurvedFace
end PlasmaLean.Circular.Construction.Flow
