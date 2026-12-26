/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingOutsideGlue
public import PlasmaLean.Design.CircularMovingVacuumPressure

/-! # Vanishing exterior longitude after the meridian is cancelled -/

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



open Metric

theorem exterior_primitive {Ω : Set Space} {B : Space → Space}
    (out : i.Outward (core i.R i.z)) (vac : VacuumField Ω B)
    (sub : (core i.R i.z)ᶜ ⊆ Ω) (off : closure (core i.R i.z) ⊆ (range link)ᶜ)
    (thin : Thin i.R i.z) (zero : poloidalPeriod B i.R i.z 0 = 0) :
    ∃ (U : Set Space) (h : Space → ℝ), IsOpen U ∧ (core i.R i.z)ᶜ ⊆ U ∧ U ⊆ Ω ∧
      ∀ x ∈ U, HasFDerivAt h (innerSL ℝ (B x)) x := by
  have mem (q) : i.toTestFace.map q ∈ Ω :=
    sub (fun m => pathComponentIn_subset m (mem_range_self q))
  obtain ⟨φ,cφ,pull⟩ := i.subtract_trace vac mem thin zero one_pos
  exact i.outside_glue_potential out vac sub (link_vacuum 1 _) off cφ pull

theorem exterior_longitude {Ω : Set Space} {B : Space → Space}
    (out : i.Outward (core i.R i.z)) (vac : VacuumField Ω B)
    (sub : (core i.R i.z)ᶜ ⊆ Ω) (off : closure (core i.R i.z) ⊆ (range link)ᶜ)
    (thin : Thin i.R i.z) (zero : poloidalPeriod B i.R i.z 0 = 0) (θ : ℝ) :
    toroidalPeriod B i.R i.z θ = 0 := by
  obtain ⟨U,h,_,su,_,dh⟩ := i.exterior_primitive out vac sub off thin zero
  have bd (q) : i.toTestFace.map q ∈ (core i.R i.z)ᶜ :=
    fun m => pathComponentIn_subset m (mem_range_self q)
  exact (i.periodic_c2.periods_eq_zero_of_gradient
    (fun q => (vac.analyticOnNhd _ (sub (bd q))).continuousAt)
    (fun q => dh _ (su (bd q))) θ 0).2

theorem exterior_exact {Ω : Set Space} {B : Space → Space}
    (out : i.Outward (core i.R i.z)) (vac : VacuumField Ω B)
    (sub : (core i.R i.z)ᶜ ⊆ Ω) (pos : ∀ a u, 0 < i.R a u)
    (thin : ∀ x ∈ closure (core i.R i.z), infDist x mirrorAxis < 1)
    (zero : poloidalPeriod B i.R i.z 0 = 0) :
    ∃ (U : Set Space) (h : Space → ℝ), IsOpen U ∧ (core i.R i.z)ᶜ ⊆ U ∧ U ⊆ Ω ∧
      ContDiffOn ℝ 2 h U ∧ (∀ x ∈ U, HasFDerivAt h (innerSL ℝ (B x)) x) ∧
      ∀ θ, toroidalPeriod B i.R i.z θ = 0 := by
  have bd : range i.toTestFace.map ⊆ closure (core i.R i.z) := by
    rw [i.closure_core_eq out]
    exact subset_union_right
  have off : closure (core i.R i.z) ⊆ (range link)ᶜ := by
    rintro _ hx ⟨t,rfl⟩
    exact (link_ok thin).2.2.2.1 t hx
  have sm := i.thin_of_cover pos bd thin
  obtain ⟨U,h,ou,su,uo,dh⟩ := i.exterior_primitive out vac sub off sm zero
  refine ⟨U,h,ou,su,uo,?_,dh,i.exterior_longitude out vac sub off sm zero⟩
  apply (contDiffOn_succ_iff_fderiv_of_isOpen (n := 1) ou).mpr
  refine ⟨fun x hx => (dh x hx).differentiableAt.differentiableWithinAt,by simp,?_⟩
  have c : ContDiffOn ℝ 1 (fun y => innerSL ℝ (B y)) U :=
    (innerSL ℝ).contDiff.comp_contDiffOn ((vac.contDiffOn.mono uo).of_le (by norm_num))
  exact c.congr (fun x hx => (dh x hx).fderiv)

end Persist.CurvedFace
end PlasmaLean.Circular.Construction.Flow
