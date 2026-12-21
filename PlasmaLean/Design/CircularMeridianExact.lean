/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMeridianThin
public import PlasmaLean.Design.CircularMeridianAxis
public import PlasmaLean.Theory.Fields.CylAlgebra

/-! # Removing the longitudinal circulation by one external meridian -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.CoilControl
open Real Fields Set Vacuum

variable {Ω : Set Space} {B : Space → Space} {μ : ℝ}

private theorem along_axis (vac : VacuumField Ω B) (axis : ∀ t, Axis.circle t ∈ Ω) :
    Continuous (fun t => inner ℝ (B (Axis.circle t)) (Axis.tangent t)) := by
  have c : Continuous Axis.circle := continuous_iff_continuousAt.mpr
    fun t => (Axis.circle_deriv t).continuousAt
  have d : Continuous Axis.tangent := by unfold Axis.tangent; fun_prop
  exact (vac.contDiffOn.continuousOn.comp_continuous c axis).inner d

theorem subtract_link_explicit (vac : VacuumField Ω B) (off : Ω ⊆ (range link)ᶜ)
    (axis : ∀ t, Axis.circle t ∈ Ω) (hp : 0 < μ) :
    let I := axisPeriod B / axisPeriod (linkField μ 1)
    VacuumField Ω (B - linkField μ I) ∧ axisPeriod (B - linkField μ I) = 0 := by
  intro I
  have v := link_vacuum μ I
  have w : VacuumField Ω (linkField μ I) :=
    ⟨vac.isOpen,v.contDiffOn.mono off,fun x hx => v.div_eq_zero x (off hx),
      fun x hx => v.curl_eq_zero x (off hx)⟩
  refine ⟨?_,?_⟩
  · simpa only [neg_one_smul,sub_eq_add_neg] using vac.add (w.smul (-1))
  have e : axisPeriod (B - linkField μ I) = axisPeriod B - axisPeriod (linkField μ I) := by
    simp only [axisPeriod,Pi.sub_apply,inner_sub_left]
    exact intervalIntegral.integral_sub ((along_axis vac axis).intervalIntegrable _ _)
      ((along_axis w axis).intervalIntegrable _ _)
  rw [e,show axisPeriod (linkField μ I) = axisPeriod B from link_scaled hp _,sub_self]

theorem subtract_link (vac : VacuumField Ω B) (off : Ω ⊆ (range link)ᶜ)
    (axis : ∀ t, Axis.circle t ∈ Ω) (hp : 0 < μ) :
    ∃ I : ℝ, VacuumField Ω (B - linkField μ I) ∧ axisPeriod (B - linkField μ I) = 0 :=
  ⟨_,subtract_link_explicit vac off axis hp⟩

end PlasmaLean.Circular.CoilControl
