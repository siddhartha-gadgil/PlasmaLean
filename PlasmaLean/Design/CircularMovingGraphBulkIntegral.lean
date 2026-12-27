/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphChargeBudget

/-! # Exact spatial integrals for the forward particle and energy inventories -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Flights
open Set Fields MeasureTheory Liouville
open scoped ENNReal

theorem phase_measurable : Measurable (Function.uncurry Liouville.phase) := by
  apply Measurable.of_eval
  intro i
  fin_cases i <;> simp [Function.uncurry,Liouville.phase] <;> fun_prop

/-- Exact identification of the live inventory with the integral of the surviving
local velocity moment. The density is evaluated in backward coordinates. -/
theorem forward_local {φ : ℝ → Phase → Phase} {k h t β : ℝ} {G : Vec3 → Vec3}
    {U D : Set Space} (f : ReversibleFlow k G φ) (cg : ContDiff ℝ 1 G)
    (op : IsOpen U) (pb : 0 < β) (en : Bool) (md : MeasurableSet D) (n : ℕ) :
    (forwardMass φ U h n t β en D).toReal =
      ∫ x in D, ∫ v, (1-deficit φ U h n t (Liouville.phase x v)) ∂velocityLaw β en := by
  let ν := velocityLaw β en
  let μ := ensemble (Liouville.weight β en)
  let J := fun z => (loc z,vel z)
  let a := fun y : Space × Space => 1 - deficit φ U h n t (Liouville.phase y.1 y.2)
  have ma : Measurable a :=
    measurable_const.sub ((deficit_measurable f.joint op h n t).comp phase_measurable)
  have pos (x v) : 0 ≤ a (x,v) := sub_nonneg.mpr (deficit_probability f U h n t _).2
  have fin : ν univ ≠ ⊤ := (velocity_total pb en).1
  let _ : IsFiniteMeasure ν := ⟨lt_top_iff_ne_top.mpr fin⟩
  have pres : MeasurePreserving J μ (volume.prod ν) := split_preserving en fin
  have eq : J ⁻¹' (D ×ˢ univ) = loc ⁻¹' D := by ext; simp [J]
  have trans := setLIntegral_map (μ := μ) (md.prod MeasurableSet.univ)
    ma.ennreal_ofReal pres.measurable
  rw [pres.map_eq,eq,setLIntegral_prod _ ma.ennreal_ofReal.aemeasurable,
    Measure.restrict_univ] at trans
  have same : forwardMass φ U h n t β en D =
      ∫⁻ x in D, ∫⁻ v, ENNReal.ofReal (a (x,v)) ∂ν := by
    rw [forward_formula f cg op h n t β en md]
    refine Eq.trans ?_ trans.symm
    rw [← lintegral_indicator (pres.measurable.fst md)]
    apply lintegral_congr
    intro z
    by_cases hx : loc z ∈ D <;> simp [indicator,J,a,hx]
  rw [same]
  have ms : StronglyMeasurable (fun x => ∫ v, a (x,v) ∂ν) :=
    ma.stronglyMeasurable.integral_prod_right
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun x =>
    integral_nonneg (pos x)) ms.aestronglyMeasurable]
  congr 1
  apply lintegral_congr
  intro x
  have m : Measurable (fun v => a (x,v)) := ma.comp (measurable_const.prodMk measurable_id)
  have ia : Integrable (fun v => a (x,v)) ν :=
    (integrable_const (1:ℝ)).mono' m.aestronglyMeasurable (ae_of_all _ fun v => by
      rw [Real.norm_eq_abs, abs_of_nonneg (pos x v)]
      exact sub_le_self _ (deficit_probability f U h n t _).1)
  exact (ofReal_integral_eq_lintegral_ofReal ia (ae_of_all _ (pos x))).symm

end PlasmaLean.Circular.Construction.Flow.Persist.Flights
