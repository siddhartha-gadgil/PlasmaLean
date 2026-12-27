/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelProductStocks


/-! # Physical support of the product distributions -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel

open MeasureTheory Set PlasmaLean.Contract
open scoped NNReal

open Fields Real
open scoped RealInnerProductSpace

namespace Kernel

open PlasmaLean.Circular.Construction.Flow.Persist.Burn

variable {θ c q t : ℝ} {u v : ℝ → Space → ℝ}
    (hc : c ∈ Icc 52000 52002) (ht : θ ∈ Icc (15:ℝ) 15.01)
    (d : Depletion (law ht) (law ht) q 10 (kernel c θ) u v)
    (s : Stocks (rates hc ht d))


include d

theorem weight_measurable (a t : ℝ) : Measurable (fun z : ℝ × Draw =>
    Real.exp (a*(z.1-t)) * birthWeight c θ q u v z.1 z.2) := by
  have s := event_source d (outAlpha_measurable θ)
  exact Measurable.mul (by fun_prop)
    (measurable_uncurry_of_continuous_of_measurable s.cont s.meas)

theorem population_support {out : Draw → Space} (mo : Measurable out) (a t : ℝ)
    {S : Set Space} (ms : MeasurableSet S)
    (push : ∀ z, kernel c θ z.1 ≠ 0 → out z ∈ S) :
    ∀ᵐ p ∂population ht c q u v out a t, p ∈ S := by
  have o : Measurable (fun z : ℝ × Draw => out z.2) := mo.comp measurable_snd
  rw [population,Emitter.store,Emitter.cloud,ae_map_iff (p := fun x => x ∈ S) o.aemeasurable ms,
    ae_withDensity_iff (weight_measurable ht d a t).ennreal_ofReal]
  exact ae_of_all _ fun z nz => push z.2 (fun k =>
    nz (by simp [birthWeight,events,k]))

theorem product_support (t : ℝ) :
    (∀ᵐ p ∂alphaPop ht c q u v t, kineticTest Collision.A p ∈ Ioo (1700:ℝ) 6100) ∧
    (∀ᵐ p ∂neutronPop ht c q u v t, kineticTest Collision.N p ∈ Ioo (11489:ℝ) 16290) := by
  have pt : 0 < θ := by linarith [ht.1]
  constructor
  · exact population_support ht d (outAlpha_measurable θ) 3 t
      ((kinetic_meas Collision.A) measurableSet_Ioo)
      (fun z nz => (alphaU_bounds pt nz (v := z.2) (by simp)).1)
  refine population_support ht d (outNeutron_measurable θ) 0 t
    ((kinetic_meas Collision.N) measurableSet_Ioo) ?_
  intro z nz
  obtain ⟨i,act,e,_,_⟩ := alpha_birth pt nz
  have f : Collision.labFrame (momenta θ z.1) = i.frame := by
    rw [e]
    exact Collision.Frame.eq_of_lab _ _ rfl i.lab_eq.symm
  change neutronEnergy θ z.1 z.2 ∈ Ioo (11489:ℝ) 16290
  rw [neutronEnergy,f]
  exact i.neutron_window act (ω := z.2) (by simp)

end Kernel
end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel
