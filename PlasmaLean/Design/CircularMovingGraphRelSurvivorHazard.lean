/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSurvivorMass

/-! # Differentiating the reaction intensity on the product law -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Selection

open MeasureTheory Set Filter Topology
open PlasmaLean.Circular.Construction.Flow.Persist.Burn

variable {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {q S t : ℝ} {k : X × Y → ℝ} {u : ℝ → X → ℝ} {v : ℝ → Y → ℝ}
    (d : Depletion μ ν q S k u v)

def flux (μ : Measure X) (ν : Measure Y) (q : ℝ)
    (k : X × Y → ℝ) (u : ℝ → X → ℝ) (v : ℝ → Y → ℝ) (t : ℝ) (z : X × Y) :=
  - (events k u v t z * hazard μ ν q k u v t z)

include d

theorem flux_integrable (h : t ∈ Icc 0 S) :
    Integrable (flux μ ν q k u v t) (μ.prod ν) := by
  have i := (event_data d h).1
  obtain ⟨a,ba⟩ := marginal_data d h
  obtain ⟨b,bb⟩ := marginal_data d.flip h
  have ia := i.mul_bdd (a.comp_fst ν).aestronglyMeasurable (ae_of_all _ fun z => ba z.1)
  have ib := i.mul_bdd (b.comp_snd μ).aestronglyMeasurable (ae_of_all _ fun z => bb z.2)
  apply ((ia.add ib).const_mul (-(q/2))).congr
  filter_upwards with z
  simp only [Pi.add_apply,flux,hazard]
  ring

theorem flux_norm (h : t ∈ Icc 0 S) (z : X × Y) :
    ‖flux μ ν q k u v t z‖ ≤ 16.9 * (‖q/2‖*16.9 + ‖q/2‖*16.9) := by
  have n : ‖events k u v t z‖ ≤ 16.9 := by
    simpa only [one_mul,events] using
      d.pair_norm h (G:=fun _ => 1) (b:=1) (fun _ => by simp) z
  rw [flux,norm_neg,norm_mul,hazard]
  apply mul_le_mul n _ (norm_nonneg _) (by norm_num)
  apply (norm_add_le ..).trans
  rw [norm_mul,norm_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left ((marginal_data d h).2 _) (norm_nonneg _))
    (mul_le_mul_of_nonneg_left ((marginal_data d.flip h).2 _) (norm_nonneg _))

theorem activity_deriv (h : t ∈ Ioo 0 S) :
    HasDerivAt (activity μ ν k u v) (∫ z, flux μ ν q k u v t z ∂μ.prod ν) t := by
  have n := Icc_mem_nhds h.1 h.2
  have i := Ioo_subset_Icc_self h
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F:=events k u v) (F':=flux μ ν q k u v) n
    (eventually_of_mem n fun _ p => (event_data d p).1.aestronglyMeasurable)
    (event_data d i).1 (flux_integrable d i).aestronglyMeasurable
    (ae_of_all _ fun z s p => flux_norm d p z) (integrable_const _) ?_).2
  filter_upwards with z
  intro s hs
  convert (((d.loss₁ s hs z.1).const_mul (k z)).mul (d.loss₂ s hs z.2)) using 1
  · rfl
  simp only [flux,events,hazard,marginal,Prod.swap_prod_mk]
  ring

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Selection
