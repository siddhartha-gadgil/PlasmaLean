/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSurvivorPair
public import PlasmaLean.Design.CircularMovingGraphRelSurvivorHazard

/-! # Contraction against each of the two species hazards -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Selection

open MeasureTheory Set Filter Topology
open PlasmaLean.Circular.Construction.Flow.Persist.Burn

variable {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {q S t : ℝ} {k : X × Y → ℝ} {u : ℝ → X → ℝ} {v : ℝ → Y → ℝ}
    (d : Depletion μ ν q S k u v)

def second (μ : Measure X) (ν : Measure Y)
    (k : X × Y → ℝ) (u : ℝ → X → ℝ) (v : ℝ → Y → ℝ) (t : ℝ) :=
  ∫ x, u t x * marginal ν k v t x ^ 2 ∂μ

include d

theorem flux_eq (h : t ∈ Icc 0 S) :
    (∫ z, flux μ ν q k u v t z ∂μ.prod ν) =
    -(q/2)*(second μ ν k u v t + second ν μ (fun z => k z.swap) v u t) := by
  have i := (event_data d h).1
  obtain ⟨a,ba⟩ := marginal_data d h
  obtain ⟨b,bb⟩ := marginal_data d.flip h
  have ia := i.mul_bdd (a.comp_fst ν).aestronglyMeasurable (ae_of_all _ fun z => ba z.1)
  have ib := i.mul_bdd (b.comp_snd μ).aestronglyMeasurable (ae_of_all _ fun z => bb z.2)
  have x : second μ ν k u v t = ∫ z, events k u v t z * marginal ν k v t z.1 ∂μ.prod ν := by
    rw [second,integral_prod _ ia]
    apply integral_congr_ae
    filter_upwards with x
    rw [integral_mul_const,sq,← mul_assoc]
    congr 1
    rw [marginal,← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with y
    simp only [events]
    ring
  have y : second ν μ (fun z => k z.swap) v u t =
      ∫ z, events k u v t z * marginal μ (fun z => k z.swap) u t z.2 ∂μ.prod ν := by
    rw [second,integral_prod_symm _ ib]
    apply integral_congr_ae
    filter_upwards with y
    rw [integral_mul_const,sq,← mul_assoc]
    congr 1
    rw [marginal,← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with x
    simp only [events,Prod.swap_prod_mk]
    ring
  rw [x,y,← integral_add ia ib,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with z
  simp only [flux,hazard]
  ring

theorem second_int (h : t ∈ Icc 0 S) :
    Integrable (fun x => u t x * marginal ν k v t x ^ 2) μ := by
  obtain ⟨a,ba⟩ := marginal_data d h
  refine (survivor_int d h).mul_bdd (a.aestronglyMeasurable.pow 2) (c:=(16.9:ℝ)^2) ?_
  filter_upwards with x
  rw [norm_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (ba x) 2

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Selection
