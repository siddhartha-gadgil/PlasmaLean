/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSurvivorMass

/-! # The two fuels have identical surviving fractions -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Selection

open MeasureTheory Set Filter Topology
open PlasmaLean.Circular.Construction.Flow.Persist.Burn

variable {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {q S t : ℝ} {k : X × Y → ℝ} {u : ℝ → X → ℝ} {v : ℝ → Y → ℝ}
    (d : Depletion μ ν q S k u v)

theorem activity_flip :
    activity ν μ (fun z => k z.swap) v u t = activity μ ν k u v t := by
  unfold activity
  rw [← integral_prod_swap (events k u v t)]
  apply integral_congr_ae
  filter_upwards with z
  simp only [events,Prod.fst_swap,Prod.snd_swap]
  ring

include d

theorem mass_flip (ht : t ∈ Icc 0 S) : mass ν v t = mass μ u t := by
  rcases ht.1.eq_or_lt with e|p
  · rw [← e,mass_zero d,mass_zero d.flip]
  let f := fun s => mass ν v s - mass μ u s
  have c : ContinuousOn f (Icc 0 t) :=
    ((mass_continuous d.flip).sub (mass_continuous d)).mono (Icc_subset_Icc_right ht.2)
  have g (s : ℝ) (h : s ∈ Ioo 0 t) : HasDerivAt f 0 s := by
    have i : s ∈ Ioo 0 S := ⟨h.1,h.2.trans_le ht.2⟩
    have a := (mass_deriv d.flip i).sub (mass_deriv d i)
    rwa [activity_flip,sub_self] at a
  obtain ⟨z,_,m⟩ := exists_hasDerivAt_eq_slope f (fun _ => 0) p c g
  have j := (eq_div_iff (sub_pos.mpr p).ne').mp m
  unfold f at j
  rw [mass_zero d,mass_zero d.flip] at j
  linarith only [j]

theorem activity_marginal (h : t ∈ Icc 0 S) :
    activity μ ν k u v t = ∫ x, u t x * marginal ν k v t x ∂μ := by
  rw [activity,integral_prod _ (event_data d h).1]
  apply integral_congr_ae
  filter_upwards with x
  rw [marginal,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with y
  simp only [events]
  ring

omit [IsProbabilityMeasure ν] in
theorem mean_initial :
    mean μ ν k u v 0 = ∫ z, k z ∂μ.prod ν := by
  simp [mean,mass_zero d,activity,events,d.init₁,d.init₂]

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Selection
