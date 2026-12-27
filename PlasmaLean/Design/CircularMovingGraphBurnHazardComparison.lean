/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphBurnHazard

/-! # Supporting exponentials for velocity-selective depletion -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn
open MeasureTheory Set PlasmaLean.Circular.Construction.Flow.Persist.Burn

variable {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
  {μ : Measure X} {ν : Measure Y} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  {q S s t : ℝ} {k : X × Y → ℝ} {u : ℝ → X → ℝ} {v : ℝ → Y → ℝ}

variable (d : Depletion μ ν q S k u v)
include d

theorem log_support (hs : s ∈ Icc 0 S) (ht : t ∈ Icc 0 S) :
    Real.log (eventRate μ ν q k u v s) - (t-s)*effective μ ν q k u v s ≤
      Real.log (eventRate μ ν q k u v t) := by
  have e := Real.log_le_log (mul_pos (Real.exp_pos _) (rate_pos d hs)) (rate_support d hs ht)
  rw [Real.log_mul (Real.exp_pos _).ne' (rate_pos d hs).ne',Real.log_exp] at e
  linarith

theorem effective_anti : AntitoneOn (effective μ ν q k u v) (Icc 0 S) := by
  intro a ha b hb h
  rcases h.eq_or_lt with rfl|lt
  · exact le_rfl
  · apply le_of_mul_le_mul_left _ (sub_pos.mpr lt)
    linarith only [log_support d ha hb,log_support d hb ha]

theorem log_convex : ConvexOn ℝ (Icc 0 S) (fun t => Real.log (eventRate μ ν q k u v t)) := by
  refine ⟨convex_Icc ..,?_⟩
  intro a ha b hb x y hx hy xy
  let r := x*a+y*b
  have hr : r ∈ Icc 0 S := convex_Icc (0:ℝ) S ha hb hx hy xy
  change Real.log (eventRate μ ν q k u v r) ≤ x * Real.log (eventRate μ ν q k u v a) +
    y * Real.log (eventRate μ ν q k u v b)
  have e := mul_le_mul_of_nonneg_left (log_support d hr ha) hx
  have f := mul_le_mul_of_nonneg_left (log_support d hr hb) hy
  have id : x*(a-r)+y*(b-r) = 0 := by
    linear_combination -r * xy
  linarith only [e,f,congrArg (fun z => z * effective μ ν q k u v r) id,
    congrArg (fun z => z * Real.log (eventRate μ ν q k u v r)) xy]

theorem rate_compare {G : ℝ} (hg : effective μ ν q k u v 0 ≤ G)
    (hs : s ∈ Icc 0 S) (ht : t ∈ Icc 0 S) (st : s ≤ t) :
    eventRate μ ν q k u v t ≤ eventRate μ ν q k u v s ∧
    eventRate μ ν q k u v s ≤ Real.exp (G*(t-s))*eventRate μ ν q k u v t := by
  constructor
  · apply mul_le_mul_of_nonneg_left _ (by linarith [d.scale.1] : 0 ≤ q/4)
    apply integral_mono (event_data d ht).1 (event_data d hs).1
    intro z
    exact mul_le_mul (mul_le_mul_of_nonneg_left (survival_anti d z.1 hs ht st)
        (d.range z).1) (survival_anti d.flip z.2 hs ht st) ((d.dv t ht).2 _)
      (mul_nonneg (d.range z).1 ((d.du s hs).2 _))
  · rw [← Real.log_le_log_iff (rate_pos d hs) (mul_pos (Real.exp_pos _) (rate_pos d ht)),
      Real.log_mul (Real.exp_pos _).ne' (rate_pos d ht).ne',Real.log_exp]
    have e := (effective_anti d (left_mem_Icc.mpr d.duration.1) hs hs.1).trans hg
    linarith only [log_support d hs ht,mul_le_mul_of_nonneg_left e (sub_nonneg.mpr st)]

omit [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] in
theorem effective_initial :
    effective μ ν q k u v 0 = q/2*(∫ z, selected μ ν k z ∂μ.prod ν) /
      (∫ z, k z ∂μ.prod ν) := by
  unfold effective
  simp only [events,hazard,marginal,d.init₁,d.init₂,mul_one,Prod.swap_prod_mk]
  rw [← integral_const_mul]
  congr 1
  apply integral_congr_ae
  filter_upwards with z
  unfold selected
  ring

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn
