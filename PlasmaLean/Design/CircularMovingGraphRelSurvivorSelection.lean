/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSurvivorVariance

/-! # The change in reactivity is the sum of the two selection variances -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Selection

open MeasureTheory Set Filter Topology
open PlasmaLean.Circular.Construction.Flow.Persist.Burn

variable {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {q S t : ℝ} {k : X × Y → ℝ} {u : ℝ → X → ℝ} {v : ℝ → Y → ℝ}
    (d : Depletion μ ν q S k u v)

include d

theorem mean_deriv (h : t ∈ Ioo 0 S) :
    HasDerivAt (mean μ ν k u v)
      (-(q/2)*mass μ u t *
        (variance μ ν k u v t + variance ν μ (fun z => k z.swap) v u t)) t := by
  have i := Ioo_subset_Icc_self h
  have p := mass_pos d i
  have a := (activity_deriv d h).div ((mass_deriv d h).pow 2) (pow_ne_zero 2 p.ne')
  rw [flux_eq d i] at a
  rw [(variance_formula d i).2,(variance_formula d.flip i).2]
  unfold mean
  rw [activity_flip,mass_flip d i]
  convert a using 1
  norm_num
  field_simp
  ring

theorem mean_antitone : AntitoneOn (mean μ ν k u v) (Icc 0 S) := by
  apply antitoneOn_of_deriv_nonpos (convex_Icc ..) (mean_continuous d)
  · rw [interior_Icc]
    exact fun _ h => (mean_deriv d h).differentiableAt.differentiableWithinAt
  rw [interior_Icc]
  intro r h
  have i := Ioo_subset_Icc_self h
  rw [(mean_deriv d h).deriv]
  exact mul_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonpos_of_nonneg (by linarith [d.scale.1]) (mass_pos d i).le)
    (add_nonneg (variance_nonneg d i) (variance_nonneg d.flip i))

theorem mean_pos (h : t ∈ Icc 0 S) : 0 < mean μ ν k u v t :=
  div_pos (event_pos d h) (sq_pos_of_pos (mass_pos d h))

theorem mean_ceiling (h : t ∈ Icc 0 S) :
    mean μ ν k u v t ≤ ∫ z, k z ∂μ.prod ν :=
  (mean_antitone d (left_mem_Icc.mpr d.duration.1) h h.1).trans_eq (mean_initial d)

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Selection
