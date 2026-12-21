/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularCoilTranslation

/-! # Separating coil sources while preserving open conditions on their fields -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.CoilControl

open Set Filter Topology Fields

/-- A source with field depending continuously on the translation at zero.
The clearance set specifies which translations are admissible. -/
structure Source (H : Type*) [NormedAddCommGroup H] [NormedSpace ℝ H] where
  curve : ℝ → Space
  smooth : ContDiff ℝ 1 curve
  field : Space → H
  cont : ContinuousAt field 0
  clearance : Set Space
  safe : clearance ∈ 𝓝 0

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]

theorem nearby {ι : Type*} [Fintype ι] (s : ι → Source H) {P : (ι → H) → Prop}
    (near : ∀ᶠ h in 𝓝 (fun i => (s i).field 0), P h) :
    ∃ v : ι → Space, (∀ i, v i ∈ (s i).clearance) ∧
      Pairwise (fun i j => Disjoint (range (fun t => (s i).curve t + v i))
        (range (fun t => (s j).curve t + v j))) ∧ P (fun i => (s i).field (v i)) := by
  let F := fun (v : ι → Space) (i : ι) => (s i).field (v i)
  have cf : ContinuousAt F 0 := continuousAt_pi.mpr fun i =>
    (s i).cont.comp (f := fun v : ι → Space => v i) (continuousAt_apply i 0)
  have safe : ∀ᶠ v : ι → Space in 𝓝 0, ∀ i, v i ∈ (s i).clearance := by
    rw [eventually_all]
    exact fun i => (continuousAt_apply i 0).eventually (s i).safe
  obtain ⟨ε,pe,inc⟩ := Metric.mem_nhds_iff.mp (safe.and (cf.eventually near))
  obtain ⟨v,hv,dis⟩ := separate_loops (fun i => (s i).curve) (fun i => (s i).smooth) pe
  have tiny : v ∈ Metric.ball (0 : ι → Space) ε := by
    rw [Metric.mem_ball, dist_zero_right, pi_norm_lt_iff pe]
    exact hv
  exact ⟨v,(inc tiny).1,dis,(inc tiny).2⟩

end PlasmaLean.Circular.CoilControl
