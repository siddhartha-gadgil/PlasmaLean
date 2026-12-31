/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltRefitRecord

/-! # Interior refitting horizon, identification and saturation of the optimum -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric.Matched.Resolved.Onset.Relaxation.Refit
open Set Filter Topology Metric

open Tritium

variable {Y : ℝ → ℝ} {M H η T : ℝ}

theorem Record.saturated (f : Record Y M) (a : 0 < η)
    (k : horizon Y η < 10) (w : Fits Y H η (horizon Y η)) :
    |Y (horizon Y η) / (horizon Y η)^4 - H| = η*H := by
  let T := horizon Y η
  have p : T ∈ Ioc (0:ℝ) 10 := f.first_pos a
  have h := (accuracy p.1).mp (w T ⟨p.1,le_rfl⟩)
  refine le_antisymm h (le_of_not_gt ?_)
  intro x
  have c : Tendsto (fun t => Y t/t^4) (𝓝[>] T) (𝓝 (Y T/T^4)) := by
    refine (f.regular T p).tendsto.mono_left (nhdsWithin_le_of_mem ?_)
    filter_upwards [Ioo_mem_nhdsGT k] with s i
    exact ⟨p.1.trans i.1,i.2.le⟩
  obtain ⟨s,j,r⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp
    ((c.sub_const H).abs (gt_mem_nhds x))
  have i : T < min s 10 := lt_min j k
  obtain ⟨t,i',u⟩ := exists_between i
  apply i'.not_ge
  refine fits_le (H := H) ⟨(p.1.trans i').le,(u.trans_le (min_le_right ..)).le⟩ ?_
  intro y m
  rcases le_or_gt y T with q|q
  · exact w _ ⟨m.1,q⟩
  exact (accuracy m.1).mpr (le_of_lt (r ⟨q,m.2.trans_lt (u.trans_le (min_le_left ..))⟩))

theorem Record.tight (f : Record Y M) (a : 0 < η) (b : η < 1)
    (k : horizon Y η < 10) :
    defect Y (horizon Y η) = η := by
  have i := f.first_pos a
  have v := f.valid i
  have l := (v.attainable ⟨a.le,b.le⟩).mp ⟨_,f.attained a b⟩
  have u : Fits Y (midpoint Y (horizon Y η)) η (horizon Y η) := by
    intro t m
    have h := v.optimal t m
    exact h.trans (mul_le_mul_of_nonneg_right l (mul_nonneg v.mid.le (pow_nonneg m.1.le _)))
  have g := (accuracy i.1).mp (v.optimal _ ⟨i.1,le_rfl⟩)
  rw [f.saturated a k u] at g
  exact le_antisymm l ((mul_le_mul_iff_left₀ v.mid).mp g)

theorem Record.identified (f : Record Y M) (a : 0 < η) (b : η < 1)
    (k : horizon Y η < 10) :
    Fits Y H η (horizon Y η) ↔ H = midpoint Y (horizon Y η) := by
  have v := f.valid (f.first_pos a)
  have e := f.tight a b k
  constructor
  · intro w
    have h : 0 < lower Y (horizon Y η) := by
      have l := e.trans_lt b
      rw [defect,div_lt_iff₀ v.sum] at l
      linarith only [l]
    apply v.unique h
    rwa [e]
  intro h
  rw [h]
  have g := v.optimal
  rwa [e] at g

theorem Record.midpoint_eq (f : Record Y M) (a : 0 < η) (b : η < 1)
    (k : horizon Y η < 10) :
    midpoint Y (horizon Y η) = upper Y (horizon Y η)/(1+η) :=
  ((f.identified a b k).mp (f.attained a b)).symm

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric.Matched.Resolved.Onset.Relaxation.Refit
