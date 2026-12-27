/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphWaveZone

/-! # Local Maxwell evolution about a stationary vacuum patch -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.WaveZone
open Fields MeasureTheory Set Filter Topology

open Metric Real MaxwellGroup


variable {a : Space} {R r t : ℝ} {u v w : State} {g : ℝ → State}

theorem smaller (a : Space) (l : r ≤ R) (u : State) :
    ‖localization a r u‖ ≤ ‖localization a R u‖ := by
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [local_norm,local_norm,ballEnergy,ballEnergy]
  exact integral_mono_measure (Measure.restrict_mono (ball_subset_ball l) le_rfl)
    (ae_of_all _ fun _ => sq_nonneg _) (sq_int u).integrableOn

theorem restrict_zero (l : r ≤ R) (e : localization a R u = 0) :
    localization a r u = 0 :=
  norm_le_zero_iff.mp ((smaller a l u).trans_eq (by rw [e,norm_zero]))

theorem free_zero_on (ht : 0 ≤ t) (e : localization a R u = 0) :
    localization a (R-t) (free t u) = 0 := by
  have m := cone_norm a R ht u
  rw [sub_zero,sub_zero,e,norm_zero] at m
  exact norm_le_zero_iff.mp m

/-- An L² field with a graph representative on a ball. Only the local
curl of the representative has to vanish. -/
def Stationary (u : State) (a : Space) (R : ℝ) :=
  ∃ v w : State, Graph v w ∧ localization a R (u-v) = 0 ∧ localization a R w = 0

theorem Stationary.free_eq (b : Stationary u a R) (p : r ≤ R) (ht : 0 ≤ t) :
    localization a (r-t) (free t u) = localization a (r-t) u := by
  obtain ⟨v,w,h,d,e⟩ := b
  have m := free_zero_on ht (restrict_zero p d)
  have n := restrict_zero ((sub_le_self r ht).trans p) d
  rw [map_sub,map_sub,sub_eq_zero] at m
  rw [map_sub,sub_eq_zero] at n
  rw [m,n,← sub_eq_zero,← map_sub]
  have i := (free_cont w).intervalIntegrable (μ := volume) 0 t
  have a₁ := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => h.derivative s) i
  rw [free_zero] at a₁
  rw [← a₁,← (localization a (r-t)).intervalIntegral_comp_comm i]
  have z : ∀ s ∈ uIcc 0 t, localization a (r-t) (free s w) = 0 := by
    rw [uIcc_of_le ht]
    intro s k
    exact restrict_zero (sub_le_sub_left k.2 r) (free_zero_on k.1 (restrict_zero p e))
  rw [intervalIntegral.integral_congr z]
  simp

theorem Stationary.source (b : Stationary u a R) (p : r ≤ R) (ht : 0 ≤ t)
    (c : IntervalIntegrable g volume 0 t) :
    ‖localization a (r-t) (forced u g t - u)‖ ≤
      ∫ s in (0:ℝ)..t, ‖localization a (r-s) (g s)‖ := by
  have m := finite_speed_forced a r 0 ht c
  rw [map_zero,norm_zero,zero_add,duhamel_int _ c,map_zero,zero_add] at m
  rw [duhamel_int _ c,map_sub,map_add,b.free_eq p ht,add_sub_cancel_left]
  exact m

end PlasmaLean.Circular.Construction.Flow.Persist.WaveZone
