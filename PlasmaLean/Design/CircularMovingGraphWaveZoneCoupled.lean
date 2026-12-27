/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphWaveZoneFrozen

/-! # Control of the coupled approximation on a strict subcone -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.WaveZone
open Fields MeasureTheory Set Filter Topology

open Metric Real MaxwellGroup


variable {a : Space} {R r t : ℝ} {u v w : State} {g : ℝ → State}

/-- The field difference is taken relative to the *actual* initial field. -/
def gap (u : State) (g : ℝ → State) (a : Space) (r t : ℝ) :=
  ‖localization a (r-t) (forced u g t-u)‖

def joint (f : ℝ → ℝ → ℝ) (u : State) (g : ℝ → State) (a : Space) (r t : ℝ) :=
  f r t + gap u g a r t

/-- Kinetic comparison and control of the smoothed current. The local
field norm need not be known to be small or bounded a priori. -/
structure Coupled (f : ℝ → ℝ → ℝ) (u : State) (g : ℝ → State)
    (a : Space) (T R h K A e : ℝ) : Prop where
  initial : Stationary u a R
  integrable : LocallyIntegrable g volume
  smooth : h ∈ Icc 0 1
  pos : 0 < K
  time : 0 ≤ T
  bound : 0 ≤ A
  error : 0 ≤ e
  range : ∀ r ≤ R+1, ∀ t ∈ Icc 0 T, f r t ∈ Icc 0 A
  timed : ∀ r ≤ R+1, ∀ t ∈ Icc 0 T, IntervalIntegrable (f r) volume 0 t
  force : ∀ r ≤ R, ∀ᵐ s ∂volume.restrict (Icc 0 T),
    ‖localization a (r-s) (g s)‖ ≤ K * f (r+h) s
  phase : ∀ r, r+h ≤ R → ∀ t ∈ Icc 0 T,
    f r t ≤ e + K * ∫ s in (0:ℝ)..t, joint f u g a (r+h) s

variable {T h K A e : ℝ} {f : ℝ → ℝ → ℝ}

theorem gap_cont (c : LocallyIntegrable g volume) (u : State) (a : Space) (r : ℝ) :
    Continuous (gap u g a r) :=
  ((localization_cont a).comp ((continuous_const.sub continuous_id).prodMk
    ((forced_local_cont u c).sub continuous_const))).norm

namespace Coupled
variable (b : Coupled f u g a T R h K A e)
include b

theorem field (p : r ≤ R) (ht : t ∈ Icc 0 T) :
    gap u g a r t ≤ K * ∫ s in (0:ℝ)..t, f (r+h) s := by
  have i := source_int b.integrable t
  refine (b.initial.source p ht.1 i).trans ?_
  rw [← intervalIntegral.integral_const_mul]
  have j := (b.timed _ (add_le_add p b.smooth.2) t ht).const_mul K
  exact intervalIntegral.integral_mono_ae_restrict ht.1 (localized_int _ _ i) j
    (ae_mono (Measure.restrict_mono (Icc_subset_Icc_right ht.2) le_rfl) (b.force _ p))

theorem cap (p : r ≤ R) (ht : t ∈ Icc 0 T) : gap u g a r t ≤ K*(T*A) := by
  refine (b.field p ht).trans (mul_le_mul_of_nonneg_left ?_ b.pos.le)
  have i := b.timed _ (add_le_add p b.smooth.2) t ht
  have m := intervalIntegral.integral_mono_on ht.1 i (intervalIntegrable_const (c := A))
    (fun _ l => (b.range _ (add_le_add p b.smooth.2) _ (Icc_subset_Icc_right ht.2 l)).2)
  rw [intervalIntegral.integral_const,sub_zero,smul_eq_mul] at m
  exact m.trans (mul_le_mul_of_nonneg_right ht.2 b.bound)

theorem timed_joint (p : r ≤ R) (ht : t ∈ Icc 0 T) :
    IntervalIntegrable (joint f u g a r) volume 0 t :=
  (b.timed r (p.trans (le_add_of_nonneg_right zero_le_one)) t ht).add
    ((gap_cont b.integrable u a r).intervalIntegrable ..)

theorem estimate : Estimate (joint f u g a) T R h (2*K) (A+K*(T*A)) e := by
  have k := b.pos
  have a₀ := b.bound
  have t₀ := b.time
  refine ⟨b.smooth.1,by positivity,by positivity,b.error,?_,
    fun _ p _ h => b.timed_joint p h,?_⟩
  · intro r l t ht
    have m := b.range r (l.trans (le_add_of_nonneg_right zero_le_one)) t ht
    exact ⟨add_nonneg m.1 (norm_nonneg _),add_le_add m.2 (b.cap l ht)⟩
  intro r l t ht
  have m := b.field ((le_add_of_nonneg_right b.smooth.1).trans l) ht
  have d := intervalIntegral.integral_mono_on ht.1
    (b.timed _ (l.trans (le_add_of_nonneg_right zero_le_one)) t ht)
    (b.timed_joint l ht) (fun _ _ => le_add_of_nonneg_right (norm_nonneg _))
  refine (add_le_add (b.phase r l t ht) (m.trans (mul_le_mul_of_nonneg_left d k.le))).trans ?_
  exact le_of_eq (by ring)

end Coupled

end PlasmaLean.Circular.Construction.Flow.Persist.WaveZone
