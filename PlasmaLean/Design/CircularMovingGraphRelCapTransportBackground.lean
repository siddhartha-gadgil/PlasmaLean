/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelCapTransportPair

/-! # The fields paired with the translated six-species tests -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse

open Fields MeasureTheory Set Filter Topology Metric Flight Flight.Species MaxwellGroup
open Average (Spacetime)
open Rel.Transfer Rel.Kernel.Local.Reaction
open PlasmaLean.Circular.Construction.Flow.Persist.Burn
open scoped NNReal ENNReal

namespace Transport

open scoped RealInnerProductSpace




variable {b : Space} {r T : ℝ}

variable {D : ℕ → Field} {c : ℕ → Space} {H : Space → Space}
    {U : ℝ → MaxwellGroup.State} {W : ℕ → ℝ → MaxwellGroup.State}

def incident (D : ℕ → Field) (c : ℕ → Space) (n : ℕ) (t : ℝ) (x : Space) :=
  (D n).val t (c n + x)

structure Background (D : ℕ → Field) (c : ℕ → Space) (b : Space) (r T : ℝ)
    (H : Space → Space) : Prop where
  meas : Measurable H
  localInt : IntegrableOn H (ball b r)
  limit : ∀ t ∈ Icc 0 T, Tendsto (fun n => ∫ x in ball b r, ‖H x - incident D c n t x‖)
    atTop (𝓝 0)
  bound : ∃ A : ℝ, ∀ᶠ n in atTop, ∀ t ∈ Icc 0 T,
    (∫ x in ball b r, ‖incident D c n t x‖) ≤ A

theorem incident_cont (D : ℕ → Field) (c : ℕ → Space) (n : ℕ) (t : ℝ) :
    Continuous (incident D c n t) :=
  (D n).cont.comp (continuous_const.prodMk (continuous_const.add continuous_id))

theorem incident_int (D : ℕ → Field) (c : ℕ → Space) (b : Space) (r : ℝ) (n : ℕ) (t : ℝ) :
    IntegrableOn (incident D c n t) (ball b r) :=
  ((incident_cont D c n t).continuousOn.integrableOn_compact (isCompact_closedBall _ _)).mono_set
    ball_subset_closedBall

theorem Background.pair_limit (h : Background D c b r T H)
    (d : TendstoUniformlyOn (fun n t => localization b r (W n t))
      (fun t => localization b r (U t)) atTop (Icc 0 T)) {t : ℝ} (p : t ∈ Icc 0 T) :
    Tendsto (fun n => ∫ x in ball b r,
      ‖pair (U t) H x - pair (W n t) (incident D c n t) x‖) atTop (𝓝 0) := by
  have l := (((tendsto_const_nhds (x:=localization b r (U t))).dist (d.tendsto_at p)).const_mul
    (Real.sqrt (volume.real (ball b r)))).add (h.limit t p)
  rw [dist_self,mul_zero,zero_add] at l
  exact squeeze_zero (fun _ => integral_nonneg (fun _ => norm_nonneg _))
    (fun n => pair_dist (U t) (W n t) h.localInt (incident_int D c b r n t)) l

theorem Background.pair_bound (h : Background D c b r T H)
    (d : TendstoUniformlyOn (fun n t => localization b r (W n t))
      (fun t => localization b r (U t)) atTop (Icc 0 T))
    {A : ℝ} (l : ∀ t ∈ Icc 0 T, ‖U t‖ ≤ A) :
    ∃ B : ℝ, ∀ᶠ n in atTop, ∀ t ∈ Icc 0 T,
      (∫ x in ball b r, ‖pair (W n t) (incident D c n t) x‖) ≤ B := by
  obtain ⟨J,q⟩ := h.bound
  refine ⟨Real.sqrt (volume.real (ball b r))*(A+1) + J,?_⟩
  filter_upwards [q,Metric.tendstoUniformlyOn_iff.mp d 1 one_pos] with n i a t p
  refine (Transport.pair_bound (W n t) (incident_int D c b r n t)).trans
    (add_le_add (mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _)) (i t p))
  have z := (localization_bound b r (U t)).trans (l t p)
  have e := a t p
  rw [dist_comm,dist_eq_norm] at e
  exact (norm_le_norm_sub_add (localization b r (W n t))
    (localization b r (U t))).trans (by linarith)

end Transport

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse
