/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphMaxwellGroupDerivative

/-! # The Fourier Maxwell evolution -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.MaxwellGroup
open Fields MeasureTheory Set Filter Topology NormedSpace FourierTransform
open scoped ComplexConjugate

theorem free_joint : Continuous (fun p : ℝ × State => free p.1 p.2) := by
  apply continuous_iff_continuousAt.mpr
  intro p
  rw [ContinuousAt,tendsto_iff_dist_tendsto_zero]
  have h : Continuous (fun q : ℝ × State => dist q.2 p.2 +
      dist (free q.1 p.2) (free p.1 p.2)) :=
    (continuous_snd.dist continuous_const).add
      (((free_cont p.2).comp continuous_fst).dist continuous_const)
  have l := h.tendsto p
  simp only [dist_self,add_zero] at l
  refine squeeze_zero (fun q => dist_nonneg) (fun q => ?_) l
  exact (dist_triangle _ (free q.1 p.2) _).trans_eq (by rw [(free q.1).isometry.dist_eq])

variable (u : State) {g : ℝ → State}

def interaction (u : State) (g : ℝ → State) (t : ℝ) :=
  u + ∫ s in (0:ℝ)..t, free (-s) (g s)

def forced (u : State) (g : ℝ → State) (t : ℝ) := free t (interaction u g t)

theorem initial (g : ℝ → State) : forced u g 0 = u := by
  simp [forced,interaction,free_zero]

theorem back_cont (c : Continuous g) : Continuous (fun s => free (-s) (g s)) :=
  free_joint.comp₂ continuous_id.neg c

theorem interaction_deriv (c : Continuous g) (t : ℝ) :
    HasDerivAt (interaction u g) (free (-t) (g t)) t :=
  (intervalIntegral.integral_hasDerivAt_right ((back_cont c).intervalIntegrable 0 t)
    ((back_cont c).stronglyMeasurableAtFilter _ _) (back_cont c).continuousAt).const_add u

theorem forced_cont (c : Continuous g) : Continuous (forced u g) :=
  free_joint.comp₂ continuous_id
    (continuous_iff_continuousAt.mpr fun t => (interaction_deriv u c t).continuousAt)

theorem duhamel (c : Continuous g) (t : ℝ) :
    forced u g t = free t u + ∫ s in (0:ℝ)..t, free (t-s) (g s) := by
  unfold forced interaction
  rw [map_add]
  congr 1
  simp_rw [sub_eq_add_neg,group]
  exact ((free t).toContinuousLinearMap.intervalIntegral_comp_comm
    ((back_cont c).intervalIntegrable 0 t)).symm

theorem estimate (c : Continuous g) {t : ℝ} (ht : 0 ≤ t) :
    ‖forced u g t‖ ≤ ‖u‖ + ∫ s in (0:ℝ)..t, ‖g s‖ := by
  rw [duhamel u c]
  refine (norm_add_le _ _).trans ?_
  rw [(free t).norm_map]
  apply add_le_add_right
  exact (intervalIntegral.norm_integral_le_integral_norm ht).trans_eq (by simp)

theorem weak (c : Continuous g) {v w : State} (e : Graph v w) (t : ℝ) :
    HasDerivAt (fun s => inner ℂ (forced u g s) v)
      (inner ℂ (g t) v - inner ℂ (forced u g t) w) t := by
  have d := (e.derivative (-t)).scomp t (hasDerivAt_id' t).neg
  simp only [one_smul,neg_smul] at d
  have a := (interaction_deriv u c t).inner ℂ d
  unfold forced
  simp_rw [pairing]
  rw [Function.comp_apply,inner_neg_right,(free (-t)).inner_map_map,add_comm,
    ← sub_eq_add_neg] at a
  exact a

end PlasmaLean.Circular.Construction.Flow.Persist.MaxwellGroup
