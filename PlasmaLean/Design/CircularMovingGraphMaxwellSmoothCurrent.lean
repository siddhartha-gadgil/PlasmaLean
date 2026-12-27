/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphMaxwellSmoothUniform
public import PlasmaLean.Design.CircularMovingGraphWaveZoneFrozen
public import Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving
public import Mathlib.Topology.UniformSpace.Ascoli
public import Mathlib.Analysis.Convex.TotallyBounded
public import Mathlib.Analysis.Convex.Integral
public import Mathlib.Topology.MetricSpace.UniformConvergence

/-! # Spatial restriction of bounded physical currents as energy states -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.MaxwellGroup
open Fields MeasureTheory Set Filter Topology NormedSpace FourierTransform
open scoped ComplexConjugate ContDiff



open Metric
open scoped ENNReal



namespace Current

variable (a : Space) (R C : ℝ)

def clamp (v : Fiber) := ((|C|+1) / max (|C|+1) ‖v‖) • v

theorem clamp_cont : Continuous (clamp C) := by
  have h (v : Fiber) : 0 < max (|C|+1) ‖v‖ := lt_max_of_lt_left (by positivity)
  exact (continuous_const.div (continuous_const.max continuous_norm) (fun x => (h x).ne')).smul
    continuous_id

theorem clamp_eq {v : Fiber} (h : ‖v‖ ≤ C) : clamp C v = v := by
  unfold clamp
  rw [max_eq_left (by linarith [le_abs_self C]),div_self (by positivity),one_smul]

theorem clamp_le (v : Fiber) : ‖clamp C v‖ ≤ |C|+1 := by
  have m : 0 < max (|C|+1) ‖v‖ := lt_max_of_lt_left (by positivity)
  rw [clamp,norm_smul,Real.norm_of_nonneg (by positivity),
    div_mul_eq_mul_div,div_le_iff₀ m]
  exact mul_le_mul_of_nonneg_left (le_max_right ..) (by positivity)

def bound : Lp ℝ 2 (volume : Measure Space) :=
  indicatorConstLp 2 (measurableSet_ball (x:=a) (ε:=R)) measure_ball_lt_top.ne (|C|+1)

def restrict (J : Current) := (ball a R).indicator (fun x => clamp C (J x))

theorem restrict_le (J : Current) :
    ∀ᵐ x, ‖restrict a R C J x‖ ≤ ‖bound a R C x‖ := by
  filter_upwards [show ⇑(bound a R C) =ᵐ[volume] (ball a R).indicator (fun _ => |C|+1)
    from indicatorConstLp_coeFn] with x e
  rw [e,restrict]
  by_cases h : x ∈ ball a R
  · rw [indicator_of_mem h,indicator_of_mem h,Real.norm_of_nonneg (by positivity)]
    exact clamp_le ..
  simp [h]

theorem restrict_mem (J : Current) : MemLp (restrict a R C J) 2 volume :=
  (Lp.memLp (bound a R C)).mono
    (((clamp_cont C).comp_aestronglyMeasurable (Lp.aestronglyMeasurable J)).indicator
      measurableSet_ball) (restrict_le a R C J)

def state (J : Current) : State := (restrict_mem a R C J).toLp _

theorem state_ae (J : Current) : ⇑(state a R C J) =ᵐ[volume] restrict a R C J :=
  (restrict_mem a R C J).coeFn_toLp

theorem norm_le (J : Current) : ‖state a R C J‖ ≤ ‖bound a R C‖ := by
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [state_ae a R C J,restrict_le a R C J] with x h g
  rwa [h]

theorem state_eq {J : Current} (h : ∀ᵐ x, x ∈ ball a R → ‖J x‖ ≤ C) :
    ∀ᵐ x, x ∈ ball a R → J x = state a R C J x := by
  filter_upwards [state_ae a R C J,h] with x i e hx
  rw [i,restrict,indicator_of_mem hx,clamp_eq C (e hx)]

theorem energy_limit {U : ℕ → Current} {V : State}
    (v : ∀ᵐ x, Tendsto (fun n => restrict a R C (U n) x) atTop (𝓝 (V x)))
    (h : ∀ᵐ x, ‖V x‖ ≤ ‖bound a R C x‖) :
    Tendsto (fun n => state a R C (U n)) atTop (𝓝 V) := by
  have i : Integrable (fun x => ‖bound a R C x‖ ^2) := by
    simpa using (Lp.memLp (bound a R C)).integrable_norm_rpow (by norm_num) (by norm_num)
  refine l2lim (Eventually.of_forall (fun n => state_ae a R C (U n))) v (i.const_mul 4) ?_
  filter_upwards with n
  filter_upwards [restrict_le a R C (U n),h] with x e d
  have z := (norm_sub_le (restrict a R C (U n) x) (V x)).trans (add_le_add e d)
  exact (pow_le_pow_left₀ (norm_nonneg _) z 2).trans_eq
    (show (‖bound a R C x‖+‖bound a R C x‖)^2 = 4 * ‖bound a R C x‖^2 by ring)

theorem state_cont : Continuous (state a R C) := by
  apply continuous_iff_continuousAt.mpr
  intro J
  rw [ContinuousAt,tendsto_iff_seq_tendsto]
  intro u t
  refine Metric.tendsto_nhds.mpr ?_
  intro ε pε
  by_contra! bad
  obtain ⟨n,i,j⟩ := extraction_of_frequently_atTop bad
  obtain ⟨m,_,w⟩ := (tendstoInMeasure_of_tendsto_Lp (t.comp i.tendsto_atTop)).exists_seq_tendsto_ae
  have b := state_ae a R C J
  have l : Tendsto (fun k => state a R C (u (n (m k)))) atTop (𝓝 (state a R C J)) := by
    apply energy_limit
    · filter_upwards [b,w] with x e h
      rw [e]
      by_cases y : x ∈ ball a R
      · simp only [restrict,indicator_of_mem y]
        exact ((clamp_cont C).tendsto _).comp h
      simp only [restrict,indicator_of_notMem y,tendsto_const_nhds]
    filter_upwards [b,restrict_le a R C J] with x e h
    rwa [e]
  obtain ⟨k,h⟩ := (Metric.tendsto_nhds.mp l ε pε).exists
  exact (j (m k)).not_gt h

/-- A bounded pointwise limit on the ball defines a local energy state,
without requiring any hypotheses on the current at infinity. -/
theorem limit {U : ℕ → Current} {j : Space → Fiber}
    (h : ∀ n, ∀ᵐ x, x ∈ ball a R → ‖U n x‖ ≤ C)
    (l : ∀ᵐ x, x ∈ ball a R → Tendsto (fun n => U n x) atTop (𝓝 (j x))) :
    ∃ V : State, ⇑V =ᵐ[volume] (ball a R).indicator j ∧
      Tendsto (fun n => state a R C (U n)) atTop (𝓝 V) := by
  let f := (ball a R).indicator j
  have u : ∀ᵐ x, Tendsto (fun n => restrict a R C (U n) x) atTop (𝓝 (f x)) := by
    filter_upwards [ae_all_iff.mpr h,l] with x b d
    by_cases z : x ∈ ball a R
    · simp only [f,restrict,indicator_of_mem z,fun n => clamp_eq C (b n z)]
      exact d z
    simp only [f,restrict,indicator_of_notMem z,tendsto_const_nhds]
  have g : ∀ᵐ x, ‖f x‖ ≤ ‖bound a R C x‖ := by
    filter_upwards [u,ae_all_iff.mpr (fun n => restrict_le a R C (U n))] with x i w
    exact le_of_tendsto' i.norm w

  have m : MemLp f 2 volume := (Lp.memLp (bound a R C)).mono
    (aestronglyMeasurable_of_tendsto_ae atTop
      (fun n => (restrict_mem a R C (U n)).aestronglyMeasurable) u) g
  refine ⟨m.toLp _,m.coeFn_toLp,energy_limit a R C ?_ ?_⟩
  · filter_upwards [m.coeFn_toLp,u] with x w b
    rwa [w]
  filter_upwards [m.coeFn_toLp,g] with x w b
  rwa [w]

end Current
end PlasmaLean.Circular.Construction.Flow.Persist.MaxwellGroup
