/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpeciesMomentumHistory
public import PlasmaLean.Design.CircularMovingGraphRelMildPath
public import TauCeti.Analysis.ODE.Gronwall.Integrable
public import PlasmaLean.Design.CircularMovingGraphMaxwellSmoothReal

/-! # Momentum bounds for the observed electric field -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Flight.Species
open Fields Set MeasureTheory Filter Topology
open scoped ENNReal

open MaxwellGroup


open Metric
open scoped NNReal

open Mild

theorem readE_bound (x : Fiber) : ‖readE x‖ ≤ ‖x‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  change ‖(!₂[(x 0).re,(x 1).re,(x 2).re] : Space)‖ ^ 2 ≤ _
  simp [EuclideanSpace.norm_sq_eq, Fin.sum_univ_succ]
  have h (i : Fin 6) : (x i).re ^ 2 ≤ ‖x i‖ ^ 2 :=
    (sq_le_sq.mpr (by rw [abs_of_nonneg (norm_nonneg _)]; exact Complex.abs_re_le_norm _))
  linarith [h 0,h 1,h 2,sq_nonneg ‖x 3‖,sq_nonneg ‖x 4‖,sq_nonneg ‖x 5‖]

variable (q : Fin 6 → ℝ) (k : MaxwellGroup.Kernel) {T : ℝ} (p : 0 ≤ T) (u : History T)

theorem observation_bound (s : ℝ) :
    ‖observedE k p u s‖ ≤ k.size * ‖u (projIcc 0 T p s)‖ := by
  refine (BoundedContinuousFunction.norm_le
    (mul_nonneg (show 0 ≤ k.size from Real.sqrt_nonneg _) (norm_nonneg _))).mpr fun x => ?_
  exact (readE_bound _).trans (k.observe_bound _ x)

theorem momentum_radius_bound (P : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    radius P (electricRate q k p u) t ≤ P + t * (‖q‖ * (k.size * ‖u‖)) := by
  unfold radius
  apply add_le_add le_rfl
  have h (s : ℝ) (_ : s ∈ Icc 0 t) :
      electricRate q k p u s ≤ ‖q‖ * (k.size * ‖u‖) :=
    mul_le_mul_of_nonneg_left ((observation_bound k p u s).trans
      (mul_le_mul_of_nonneg_left (u.norm_coe_le_norm _) (Real.sqrt_nonneg _))) (norm_nonneg _)
  simpa [intervalIntegral.integral_const,mul_comm,mul_left_comm,mul_assoc] using intervalIntegral.integral_mono_on (μ:=volume) ht
    ((electricRate_cont q k p u).intervalIntegrable ..) (intervalIntegrable_const) h
