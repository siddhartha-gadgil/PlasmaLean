/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelColumnTensorTest

/-! # Angular generator of tensor tests -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild
open Fields MeasureTheory Set Filter Topology Real
open scoped RealInnerProductSpace ContDiff

open Metric MaxwellGroup Flight Flight.Species Average RelJump
open scoped NNReal
open Cone Kernel.Local.Reaction Planar

namespace Column
open Pulse.Sample

variable {L : ℝ} {P : Parameters} {s : Rel.Transfer.Sensors} {u : Cell}
    {rate : Fin 6 → ℝ → ℝ} {f : Species.Momentum → ℝ}

theorem lap_scale (a : ℝ) (f : Space → ℝ) (x : Space) :
    AngleTest.lap (fun p => a * f p) x = a * AngleTest.lap f x := by
  rw [AngleTest.lap,AngleTest.lap,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  change deriv (deriv (fun y => a * AngleTest.curve f i x y)) 0 = _
  rw [show deriv (fun y => a * AngleTest.curve f i x y) =
    fun y => a * deriv (AngleTest.curve f i x) y from funext fun y => deriv_const_mul_field a,
    deriv_const_mul_field]

def angleWeight (rate : Fin 6 → ℝ → ℝ) (f : Species.Momentum → ℝ) (y : Species.Momentum) :=
  rate y.1 ‖y.2‖ * AngleTest.lap (fun p => f (y.1,p)) y.2

theorem angle_integrable (h : StoppedCell P s L u) (hf : Kinetic.Probe f)
    (sg : Singular L rate) :
    Integrable (fun y => u y * angleWeight rate f y) Species.μ := by
  have c (i) : ContDiff ℝ 2 (fun p => f (i,p)) := (hf i).1.of_le (by simp)
  have m : Measurable (angleWeight rate f) :=
    measurable_from_prod_countable_right fun i =>
      (sg i).choose_spec.1.mul (AngleTest.lap_cont (c i)).measurable
  refine (integrable_prod_iff ((Lp.stronglyMeasurable u).aestronglyMeasurable.mul
    m.aestronglyMeasurable)).mpr ⟨ae_of_all _ fun i => ?_,
      integrable_count_iff.mpr (hasSum_fintype _).summable⟩
  have a : IntegrableOn (fun x => u (i,x) * angleWeight rate f (i,x)) (ball 0 (L+1)) :=
    Integrable.bdd_mul (AngleTest.integrable (c i) (sg i).choose_spec).1
      (slot_meas u i).restrict (ae_restrict_of_ae (slot_box h i))
  apply ((integrable_indicator_iff measurableSet_ball).mpr a).congr
  filter_upwards [species_ae h.support i] with x hx
  by_cases b : x ∈ ball (0:Space) (L+1)
  · exact indicator_of_mem b _
  rw [indicator_of_notMem b,Pi.mul_apply,hx (fun d => b (closedBall_subset_ball (lt_add_one L) d)),zero_mul]

theorem tensor_angle (h : StoppedCell P s L u) (hf : Kinetic.Probe f)
    (sg : Singular L rate) (ψ : ℝ × Space → ℝ) (z : ℝ × Space) :
    cellLap (tensor ψ f) rate (WithLp.toLp 2 z) u =
      integralTest (angleWeight rate f) u * ψ z := by
  rw [cellLap,integralTest,integral_prod _ (angle_integrable h hf sg),integral_count,
    Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [← integral_mul_const]
  apply integral_congr_ae
  filter_upwards with x
  change u (i,x) * (rate i ‖x‖ * AngleTest.lap (fun p => ψ z * f (i,p)) x) = _
  rw [lap_scale (ψ z) (fun p => f (i,p))]
  unfold angleWeight
  dsimp
  ring

end Column
end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild
