/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelIsotropicSlot

/-! # Uniqueness with a continuous endpoint and compact parameter families -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Bath.Burn Bath.Burn.Rel Rel.Mild CoilControl
open Rel.Kernel.Local.Reaction (Parameters)
open Rel.Transfer (Sensors)
open Rel.Transfer.Sensors (shift)
open Fields MeasureTheory Set Filter Topology Metric MaxwellGroup Flight Flight.Species RelJump
open scoped NNReal RealInnerProductSpace ContDiff

open scoped Interval


open scoped ENNReal
namespace Isotropic
open Pulse.Exterior RelBackground Column Pulse.Discrepancy.Exterior


section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem zero_of_control {f g : ℝ → E} {B T : ℝ} (c : Continuous f)
    (z : f 0 = 0) (d : ∀ t ∈ Ioo 0 T, HasDerivAt f (g t) t)
    (b : ∀ t ∈ Ioo 0 T, ‖g t‖ ≤ B * ‖f t‖) (t : ℝ) (ht : t ∈ Icc 0 T) :
    f t = 0 := by
  rcases ht.1.eq_or_lt with h|p
  · rwa [← h]
  have a : ∀ᶠ s in 𝓝[>] (0:ℝ), ‖f t‖ ≤ ‖f s‖ * Real.exp (B*(t-s)) := by
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds p)] with s hs lt
    have i : Ico s t ⊆ Ioo 0 T :=
      fun r hr => ⟨lt_of_lt_of_le hs hr.1,lt_of_lt_of_le hr.2 ht.2⟩
    rw [← gronwallBound_ε0]
    exact norm_le_gronwallBound_of_norm_deriv_right_le c.continuousOn
      (fun r hr => (d r (i hr)).hasDerivWithinAt) le_rfl
      (fun r hr => by simpa only [add_zero] using b r (i hr)) t ⟨le_of_lt lt,le_rfl⟩
  have l := (show Continuous (fun s => ‖f s‖ * Real.exp (B*(t-s))) by fun_prop).continuousWithinAt
    (s := Ioi (0:ℝ)) (x := 0)
  have m := le_of_tendsto_of_tendsto tendsto_const_nhds l a
  dsimp only at m
  rw [z,norm_zero,zero_mul] at m
  exact norm_eq_zero.mp (le_antisymm m (norm_nonneg _))

end

section
variable {X : Type*} [TopologicalSpace X] [CompactSpace X]

/-- Differentiation of a continuous family on a compact set follows by
integrating the proposed derivative in the uniform norm. -/
theorem uniform_derivative (u v : ℝ → C(X,ℝ))
    (j : Continuous v) (d : ∀ x t, HasDerivAt (fun r => u r x) (v t x) t) (t : ℝ) :
    HasDerivAt u (v t) t := by
  have a := intervalIntegral.integral_hasDerivAt_right (j.intervalIntegrable (μ:=volume) 0 t)
    (j.stronglyMeasurableAtFilter _ _) j.continuousAt
  refine (a.const_add (u 0)).congr_of_eventuallyEq (Eventually.of_forall fun s => ?_)
  ext x
  have z := ContinuousLinearMap.intervalIntegral_comp_comm (ContinuousMap.evalCLM ℝ x)
    (j.intervalIntegrable (μ:=volume) 0 s)
  change (∫ r in (0:ℝ)..s, v r x) = (∫ r in (0:ℝ)..s, v r) x at z
  change u s x = u 0 x + (∫ r in (0:ℝ)..s, v r) x
  rw [← z,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ => d x r)
      (((ContinuousMap.evalCLM ℝ x).continuous.comp j).intervalIntegrable ..)]
  ring

end

end Isotropic
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
