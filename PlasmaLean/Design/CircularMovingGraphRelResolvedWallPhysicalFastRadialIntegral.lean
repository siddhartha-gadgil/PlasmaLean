/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastRadialCap

/-! # Integral preservation by the finite spherical projector -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace

open Layer
namespace Matched

open Flight Flight.Species Kernel
open Rel.Mild Rel.Mild.Pulse RelJump
open scoped Classical
namespace Resolved.WallPhysical.Fast
open Bath (Turn turn angularFactor angularStep turnLinear)
open Resolved.Angular


variable {f : Space → ℝ}

theorem average_integral (h : Integrable f) (θ : ℝ) :
    Integrable (Angular.average θ f) ∧
    (∫ p, Angular.average θ f p) = ∫ p, f p := by
  have m (i : Turn) : MeasurePreserving (Bath.turn θ i) :=
    ((turnLinear θ i).toLinearIsometryEquiv rfl).measurePreserving
  have j (i : Turn) : Integrable (fun p => f (Bath.turn θ i p)) :=
    (m i).integrable_comp_of_integrable h
  constructor
  · exact (integrable_finsetSum _ (fun i _ => j i)).div_const _
  have e (i : Turn) : (∫ p, f (Bath.turn θ i p)) = ∫ p, f p :=
    (m i).integral_comp ((turnLinear θ i).toLinearIsometryEquiv rfl).toHomeomorph.measurableEmbedding f
  unfold Angular.average
  rw [integral_div,integral_finsetSum _ (fun i _ => j i)]
  simp [e,Turn]

theorem scalar_integral (h : Integrable f) :
    (∫ p, part .scalar f p) = ∫ p, f p := by
  obtain ⟨i,e⟩ := average_integral h Real.pi
  obtain ⟨j,b⟩ := average_integral h (Real.pi/2)
  have n := h.comp_neg
  have k : Integrable (Angular.odd f) := (h.sub n).div_const 2
  have c : Integrable (Angular.cross f) := ((h.sub i).const_mul _).sub k
  simp only [part,mean]
  erw [integral_add j ((c.sub k).div_const 3),b]
  simp only [Pi.sub_apply]
  rw [integral_div,integral_sub c k]
  simp only [Angular.cross]
  erw [integral_sub ((h.sub i).const_mul _) k]
  simp only [Pi.sub_apply]
  rw [integral_const_mul,integral_sub h i,e]
  simp only [Angular.odd]
  rw [integral_div,integral_sub h n,integral_neg_eq_self]
  ring

end Resolved.WallPhysical.Fast
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
