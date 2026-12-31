/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastRadialCollision

/-! # The full phase norm of the kinetic residual -/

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


variable {q : Fin 6 → ℝ} {T ρ M N P L K t : ℝ} {G : ℝ → Cell → Cell}
    {χ : Weight} {E : Set Space}

/-- Only the narrow collars pay a reaction error. The source bound
uses its L² Lipschitz constant on the common momentum window. -/
theorem residual (a : Source q T ρ M N P G) (c : Cost G q T ρ M N P L K)
    (p : 0 ≤ K) (h : RadialTrial χ) (u : Truncated L (h.test.density t))
    (m : MeasurableSet E)
    (j : Matches G t ρ ((onException E)ᶜ.indicator (eval χ t))
      ((onException E)ᶜ.indicator (timeSlope χ t)))
    {δ : ℝ} (g : Bound ((onException E).indicator (eval χ t)) δ)
    (b : Bound ((onException E).indicator (timeSlope χ t)) δ) :
    Bound (collision a t (h.test.density t) - timeSlope χ t) ((K+1)*δ) := by
  obtain ⟨v,e,d,w,k⟩ := h.crop (L:=L) m t
  have q := c a t (h.test.density t) v ((eval_mem h.test _).ae_eq (h.test.density_ae t).symm)
    d u (w u)
  have r : MeasurableSet (onException E) := measurable_fst m
  have n := j.realize a e ((h.slope_cont t).measurable.indicator r.compl)
  rw [add_mul,one_mul]
  refine ((q.mono (mul_le_mul_of_nonneg_left (g.congr k.symm).le p)).sub b).congr ?_
  filter_upwards [n] with z l
  simp only [Pi.sub_apply,l]
  by_cases i : z ∈ onException E <;> simp [i]

end Resolved.WallPhysical.Fast
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
