/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastLip

/-! # A uniform integral estimate with a bounded partner distribution -/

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

namespace Momentum
open Isotropic
variable {ι E F G : Type*}
  [NormedAddCommGroup E] [NormedAddCommGroup F]
  [NormedAddCommGroup G]

namespace FamilyBound

variable [MeasurableSpace G] {μ : Measure G} [IsLocallyFiniteMeasure μ]
  {K : Set G} {w : ι → ℝ → G → ℝ} {A : ℝ} {X : ι → ℝ → E × G → ℝ}

/-- Averaging over a fixed compact set preserves uniform bounds for
increments in the other momentum. This estimate needs no regularity
of the weight as a function of its integration variable. -/
theorem average (k : IsCompact K) (a : 0 ≤ A)
    (s : ∀ i, ∀ t ∈ Icc (0:ℝ) 10, ∀ᵐ y ∂μ, ‖w i t y‖ ≤ A)
    (d : ∀ i, ∀ t ∈ Icc (0:ℝ) 10, ∀ x,
      IntegrableOn (fun y => X i t (x,y) * w i t y) K μ)
    (h : FamilyBound X) :
    FamilyBound (fun i t x => ∫ y in K, X i t (x,y) * w i t y ∂μ) := by
  intro R
  obtain ⟨r,z⟩ := k.isBounded.subset_closedBall (0:G)
  obtain ⟨C,p,b⟩ := h (max R r)
  refine ⟨C*A*μ.real K,by positivity,?_⟩
  intro i t ht x hx
  have j (x : E) (y : G) (l : ‖x‖ ≤ R) (v : y ∈ K) :
      ‖(x,y)‖ ≤ max R r := max_le_max l (mem_closedBall_zero_iff.mp (z v))
  constructor
  · apply norm_setIntegral_le_of_norm_le_const_ae' k.measure_lt_top
    filter_upwards [s i t ht] with y l u
    rw [norm_mul]
    exact mul_le_mul (b i t ht _ (j _ _ hx u)).1 l (norm_nonneg _) p

  intro y hy
  rw [← integral_sub (d i t ht _) (d i t ht _),mul_right_comm (C*A)]
  apply norm_setIntegral_le_of_norm_le_const_ae' k.measure_lt_top
  filter_upwards [s i t ht] with z l u
  rw [← sub_mul,norm_mul,mul_right_comm C]
  refine mul_le_mul ?_ l (norm_nonneg _) (by positivity)
  have g := (b i t ht _ (j _ _ hx u)).2 _ (j _ _ hy u)
  simpa [Prod.norm_def] using g

end FamilyBound

end Momentum

end Resolved.WallPhysical.Fast
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
