/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastRadialReference

/-! # Local uniform Lipschitz controls for families of momenta -/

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

/-- Uniform in the spatial label and time, locally in momentum. -/
def FamilyBound (X : ι → ℝ → E → F) :=
  ∀ R : ℝ, ∃ C ≥ (0:ℝ), ∀ i, ∀ t ∈ Icc (0:ℝ) 10, ∀ x : E, ‖x‖ ≤ R →
    ‖X i t x‖ ≤ C ∧ ∀ y : E, ‖y‖ ≤ R →
      ‖X i t x - X i t y‖ ≤ C * ‖x-y‖

namespace FamilyBound

theorem of_smooth [NormedSpace ℝ E] [NormedSpace ℝ F] [ProperSpace E] {f : E → F} (s : ContDiff ℝ 1 f) :
    FamilyBound (fun (_ : ι) (_ : ℝ) => f) := by
  intro R
  have u := isCompact_closedBall (0:E) R
  obtain ⟨C,c⟩ := u.exists_bound_of_continuousOn s.continuous.continuousOn
  obtain ⟨D,d⟩ := u.exists_bound_of_continuousOn
    (s.continuous_fderiv (by simp)).continuousOn
  refine ⟨max (max C D) 0,le_max_right ..,?_⟩
  intro i t ht x h
  have j := mem_closedBall_zero_iff.mpr h
  refine ⟨(c x j).trans ((le_max_left ..).trans (le_max_left ..)),fun y hy => ?_⟩
  refine ((convex_closedBall (0:E) R).norm_image_sub_le_of_norm_fderiv_le
    (fun z _ => s.differentiable (by simp) z) d (mem_closedBall_zero_iff.mpr hy) j).trans ?_
  exact mul_le_mul_of_nonneg_right ((le_max_right ..).trans (le_max_left ..)) (norm_nonneg _)

theorem scalar {f : ι → ℝ → F} {C : ℝ}
    (h : ∀ i, ∀ t ∈ Icc (0:ℝ) 10, ‖f i t‖ ≤ C) :
    FamilyBound (fun i t (_ : E) => f i t) := by
  refine fun _ => ⟨max C 0,le_max_right ..,?_⟩
  intro i t ht x _
  refine ⟨(h i t ht).trans (le_max_left ..),?_⟩
  intro y _
  rw [sub_self,norm_zero]
  exact mul_nonneg (le_max_right ..) (norm_nonneg _)

theorem comp {X : ι → ℝ → E → F} {Y : ι → ℝ → F → G}
    (g : FamilyBound Y) (h : FamilyBound X) :
    FamilyBound (fun i t x => Y i t (X i t x)) := by
  intro R
  obtain ⟨A,p,k⟩ := h R
  obtain ⟨B,q,l⟩ := g A
  refine ⟨max B (B*A),le_max_of_le_left q,?_⟩
  intro i t ht x hx
  have j := k i t ht x hx
  have z := l i t ht _ j.1
  refine ⟨z.1.trans (le_max_left ..),fun y hy => ?_⟩
  refine (z.2 _ (k i t ht y hy).1).trans
    ((mul_le_mul_of_nonneg_left (j.2 _ hy) q).trans ?_)
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (le_max_right ..) (norm_nonneg _)

theorem pair {X : ι → ℝ → E → F} {Y : ι → ℝ → E → G}
    (h : FamilyBound X) (g : FamilyBound Y) :
    FamilyBound (fun i t x => (X i t x,Y i t x)) := by
  intro R
  obtain ⟨A,p,k⟩ := h R
  obtain ⟨B,_,l⟩ := g R
  refine ⟨max A B,le_max_of_le_left p,?_⟩
  intro i t ht x hx
  have j := k i t ht x hx
  have z := l i t ht x hx
  rw [Prod.norm_def]
  refine ⟨max_le_max j.1 z.1,fun y hy => ?_⟩
  rw [Prod.norm_def]
  exact max_le ((j.2 _ hy).trans (mul_le_mul_of_nonneg_right (le_max_left ..) (norm_nonneg _)))
    ((z.2 _ hy).trans (mul_le_mul_of_nonneg_right (le_max_right ..) (norm_nonneg _)))

variable {X Y : ι → ℝ → E → ℝ}

theorem add (h : FamilyBound X) (g : FamilyBound Y) :
    FamilyBound (fun i t x => X i t x + Y i t x) :=
  (of_smooth (contDiff_fst.add contDiff_snd : ContDiff ℝ 1
    (fun z : ℝ × ℝ => z.1 + z.2))).comp (h.pair g)

theorem mul (h : FamilyBound X) (g : FamilyBound Y) :
    FamilyBound (fun i t x => X i t x * Y i t x) :=
  (of_smooth (contDiff_fst.mul contDiff_snd : ContDiff ℝ 1
    (fun z : ℝ × ℝ => z.1 * z.2))).comp (h.pair g)

theorem exp (h : FamilyBound X) :
    FamilyBound (fun i t x => Real.exp (X i t x)) :=
  (of_smooth (show ContDiff ℝ 1 Real.exp by fun_prop)).comp h

theorem neg (h : FamilyBound X) :
    FamilyBound (fun i t x => -X i t x) :=
  (of_smooth (show ContDiff ℝ 1 (fun x : ℝ => -x) by fun_prop)).comp h

end FamilyBound

end Momentum

end Resolved.WallPhysical.Fast
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
