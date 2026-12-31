/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastLip

/-! # Control propagates through time integration and scalar kinetic laws -/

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

open scoped Interval
namespace FamilyBound

variable {A L : ι → ℝ → Space → ℝ} {u : ι → Space → ℝ}

theorem primitive (h : FamilyBound A) (r : ∀ i, Isotropic.Regular (A i)) :
    FamilyBound (fun i => prim (A i)) := by
  intro R
  obtain ⟨C,c,b⟩ := h R
  refine ⟨C*10,by positivity,?_⟩
  intro i t ht x hx
  have j : Ι (0:ℝ) t ⊆ Icc (0:ℝ) 10 := by
    rw [uIoc_of_le ht.1]
    exact fun s hs => ⟨hs.1.le,hs.2.trans ht.2⟩
  have z : |t-0| ≤ 10 := by rw [sub_zero,abs_of_nonneg ht.1]; exact ht.2
  constructor
  · refine (intervalIntegral.norm_integral_le_of_norm_le_const (a:=0) (b:=t)
      (fun s hs => (b i s (j hs) x hx).1)).trans ?_
    exact mul_le_mul_of_nonneg_left z c
  intro y hy
  have w (p : Space) := ((r i).evaluate p).intervalIntegrable (μ:=volume) 0 t
  unfold prim
  rw [← intervalIntegral.integral_sub (w _) (w _)]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const (a:=0) (b:=t)
    (fun s hs => (b i s (j hs) x hx).2 y hy)).trans ?_
  rw [mul_right_comm C]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left z c) (norm_nonneg _)

theorem linear_law (a : FamilyBound A) (l : FamilyBound L)
    (v : FamilyBound (fun i (_ : ℝ) => u i))
    (ca : ∀ i, Isotropic.Regular (A i)) (cl : ∀ i, Isotropic.Regular (L i)) :
    FamilyBound (fun i => linear (A i) (L i) (u i)) := by
  have k := l.primitive cl
  exact (v.add ((a.mul k.exp).primitive (fun i => Isotropic.weighted (ca i) (cl i)))).mul k.neg.exp

end FamilyBound

end Momentum

end Resolved.WallPhysical.Fast
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
