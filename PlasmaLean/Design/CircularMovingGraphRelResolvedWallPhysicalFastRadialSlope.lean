/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastRadialMix

/-! # Time slopes of the spatially patched tests -/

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


open Rel.Transfer (Sensors)
open Rel.Kernel.Local.Reaction (Parameters)
open Pulse.Exterior

variable {s : Finset Space} {U E : Set Space} {d : ℝ} {g : Space → Space → ℝ}
    {a : Preparation} {sensor : Sensors} {P : Parameters} {T L : ℝ}
    {Y : Space → Pulse.Exterior.Profile} {V : Space → ℝ → Cell}

theorem RadialTrial.slope {χ : Weight} (h : RadialTrial χ)
    (t : ℝ) (z : Phase) : HasDerivAt (fun s => eval χ s z) (timeSlope χ t z) t := by
  have c : HasDerivAt (fun s : ℝ => (s,z.1,z.2.2)) (1,0,0) t :=
    (hasDerivAt_id' t).prodMk ((hasDerivAt_const t z.1).prodMk (hasDerivAt_const t z.2.2))
  exact (((h.smooth z.2.1).differentiable (by simp)).differentiableAt).hasFDerivAt.comp_hasDerivAt t c

theorem slope_cell {X : Pulse.Exterior.Profile} (h : ∀ i, ContDiff ℝ 1 (X i))
    (t : ℝ) (y : Species.Momentum) :
    HasDerivAt (fun s => value X s y) (dt X t y) t := by
  have c : HasDerivAt (fun s : ℝ => (s,y.2)) (1,0) t :=
    (hasDerivAt_id' t).prodMk (hasDerivAt_const t y.2)
  exact (((h y.1).differentiable (by simp)).differentiableAt).hasFDerivAt.comp_hasDerivAt t c

theorem Patches.single_time (h : Patches s U d E g)
    (r : ∀ i, ReferenceCell a sensor P T L (Y i) (V i))
    {z j} (m : j ∈ s) (n : g j z ≠ 0) (t) (y : Species.Momentum) :
    timeSlope (mix s g Y) t (z,y) = g j z * dt (Y j) t y := by
  refine ((h.trial r).slope t (z,y)).unique ?_
  have e : (fun s' => eval (mix s g Y) s' (z,y)) =
      fun s' => g j z * value (Y j) s' y := funext fun t' =>
    h.single Y m n _ t' _
  rw [e]
  exact (slope_cell (r j).smooth t y).const_mul _

theorem Patches.zero_time (h : Patches s U d E g)
    (r : ∀ i, ReferenceCell a sensor P T L (Y i) (V i))
    {z} (m : ∀ j ∈ s, g j z = 0) (t) (y : Species.Momentum) :
    timeSlope (mix s g Y) t (z,y) = 0 := by
  refine ((h.trial r).slope t (z,y)).unique ?_
  have e : (fun s' => eval (mix s g Y) s' (z,y)) = fun _ => 0 :=
    funext fun t' => mix_zero m Y _ t' _
  rw [e]
  exact hasDerivAt_const _ _

theorem RadialTrial.slope_cont {χ : Weight} (h : RadialTrial χ) (t : ℝ) :
    Continuous (timeSlope χ t) := by
  let D : Weight := fun i z => fderiv ℝ (χ i) z (1,0,0)
  have c (i) : Continuous (D i) :=
    ((h.smooth i).continuous_fderiv (by simp)).clm_apply continuous_const
  have b (i) : HasCompactSupport (D i) := by
    refine HasCompactSupport.intro ((h.compact i).fderiv ℝ).isCompact ?_
    intro z e
    exact congrArg (fun f : (ℝ × Space × Space) →L[ℝ] ℝ => f (1,0,0))
      (image_eq_zero_of_notMem_tsupport e)
  exact (show Test D from ⟨c,b⟩).eval_cont t

end Resolved.WallPhysical.Fast
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
