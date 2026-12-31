/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastRadialPatches

/-! # Spatial gluing of the homogeneous evolutions -/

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

def mix (s : Finset Space) (g : Space → Space → ℝ)
    (Y : Space → Pulse.Exterior.Profile) : Weight :=
  fun i => ∑ j ∈ s, fun z => g j z.2.1 * Y j i (z.1,z.2.2)

theorem mix_apply (s g Y i t z p) :
    mix s g Y i (t,z,p) = ∑ j ∈ s, g j z * Y j i (t,p) := by
  simp only [mix,Finset.sum_apply]

theorem product_compact {f : Space → ℝ} {v : ℝ × Space → ℝ}
    (b : HasCompactSupport f) (h : HasCompactSupport v) :
    HasCompactSupport (fun z : ℝ × Space × Space => f z.2.1 * v (z.1,z.2.2)) := by
  let J := fun z : Space × ℝ × Space => (z.2.1,z.1,z.2.2)
  have c : Continuous J := by unfold J; fun_prop
  refine HasCompactSupport.intro ((b.isCompact.prod h.isCompact).image c) ?_
  rintro ⟨t,z,p⟩ a
  by_contra n
  exact a ⟨(z,t,p),⟨subset_tsupport _ (left_ne_zero_of_mul n),
    subset_tsupport _ (right_ne_zero_of_mul n)⟩,rfl⟩

theorem Patches.compact (h : Patches s U d E g) (i) (e : i ∈ s) :
    HasCompactSupport (g i) :=
  (isCompact_closedBall i d).of_isClosed_subset (isClosed_tsupport _)
    (fun _ k => ball_subset_closedBall ((h.inside i e) k).2)

theorem Patches.trial (h : Patches s U d E g)
    (r : ∀ i, ReferenceCell a sensor P T L (Y i) (V i)) :
    RadialTrial (mix s g Y) := by
  constructor
  · intro i
    simp only [mix,Finset.sum_fn]
    apply ContDiff.sum
    intro z hz
    exact ((h.smooth z hz).comp (show ContDiff ℝ 1 (fun x : ℝ × Space × Space => x.2.1) by fun_prop)).mul
      (((r z).smooth i).comp
        (show ContDiff ℝ 1 (fun x : ℝ × Space × Space => (x.1,x.2.2)) by fun_prop))
  · intro i
    exact HasCompactSupport.finset_sum fun z hz =>
      product_compact (h.compact z hz) ((r z).compact i)
  intro i t z p u k
  simp only [mix_apply]
  exact Finset.sum_congr rfl fun j _ => by rw [(r j).radial i t p u k]

theorem Patches.single (h : Patches s U d E g) (Y : Space → Pulse.Exterior.Profile)
    {z j} (m : j ∈ s) (n : g j z ≠ 0) (i t p) :
    mix s g Y i (t,z,p) = g j z * Y j i (t,p) := by
  rw [mix_apply,Finset.sum_eq_single_of_mem j m]
  intro k u a
  have l : g k z = 0 := by
    by_contra v
    exact Set.disjoint_left.mp (h.separate u m a) (subset_tsupport _ v) (subset_tsupport _ n)
  simp only [l,zero_mul]

theorem mix_zero {z : Space} (h : ∀ j ∈ s, g j z = 0)
    (Y : Space → Pulse.Exterior.Profile) (i t p) :
    mix s g Y i (t,z,p) = 0 := by
  rw [mix_apply]
  exact Finset.sum_eq_zero fun j u => by simp [h j u]

end Resolved.WallPhysical.Fast
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
