/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularLaunchSource

/-! # Compact C¹ phase tests and the launch derivative -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace

open Layer
namespace Matched

open Flight Flight.Species Kernel
open Rel.Mild Rel.Mild.Pulse
open RelJump
open scoped Classical
namespace Resolved.Angular

open Bath (Turn turn angularFactor angularStep turnLinear)

variable {F G : Phase → ℝ} {e R A B : ℝ} {D H I : Space → Space}


structure TestProfile (F : Phase → ℝ) : Prop where
  smooth : ∀ i, ContDiff ℝ 1 (slot F i)
  compact : HasCompactSupport F

theorem TestProfile.continuous (a : TestProfile F) : Continuous F :=
  phase_continuous fun i => (a.smooth i).continuous

theorem TestProfile.mem (a : TestProfile F) : MemLp F 2 ν :=
  a.continuous.memLp_of_hasCompactSupport a.compact

theorem TestProfile.derivative_cont (a : TestProfile F) :
    Continuous (derivative F) := derivative_continuous a.smooth

theorem TestProfile.derivative_compact (a : TestProfile F) :
    HasCompactSupport (derivative F) :=
  HasCompactSupport.intro a.compact.isCompact fun _ h =>
    derivative_outside (isClosed_tsupport _) (fun _ => image_eq_zero_of_notMem_tsupport) h

theorem TestProfile.derivative_mem (a : TestProfile F) : MemLp (derivative F) 2 ν :=
  a.derivative_cont.memLp_of_hasCompactSupport a.derivative_compact

theorem TestProfile.cylinder (a : TestProfile F) :
    ∃ A R : ℝ, ∀ z ∉ Angular.cylinder A R, F z = 0 ∧ derivative F z = 0 := by
  obtain ⟨A,h⟩ := (a.compact.isCompact.image continuous_fst).isBounded.subset_closedBall
    (0:Space)
  obtain ⟨R,j⟩ := (a.compact.isCompact.image continuous_snd.snd).isBounded.subset_closedBall
    (0:Space)
  have c (z : Phase) (v : z ∉ Angular.cylinder A R) : F z = 0 := by
    by_contra e
    have i := subset_tsupport _ e
    exact v ⟨h ⟨z,i,rfl⟩,mem_univ _,j ⟨z,i,rfl⟩⟩
  exact ⟨A,R,fun z hz => ⟨c z hz,derivative_outside
    (cylinder_compact A R).isClosed c hz⟩⟩

theorem TestProfile.peak (a : TestProfile F) :
    ∃ B ≥ (0:ℝ), ∀ z, ‖derivative F z‖ ≤ B := by
  obtain ⟨B,b⟩ := a.derivative_compact.exists_bound_of_continuous a.derivative_cont
  exact ⟨B,(norm_nonneg _).trans (b (0,0,0)),b⟩

variable {a : Preparation} {c q C K : ℝ} {Ω : Set Space}
  {x : Zone a c 1} {W : Data}
  (l : SpatialLaunch x q R C K Ω W)

include l

theorem launch_test : TestProfile (launch x q W) :=
  ⟨fun i => (l.smooth i).smooth.of_le (by simp),l.compact⟩

theorem angular_test {α : Fin 6 → ℝ} (p : ∀ i, 0 ≤ α i) {s : ℝ} (hs : 0 < s) :
    TestProfile (angular x q W (fun i r => α i / r^3) s) := by
  obtain ⟨A,_,h⟩ := angular_cylinder l
  exact ⟨angular_slot l p hs,HasCompactSupport.intro
    (cylinder_compact A R) fun z hz => (h _ _ z hz).1⟩

end Resolved.Angular

end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
