/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelColumnField

/-! # The projected forcing equals the physical smoothed current in the planar region -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild
open Fields MeasureTheory Set Filter Topology

open Metric Real
open scoped NNReal


open scoped Interval


open MaxwellGroup Flight Flight.Species
open scoped ENNReal

namespace Column

open Metric
open scoped RealInnerProductSpace ContDiff

open MaxwellGroup.Kernel

variable {k : MaxwellGroup.Kernel} {n : Space} {b W h : ℝ} {J : Current}

/-- This hypothesis is separately almost everywhere for each translation. -/
def Flat (n : Space) (b : ℝ) (J : Current) :=
  ∀ y : Space, ⟪y,n⟫ = 0 → ‖y‖ ≤ 2*b →
    ∀ᵐ x, x ∈ closedBall (0:Space) (b+2) → J (x+y) = J x

theorem normal_offset (e : ‖n‖ = 1) (x : Space) :
    ⟪foot n x-x,n⟫ = 0 ∧ ‖foot n x-x‖ ≤ 2*‖x‖ := by
  constructor
  · rw [inner_sub_left,foot,real_inner_smul_left,real_inner_self_eq_norm_sq,e,one_pow,
      mul_one,sub_self]
  exact (norm_sub_le ..).trans (by linarith [foot_bound e x])

theorem Flat.line_eq (d : Flat n b J) (e : ‖n‖ = 1) (unit : k.UnitAt h) (small : h ≤ 1)
    {x : Space} (v : x ∈ closedBall 0 b) :
    line k n J x = k.observe (k.source J) x := by
  let y := foot n x - x
  obtain ⟨a,l⟩ := normal_offset e x
  have r := d y a (l.trans (mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.mp v)
    (by positivity)))
  have j : ∀ᵐ z, z ∈ ball (0:Space) (b+1+1) → relocated (-y) J z = J z := by
    filter_upwards [r,relocated_ae (-y) J] with z v a k
    rw [a,sub_neg_eq_add]
    exact v (closedBall_subset_closedBall (by linarith : b+1+1 ≤ b+2) (ball_subset_closedBall k))
  have f : Invariant y (b+1) (k.source J) := by
    rw [invariant_iff,moved_source]
    apply MaxwellGroup.local_eq
    filter_upwards [k.source_ae (relocated (-y) J),k.source_ae J] with z q w o
    rw [q,w]
    exact average_eq j unit small (ball_subset_closedBall o)
  have g := f.observe unit small v
  rw [show x+y = foot n x by unfold y; abel] at g
  exact g

theorem Flat.project_eq (d : Flat n b J) (e : ‖n‖ = 1) (unit : k.UnitAt h) (small : h ≤ 1)
    (pw : b ≤ W) :
    ∀ᵐ x, x ∈ closedBall (0:Space) b → project k n W J x = k.blend (k.source J) x := by
  filter_upwards [project_ae k n W J,k.blend_observe (k.source J)] with x l a o
  rw [l,indicator_of_mem (closedBall_subset_closedBall pw o),a,d.line_eq e unit small o]

theorem Flat.drive_eq (d : Flat n (b+1) J) (e : ‖n‖ = 1) (unit : k.UnitAt h) (small : h ≤ 1)
    (pw : b+1 ≤ W) :
    localization 0 b (k.source (project k n W J)) =
      localization 0 b (k.blend (k.blend (k.source J))) := by
  exact local_source unit small ((d.project_eq e unit small pw).mono
    (fun _ v h => v (ball_subset_closedBall h)))

end Column

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild
