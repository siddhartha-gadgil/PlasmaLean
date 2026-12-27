/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelColumnModel
public import PlasmaLean.Design.CircularMovingGraphMaxwellSmoothMove
public import PlasmaLean.Design.CircularMovingGraphMaxwellSmoothStability
public import PlasmaLean.Design.CircularMovingGraphMaxwellSmoothMagnetic
public import PlasmaLean.Design.CircularMovingGraphMaxwellSmoothRestrict

/-! # Finite propagation of translation symmetry for the projected Maxwell source -/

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

variable {k : MaxwellGroup.Kernel} {n y : Space} {R W h : ℝ}

/-- Agreement on the overlap, with no requirement on the extension outside it. -/
def Invariant (y : Space) (R : ℝ) (U : MaxwellGroup.State) : Prop :=
  ∀ᵐ x, x ∈ ball 0 R → U (x+y) = U x

theorem invariant_iff {U : MaxwellGroup.State} :
    Invariant y R U ↔ localization 0 R (moved (-y) U - U) = 0 := by
  constructor
  · intro j
    apply MaxwellGroup.local_eq
    filter_upwards [moved_ae (-y) U,j] with x e a b
    rw [e,sub_neg_eq_add,a b]
  intro j
  rw [map_sub,sub_eq_zero] at j
  filter_upwards [local_id 0 R U,local_id 0 R (moved (-y) U),moved_ae (-y) U] with x a b c d
  rw [j] at b
  rw [c,sub_neg_eq_add] at b
  exact (b d).trans (a d).symm

theorem average_eq {F G : Space → MaxwellGroup.Fiber}
    (eq : ∀ᵐ z, z ∈ ball 0 (R+1) → F z = G z)
    (p : k.UnitAt h) (l : h ≤ 1) {x : Space} (hx : x ∈ closedBall 0 R) :
    (∫ z, k.f (x-z) • F z) = ∫ z, k.f (x-z) • G z := by
  apply integral_congr_ae
  filter_upwards [eq] with z e
  by_cases d : h ≤ ‖x-z‖
  · rw [p.radius _ d,zero_smul,zero_smul]
  have u : dist z x < h := by rw [dist_comm,dist_eq_norm]; exact lt_of_not_ge d
  rw [e (mem_ball.mpr ((dist_triangle _ x _).trans_lt (by linarith [mem_closedBall.mp hx])))]

theorem Invariant.observe {U : MaxwellGroup.State} (e : Invariant y (R+1) U)
    (p : k.UnitAt h) (l : h ≤ 1) {x : Space} (hx : x ∈ closedBall 0 R) :
    k.observe U (x+y) = k.observe U x := by
  rw [← sub_neg_eq_add x y,← moved_observe]
  apply average_eq _ p l hx
  filter_upwards [moved_ae (-y) U,e] with z a b c
  rw [a,sub_neg_eq_add,b c]

theorem project_shift (k : MaxwellGroup.Kernel) (e : ⟪y,n⟫ = 0) (d : R + ‖y‖ ≤ W)
    (J : Current) :
    ∀ᵐ x, x ∈ ball 0 R → relocated (-y) (project k n W J) x = project k n W J x := by
  filter_upwards [relocated_ae (-y) (project k n W J),project_ae k n W J,
    (measurePreserving_sub_right volume (-y)).quasiMeasurePreserving.ae
      (project_ae k n W J)] with x a b c l
  have z : ‖x‖ ≤ R := (mem_ball_zero_iff.mp l).le
  have p : x ∈ closedBall 0 W :=
    mem_closedBall_zero_iff.mpr (z.trans ((le_add_of_nonneg_right (norm_nonneg _)).trans d))
  have q : x+y ∈ closedBall 0 W :=
    mem_closedBall_zero_iff.mpr ((norm_add_le ..).trans ((add_le_add_left z _).trans d))
  change project k n W J (x - -y) = _ at c
  rw [a,c,b,sub_neg_eq_add,indicator_of_mem p,indicator_of_mem q,line,line,foot_shift e]

theorem source_shift (p : k.UnitAt h) (l : h ≤ 1) (e : ⟪y,n⟫ = 0) (d : R+1 + ‖y‖ ≤ W)
    (J : Current) : Invariant y R (k.source (project k n W J)) := by
  rw [invariant_iff,moved_source]
  apply MaxwellGroup.local_eq
  filter_upwards [k.source_ae (relocated (-y) (project k n W J)),
    k.source_ae (project k n W J)] with x a b hx
  rw [a,b]
  exact average_eq (project_shift k e d J) p l (ball_subset_closedBall hx)

end Column

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild
