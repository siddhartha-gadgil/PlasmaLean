/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelColumnRotationSmooth

/-! # Mixed angular derivatives and the angular diffusion of a momentum difference -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Column.Change
open Fields MeasureTheory Set Filter Topology Real
open scoped RealInnerProductSpace ContDiff
open AngleTest Rel.Kernel

variable {f k : Space → ℝ} {F : Space → Space → ℝ}

/-- Mixed rotations see only the mixed Hessian because the two
infinitesimal velocities live in separate momentum variables. -/
theorem mixed_left (c : ContDiff ℝ 2 (Function.uncurry F))
    (i j : Fin 3) (p q : Space) :
    rot i (fun x => rot j (F x) q) p =
      fderiv ℝ (fderiv ℝ (Function.uncurry F)) (p,q) (axisVelocity i p,0)
        (0,axisVelocity j q) := by
  have d := (c.fderiv_right (m:=1) (by norm_num)).differentiable one_ne_zero
  have a := (orbit_tangent i p).prodMk (hasDerivAt_const (0:ℝ) q)
  have u := (((d _).hasFDerivAt.comp_hasDerivAt 0 a).clm_apply
    (hasDerivAt_const (0:ℝ) ((0,axisVelocity j q) : Space × Space))).deriv
  simp only [orbit_zero,map_zero,add_zero] at u
  simp_rw [rot_right_fderiv (c.differentiable (by norm_num)) j]
  exact u

theorem mixed_right (c : ContDiff ℝ 2 (Function.uncurry F))
    (i j : Fin 3) (p q : Space) :
    rot j (fun y => rot i (fun x => F x y) p) q =
      fderiv ℝ (fderiv ℝ (Function.uncurry F)) (p,q) (0,axisVelocity j q)
        (axisVelocity i p,0) := by
  have d := (c.fderiv_right (m:=1) (by norm_num)).differentiable one_ne_zero
  have a := (hasDerivAt_const (0:ℝ) p).prodMk (orbit_tangent j q)
  have u := (((d _).hasFDerivAt.comp_hasDerivAt 0 a).clm_apply
    (hasDerivAt_const (0:ℝ) ((axisVelocity i p,0) : Space × Space))).deriv
  simp only [orbit_zero,map_zero,add_zero] at u
  simp_rw [rot_left_fderiv (c.differentiable (by norm_num)) i]
  exact u

theorem mixed_comm (c : ContDiff ℝ 2 (Function.uncurry F))
    (i j : Fin 3) (p q : Space) :
    rot i (fun x => rot j (F x) q) p = rot j (fun y => rot i (fun x => F x y) p) q := by
  rw [mixed_left c,mixed_right c]
  exact (c.contDiffAt.isSymmSndFDerivAt (by simp)).eq _ _

/-- Simultaneous rotation of both momentum variables about the same axis. -/
def diagonal (i : Fin 3) (F : Space → Space → ℝ) (p q : Space) :=
  deriv (fun s => F (AngleTest.orbit i p s) (AngleTest.orbit i q s)) 0

theorem diagonal_sub (k : Space → ℝ) (i : Fin 3) (p q : Space) :
    diagonal i (fun x y => k (x-y)) p q = rot i k (p-q) := by
  simp only [diagonal,orbit_sub]
  rfl

theorem diagonal_eq (d : Differentiable ℝ (Function.uncurry F))
    (i : Fin 3) (p q : Space) :
    diagonal i F p q = rot i (fun x => F x q) p + rot i (F p) q := by
  have a := (orbit_tangent i p).prodMk (orbit_tangent i q)
  have e := ((d _).hasFDerivAt.comp_hasDerivAt 0 a).deriv
  simp only [orbit_zero] at e
  rw [rot_left_fderiv d,rot_right_fderiv d,← map_add]
  simp only [Prod.mk_add_mk,zero_add,add_zero]
  exact e

theorem diagonal_rot_sub (d : Differentiable ℝ k) (i : Fin 3) (p q : Space) :
    rot i (fun x => k (x-q)) p + rot i (fun y => k (p-y)) q = rot i k (p-q) := by
  have e : Differentiable ℝ (Function.uncurry (fun x y => k (x-y))) :=
    d.comp (differentiable_fst.sub differentiable_snd)
  exact (diagonal_eq e i p q).symm.trans (diagonal_sub k i p q)

theorem diagonal_twice_sub (k : Space → ℝ) (i : Fin 3) (p q : Space) :
    diagonal i (diagonal i (fun x y => k (x-y))) p q = rot i (rot i k) (p-q) := by
  have h : diagonal i (fun x y => k (x-y)) = fun x y => rot i k (x-y) :=
    funext fun x => funext (diagonal_sub k i x)
  rw [h,diagonal_sub]

theorem diagonal_lap_sub (k : Space → ℝ) (p q : Space) :
    (∑ i, diagonal i (diagonal i (fun x y => k (x-y))) p q) = AngleTest.lap k (p-q) := by
  simp_rw [diagonal_twice_sub,lap_eq]

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Column.Change
