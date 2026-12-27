/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelColumnRotation

/-! # Smoothness of angular derivatives in both momentum variables -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Column.Change
open Fields MeasureTheory Set Filter Topology Real
open scoped RealInnerProductSpace ContDiff
open AngleTest Rel.Kernel

variable {f k : Space → ℝ} {F : Space → Space → ℝ}

theorem rot_left_fderiv (d : Differentiable ℝ (Function.uncurry F))
    (i : Fin 3) (p q : Space) :
    rot i (fun x => F x q) p =
      fderiv ℝ (Function.uncurry F) (p,q) (axisVelocity i p,0) := by
  have a := (orbit_tangent i p).prodMk (hasDerivAt_const (0:ℝ) q)
  have e := ((d _).hasFDerivAt.comp_hasDerivAt 0 a).deriv
  simp only [orbit_zero] at e
  exact e

theorem rot_right_fderiv (d : Differentiable ℝ (Function.uncurry F))
    (i : Fin 3) (p q : Space) :
    rot i (F p) q = fderiv ℝ (Function.uncurry F) (p,q) (0,axisVelocity i q) := by
  have a := (hasDerivAt_const (0:ℝ) p).prodMk (orbit_tangent i q)
  have e := ((d _).hasFDerivAt.comp_hasDerivAt 0 a).deriv
  simp only [orbit_zero] at e
  exact e

variable {n : ℕ∞ω}

theorem axisVelocity_smooth (i : Fin 3) : ContDiff ℝ n (axisVelocity i) := by
  rw [contDiff_euclidean]
  intro j
  fin_cases i <;> fin_cases j <;> simp [axisVelocity] <;> fun_prop

theorem rot_smooth (c : ContDiff ℝ (n+1) f) (i : Fin 3) :
    ContDiff ℝ n (rot i f) := by
  rw [funext (rot_fderiv (c.differentiable (by simp)) i)]
  exact (c.fderiv_right le_rfl).clm_apply (axisVelocity_smooth i)

theorem rot_left_smooth (c : ContDiff ℝ (n+1) (Function.uncurry F)) (i : Fin 3) :
    ContDiff ℝ n (Function.uncurry (fun p q => rot i (fun x => F x q) p)) := by
  simp only [rot_left_fderiv (c.differentiable (by simp))]
  exact (c.fderiv_right le_rfl).clm_apply
    (((axisVelocity_smooth i).comp contDiff_fst).prodMk contDiff_const)

theorem rot_right_smooth (c : ContDiff ℝ (n+1) (Function.uncurry F)) (i : Fin 3) :
    ContDiff ℝ n (Function.uncurry (fun p q => rot i (F p) q)) := by
  simp only [rot_right_fderiv (c.differentiable (by simp))]
  exact (c.fderiv_right le_rfl).clm_apply
    (contDiff_const.prodMk ((axisVelocity_smooth i).comp contDiff_snd))

theorem mixed_smooth (c : ContDiff ℝ (n+1+1) (Function.uncurry F)) (i j : Fin 3) :
    ContDiff ℝ n (Function.uncurry (fun p q => rot i (fun x => rot j (F x) q) p)) :=
  rot_left_smooth (rot_right_smooth c j) i

theorem lap_left_smooth (c : ContDiff ℝ (n+1+1) (Function.uncurry F)) :
    ContDiff ℝ n (Function.uncurry (fun p q => AngleTest.lap (fun x => F x q) p)) := by
  simp only [lap_eq]
  exact ContDiff.sum (fun i _ => rot_left_smooth (rot_left_smooth c i) i)

theorem lap_right_smooth (c : ContDiff ℝ (n+1+1) (Function.uncurry F)) :
    ContDiff ℝ n (Function.uncurry (fun p q => AngleTest.lap (F p) q)) := by
  simp only [lap_eq]
  exact ContDiff.sum (fun i _ => rot_right_smooth (rot_right_smooth c i) i)

theorem sub_smooth (c : ContDiff ℝ n k) :
    ContDiff ℝ n (Function.uncurry (fun p q => k (p-q))) :=
  c.comp (contDiff_fst.sub contDiff_snd)

theorem rot_sub_smooth (c : ContDiff ℝ (n+1) k) (i : Fin 3) :
    ContDiff ℝ n (fun z : Space × Space => rot i (fun x => k (x-z.2)) z.1) :=
  rot_left_smooth (sub_smooth c) i

theorem lap_sub_smooth (c : ContDiff ℝ (n+1+1) k) :
    ContDiff ℝ n (fun z : Space × Space => AngleTest.lap (fun x => k (x-z.2)) z.1) :=
  lap_left_smooth (sub_smooth c)

theorem lap_sub_cont (c : ContDiff ℝ 2 k) :
    Continuous (fun z : Space × Space => AngleTest.lap (fun x => k (x-z.2)) z.1) :=
  (lap_sub_smooth (n:=0) (by simpa only [zero_add,one_add_one_eq_two] using c)).continuous

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Column.Change
