/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelColumnAverageAngular

/-! # Rotation covariance of the angular diffusion operator -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Column.Sheet
open Fields MeasureTheory Set Filter Topology Real
open scoped RealInnerProductSpace ContDiff
open AngleTest Rel.Kernel
open Change

variable (R : Space ≃ₗᵢ[ℝ] Space) (proper : ∀ u v, R (cross u v) = cross (R u) (R v))
    {f : Space → ℝ}

private def basis (i : Fin 3) : Space := EuclideanSpace.single i 1

private theorem rows (j k : Fin 3) :
    ∑ i, R (basis i) j * R (basis i) k = if j=k then 1 else 0 := by
  have r (i j) : R (basis i) j = R.symm (basis j) i := by
    have h := R.inner_map_map (basis i) (R.symm (basis j))
    rw [R.apply_symm_apply] at h
    simpa [basis,EuclideanSpace.inner_single_left,EuclideanSpace.inner_single_right] using h
  simp_rw [r]
  have h := R.symm.inner_map_map (basis k) (basis j)
  rw [PiLp.inner_apply] at h
  simpa [Real.inner_apply,basis,EuclideanSpace.inner_single_left,eq_comm] using h

private theorem axis_basis (i : Fin 3) (x : Space) :
    axisVelocity i x = cross (basis i) x := by
  ext j
  fin_cases i <;> fin_cases j <;>
    simp [basis,axisVelocity,cross,cross_apply]

private theorem axis_sum (x p : Space) :
    cross x p = ∑ j, x j • axisVelocity j p := by
  ext j
  fin_cases j <;> simp [Fin.sum_univ_succ,axisVelocity,cross,cross_apply] <;> ring

include proper in
private theorem rot_map (c : ContDiff ℝ ∞ f) (i : Fin 3) (p : Space) :
    rot i (fun x => f (R x)) p = ∑ j, R (basis i) j * rot j f (R p) := by
  have d := c.differentiable (by simp)
  erw [rot_fderiv (d.comp R.differentiable)]
  erw [((d (R p)).hasFDerivAt.comp p R.toContinuousLinearEquiv.hasFDerivAt).fderiv]
  change fderiv ℝ f (R p) (R (axisVelocity i p)) = _
  rw [axis_basis,proper,axis_sum,map_sum]
  simp_rw [map_smul,smul_eq_mul,rot_fderiv d]


include proper in
private theorem second_map (c : ContDiff ℝ ∞ f) (i : Fin 3) (p : Space) :
    rot i (rot i (fun x => f (R x))) p =
    ∑ j, ∑ k, (R (basis i) j * R (basis i) k) * rot k (rot j f) (R p) := by
  let G := fun j x => rot j f (R x)
  have s (j) : ContDiff ℝ ∞ (rot j f) := rot_smooth (n:=∞) (by simpa using c) j
  have d (j) : Differentiable ℝ (G j) :=
    ((s j).differentiable (by simp)).comp R.differentiable
  have a := HasFDerivAt.fun_sum (u:=Finset.univ) (fun j _ =>
    ((d j p).hasFDerivAt.const_mul (R (basis i) j)))
  rw [show rot i (fun x => f (R x)) = _ from funext (rot_map R proper c i)]
  erw [rot_fderiv (by exact fun y => (HasFDerivAt.fun_sum (u:=Finset.univ) (fun j _ =>
    ((d j y).hasFDerivAt.const_mul (R (basis i) j)))).differentiableAt) i p,a.fderiv]
  rw [sum_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  change R (basis i) j * fderiv ℝ (G j) p (axisVelocity i p) = _
  rw [← rot_fderiv (d j)]
  unfold G
  rw [rot_map R proper (s j),Finset.mul_sum]
  simp_rw [mul_assoc]

include proper in
theorem lap_rotate (c : ContDiff ℝ ∞ f) (p : Space) :
    AngleTest.lap (fun x => f (R x)) p = AngleTest.lap f (R p) := by
  rw [lap_eq,lap_eq]
  simp_rw [second_map R proper c]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_mul,rows R]
  simp

include proper in
theorem lap_angular {F : Y → ℝ} (c : ContDiff ℝ ∞ F) (z : ℝ) (p : Space) :
    AngleTest.lap (fun x => F (z,R x)) p = Change.angular F (z,R p) := by
  rw [Change.angular_eq c]
  exact lap_rotate R proper (f:=fun x => F (z,x)) (c.comp (contDiff_const.prodMk contDiff_id)) p

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Column.Sheet
