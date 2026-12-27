/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelColumnRotationTrace

/-! # The mixed momentum Hessian and localization of angular kernels -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Column.Change
open Fields MeasureTheory Set Filter Topology Real
open scoped RealInnerProductSpace ContDiff
open AngleTest Rel.Kernel

variable {f k : Space → ℝ} {F : Space → Space → ℝ}

theorem rot_sub_left (d : Differentiable ℝ k) (i : Fin 3) (p q : Space) :
    rot i (fun x => k (x-q)) p = fderiv ℝ k (p-q) (axisVelocity i p) := by
  have a := (orbit_tangent i p).sub_const q
  have x := ((d _).hasFDerivAt.comp_hasDerivAt 0 a).deriv
  simp only [orbit_zero] at x
  exact x

theorem rot_sub_right (d : Differentiable ℝ k) (i : Fin 3) (p q : Space) :
    rot i (fun y => k (p-y)) q = -fderiv ℝ k (p-q) (axisVelocity i q) := by
  have a := (orbit_tangent i q).const_sub p
  have x := ((d _).hasFDerivAt.comp_hasDerivAt 0 a).deriv
  simp only [orbit_zero,map_neg] at x
  exact x

theorem mixed_sub_hessian (c : ContDiff ℝ 2 k) (i j : Fin 3) (p q : Space) :
    rot i (fun x => rot j (fun y => k (x-y)) q) p =
      -fderiv ℝ (fderiv ℝ k) (p-q) (axisVelocity i p) (axisVelocity j q) := by
  have d := (c.fderiv_right (m:=1) (by norm_num)).differentiable one_ne_zero
  have a := (orbit_tangent i p).sub_const q
  have x := (((d _).hasFDerivAt.comp_hasDerivAt 0 a).clm_apply
    (hasDerivAt_const (0:ℝ) (axisVelocity j q))).deriv
  simp only [orbit_zero,map_zero,add_zero] at x
  simp_rw [rot_sub_right (c.differentiable (by norm_num)) j,rot_neg]
  exact congrArg Neg.neg x

/-- For a radial difference kernel, even the pure angular Laplacian
is a mixed Hessian trace. This gives a factor of each momentum and
avoids a separate first-derivative error. -/
theorem lap_sub_hessian (c : ContDiff ℝ 2 k)
    (h : ∀ x y, ‖x‖ = ‖y‖ → k x = k y) (p q : Space) :
    AngleTest.lap (fun x => k (x-q)) p =
      ∑ i, fderiv ℝ (fderiv ℝ k) (p-q) (axisVelocity i p) (axisVelocity i q) := by
  have a := trace_sub h p q
  simp_rw [mixed_sub_hessian c,Finset.sum_neg_distrib] at a
  exact neg_injective a.symm

theorem lap_sub_zero (c : ContDiff ℝ 2 k)
    (h : ∀ x y, ‖x‖ = ‖y‖ → k x = k y) {p q : Space} (h₀ : p-q ∉ tsupport k) :
    AngleTest.lap (fun x => k (x-q)) p = 0 := by
  have a : p-q ∉ tsupport (fderiv ℝ k) := fun h => h₀ (tsupport_fderiv_subset ℝ h)
  simp [lap_sub_hessian c h,fderiv_of_notMem_tsupport ℝ a]

theorem rot_sub_zero (d : Differentiable ℝ k)
    (i : Fin 3) {p q : Space} (h₀ : p-q ∉ tsupport k) :
    rot i (fun x => k (x-q)) p = 0 := by
  simp [rot_sub_left d,fderiv_of_notMem_tsupport ℝ h₀]

theorem compact_sub_left (s : HasCompactSupport k) (q : Space) :
    HasCompactSupport (fun p => k (p-q)) :=
  s.comp_homeomorph (Homeomorph.subRight q)

theorem compact_sub_right (s : HasCompactSupport k) (p : Space) :
    HasCompactSupport (fun q => k (p-q)) :=
  s.comp_homeomorph (Homeomorph.subLeft p)

theorem rot_compact (d : Differentiable ℝ f) (s : HasCompactSupport f) (i : Fin 3) :
    HasCompactSupport (rot i f) := by
  apply HasCompactSupport.intro s.isCompact
  intro p hp
  simp [rot_fderiv d,fderiv_of_notMem_tsupport ℝ hp]

theorem lap_compact (c : ContDiff ℝ 2 f) (s : HasCompactSupport f) :
    HasCompactSupport (AngleTest.lap f) := by
  have d := c.differentiable (by norm_num)
  have c' : ContDiff ℝ (1+1) f := by simpa only [one_add_one_eq_two] using c
  rw [funext (lap_eq f)]
  have u (i : Fin 3) : HasCompactSupport (rot i (rot i f)) :=
    rot_compact ((rot_smooth c' i).differentiable one_ne_zero) (rot_compact d s i) i
  simp only [Fin.sum_univ_three]
  exact ((u 0).add (u 1)).add (u 2)

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Column.Change
