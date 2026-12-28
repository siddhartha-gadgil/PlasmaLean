/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphWallEvolutionPhysical

/-! # Space-time dilation of the fixed-wall wave group -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist.GraphMetric
open PhaseData Frequency CoilControl CoilControl.SmoothBoundary CurvedFace
open scoped RealInnerProductSpace ContDiff
open Fields.QSRank
namespace WallLinear
open WallClose

namespace Dilated

variable {E F R : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    [NormedAddCommGroup R] [InnerProductSpace ℝ R] [CompleteSpace R]
    (J : R →L[ℝ] E) (T : E ≃L[ℝ] F) (L : ℝ)

/-- Displacements are expressed in the reference form domain. Their realization in
the physical mass space has one extra power of length relative to velocities. -/
def place : R →L[ℝ] F := L • (T.toContinuousLinearMap.comp J)

omit [CompleteSpace E] [CompleteSpace F] [CompleteSpace R] in
theorem place_apply (x : R) : place J T L x = L • T (J x) := rfl

/-- In these coordinates the physical stiffness form is
`L³(⟪u,h⟫ - ⟪Ju,Jh⟫)`. Differentiation of the physical momentum is weak, in
the dual of the form domain. -/
structure Solution (x : R) (y : F) (u : ℝ → R) (w : ℝ → F) : Prop where
  u_zero : u 0 = x
  w_zero : w 0 = y
  cu : Continuous u
  cw : Continuous w
  du : ∀ t, HasDerivAt (fun s => place J T L (u s)) (w t) t
  dw : ∀ t, HasDerivAt (fun s => (place J T L).adjoint (w s))
    (L^3 • (-u t + J.adjoint (J (u t)))) t

/-- Conjugate by the velocity pullback and change to physical time. -/
def run (r : WaveGroup J) (t : ℝ) : R × F →L[ℝ] R × F :=
  let P := (ContinuousLinearEquiv.refl ℝ R).prodCongr T
  P.toContinuousLinearMap.comp
    ((r.run (L⁻¹*t)).comp P.symm.toContinuousLinearMap)

omit [CompleteSpace F] in
theorem run_apply (r : WaveGroup J) (t : ℝ) (z : R × F) :
    run J T L r t z =
      let a := r.run (L⁻¹*t) (z.1,T.symm z.2)
      (a.1,T a.2) := rfl

omit [CompleteSpace F] in
theorem start (r : WaveGroup J) (z : R × F) : run J T L r 0 z = z := by
  simp [run_apply,r.start]

omit [CompleteSpace F] in
theorem law (r : WaveGroup J) (s t : ℝ) (z : R × F) :
    run J T L r (s+t) z = run J T L r s (run J T L r t z) := by
  simp [run_apply,mul_add,r.law]

omit [CompleteSpace F] in
theorem continuous (r : WaveGroup J) (z : R × F) :
    Continuous (fun t => run J T L r t z) := by
  have h := (r.continuous (z.1,T.symm z.2)).comp (continuous_const.mul continuous_id :
    Continuous (fun t : ℝ => L⁻¹*t))
  exact h.fst.prodMk (T.continuous.comp h.snd)

variable {J T L} (pl : 0 < L) (m : ∀ x, ‖T x‖^2 = L^3*‖x‖^2)

include m in
omit [CompleteSpace E] [CompleteSpace F] in
theorem scaled_inner (x y : E) : ⟪T x,T y⟫ = L^3 * ⟪x,y⟫ := by
  have a := m (x+y)
  rw [map_add,norm_add_sq_real,norm_add_sq_real,m x,m y] at a
  linarith

include m in
theorem adjoint_place (J : R →L[ℝ] E) (y : E) :
    (place J T L).adjoint (T y) = L^4 • J.adjoint y := by
  apply ext_inner_left ℝ
  intro x
  rw [ContinuousLinearMap.adjoint_inner_right,place_apply,real_inner_smul_left,
    scaled_inner m,real_inner_smul_right,ContinuousLinearMap.adjoint_inner_right]
  ring

private theorem time (t c : ℝ) : HasDerivAt (fun a => c*a) c t := by
  simpa only [mul_one] using (hasDerivAt_id' t).const_mul c

variable {x : R} {y : F} {f : ℝ → R} {g : ℝ → F}

include pl m in
theorem Solution.pull (a : Solution J T L x y f g) :
    Global J x (T.symm y) (fun t => f (L*t)) (fun t => T.symm (g (L*t))) := by
  have h : Continuous (fun t : ℝ => L*t) := continuous_const.mul continuous_id
  refine ⟨by simp [a.u_zero],by simp [a.w_zero],a.cu.comp h,
    T.symm.continuous.comp (a.cw.comp h),?_,?_⟩
  · intro t
    have d := (a.du (L*t)).scomp t (h := fun s => L*s) (time t L)
    have e := T.symm.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t d
    simpa only [Function.comp_def,place_apply,Pi.smul_def,
      ContinuousLinearEquiv.coe_coe,map_smul,ContinuousLinearEquiv.symm_apply_apply,
      inv_smul_smul₀ pl.ne'] using! e.const_smul L⁻¹
  intro t
  have d := (a.dw (L*t)).scomp t (h := fun s => L*s) (time t L)
  have e (w : F) : (place J T L).adjoint w = L^4 • J.adjoint (T.symm w) := by
    rw [← adjoint_place m, T.apply_symm_apply]
  have p (b : R) : (L^4)⁻¹ • L • L^3 • b = b := by
    rw [← mul_smul L (L^3),show L * L^3 = L^4 by ring,inv_smul_smul₀ (pow_ne_zero 4 pl.ne')]
  have w := d.const_smul (L^4)⁻¹
  rw [p] at w
  have k : ((L^4)⁻¹ • ((fun s => (place J T L).adjoint (g s)) ∘ fun s => L*s)) =
      fun s => J.adjoint (T.symm (g (L*s))) := by
    funext s
    rw [Pi.smul_apply,Function.comp_apply,e,inv_smul_smul₀ (pow_ne_zero 4 pl.ne')]
  rw [k] at w
  exact w

include pl m in
theorem push {u : ℝ → R} {v : ℝ → E} (a : Global J x (T.symm y) u v) :
    Solution J T L x y (fun t => u (L⁻¹*t)) (fun t => T (v (L⁻¹*t))) := by
  have h : Continuous (fun t : ℝ => L⁻¹*t) := continuous_const.mul continuous_id
  refine ⟨by simp [a.u_zero],by simp [a.v_zero],a.cu.comp h,
    T.continuous.comp (a.cv.comp h),?_,?_⟩
  · intro t
    have d := (a.du (L⁻¹*t)).scomp t (h := fun s => L⁻¹*s) (time t L⁻¹)
    have e := T.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t d
    simpa only [Function.comp_def,place_apply,Pi.smul_def,
      ContinuousLinearEquiv.coe_coe,map_smul,smul_inv_smul₀ pl.ne'] using! e.const_smul L
  intro t
  have d := (a.dv (L⁻¹*t)).scomp t (h := fun s => L⁻¹*s) (time t L⁻¹)
  have k (b : R) : L^4 • L⁻¹ • b = L^3 • b := by
    rw [pow_succ L 3,mul_smul,smul_inv_smul₀ pl.ne']
  have w := d.const_smul (L^4)
  rw [k] at w
  simp only [adjoint_place m]
  exact w

include pl m in
/-- The physical weak problem characterizes the full conjugated group uniquely,
including for arbitrary rough physical velocities. -/
theorem solve (r : WaveGroup J) :
    Solution J T L x y f g ↔ ∀ t, run J T L r t (x,y) = (f t,g t) := by
  constructor
  · intro a t
    have b := (r.solve _ _ _ _).mp (a.pull pl m) (L⁻¹*t)
    simp only [run_apply,b,mul_inv_cancel_left₀ pl.ne',T.apply_symm_apply]
  intro a
  have b := (r.solve x (T.symm y)
    (fun t => (r.run t (x,T.symm y)).1) (fun t => (r.run t (x,T.symm y)).2)).mpr
    (fun _ => rfl)
  have c : (fun t => (run J T L r t (x,y)).1) = f := funext fun t => congrArg Prod.fst (a t)
  have d : (fun t => (run J T L r t (x,y)).2) = g := funext fun t => congrArg Prod.snd (a t)
  rw [← c,← d]
  exact push pl m b

end Dilated
end WallLinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
