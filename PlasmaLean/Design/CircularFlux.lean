/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularFlow

/-! # Conservation of cylindrical magnetic flux

The time coordinate is toroidal angle. The section density is the
azimuthal component of the vacuum field, and the transverse fluxes
carry the cylindrical radius as Jacobian.
-/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Vacuum PolynomialField Real Design.RationalStellarator Harmonic Axis

/-- Magnetic flux per unit section area. -/
def density (p : Poly) (t x y : ℝ) := angular t (target p (position t x y))

/-- Radial flux per unit angle and height. -/
def fluxX (p : Poly) (t x y : ℝ) := (1+x)*radial t (target p (position t x y))

/-- Vertical flux per unit angle and radius. -/
def fluxY (p : Poly) (t x y : ℝ) := (1+x)*target p (position t x y) 2

theorem position_mem (t x y : ℝ) (hx : 0 < 1+x) : position t x y ∈ domain := by
  change 0 < r2 (position t x y)
  have h : r2 (position t x y) = (1+x)^2 := by
    simp [r2,position,circle,coordVec]
    linear_combination (1+x)^2 * sin_sq_add_cos_sq t
  rw [h]
  positivity

/-- Joint regularity of the three cylindrical flux components. -/
theorem flux_smooth {p : Poly} (hh : IsHarmonic p) (t x y : ℝ) (hx : 0 < 1+x) :
    ContDiffAt ℝ 1 (fun w : ℝ × Plane => density p w.1 w.2.1 w.2.2) (t,x,y) ∧
    ContDiffAt ℝ 1 (fun w : ℝ × Plane => fluxX p w.1 w.2.1 w.2.2) (t,x,y) ∧
    ContDiffAt ℝ 1 (fun w : ℝ × Plane => fluxY p w.1 w.2.1 w.2.2) (t,x,y) := by
  have h : VacuumField domain (target p) := PolynomialField.toroidal_vacuum 2 p hh
  have hf : ContDiffAt ℝ 2 (fun w : ℝ × Plane => target p (position w.1 w.2.1 w.2.2)) (t,x,y) :=
    (h.contDiffOn.contDiffAt (h.isOpen.mem_nhds (position_mem t x y hx))).comp
      (f := fun w : ℝ × Plane => position w.1 w.2.1 w.2.2) (t,x,y)
      (by unfold position circle; fun_prop)
  have hg : ContDiffAt ℝ 1 (fun w : ℝ × Plane => target p (position w.1 w.2.1 w.2.2)) (t,x,y) :=
    hf.of_le (by norm_num)
  have co (i : Fin 3) := (contDiffAt_piLp 2).mp hg i
  have c : ContDiffAt ℝ 1 (fun w : ℝ × Plane => cos w.1) (t,x,y) := by fun_prop
  have s : ContDiffAt ℝ 1 (fun w : ℝ × Plane => sin w.1) (t,x,y) := by fun_prop
  have r : ContDiffAt ℝ 1 (fun w : ℝ × Plane => 1+w.2.1) (t,x,y) := by fun_prop
  exact ⟨(s.neg.mul (co 0)).add (c.mul (co 1)),
    r.mul ((c.mul (co 0)).add (s.mul (co 1))),r.mul (co 2)⟩

private theorem radial_trace (t : ℝ) (L : Euclid3 →L[ℝ] Euclid3) :
    radial t (L (circle t)) + angular t (L (tangent t)) + L (coordVec 2) 2 = divOp L := by
  simp only [radial,angular,tangent,circle,map_add,map_smul,PiLp.add_apply,
    PiLp.smul_apply,smul_eq_mul,divOp_apply]
  linear_combination (L (coordVec 0) 0 + L (coordVec 1) 1) * sin_sq_add_cos_sq t

/-- Exact continuity equation away from the cylindrical singularity. -/
theorem continuity_equation {p : Poly} (hh : IsHarmonic p) (t x y : ℝ) (hx : 0 < 1+x) :
    deriv (fun s => density p s x y) t + deriv (fun u => fluxX p t u y) x +
      deriv (fun v => fluxY p t x v) y = 0 := by
  have h : VacuumField domain (target p) := PolynomialField.toroidal_vacuum 2 p hh
  have hm := position_mem t x y hx
  let L := fderiv ℝ (target p) (position t x y)
  have hd : HasFDerivAt (target p) L (position t x y) :=
    ((h.contDiffOn.contDiffAt (h.isOpen.mem_nhds hm)).differentiableAt (by norm_num)).hasFDerivAt
  have coord (i : Fin 3) : HasFDerivAt (fun z => target p z i)
      ((EuclideanSpace.proj i : Euclid3 →L[ℝ] ℝ).comp L) (position t x y) :=
    (EuclideanSpace.proj i : Euclid3 →L[ℝ] ℝ).hasFDerivAt.comp _ hd
  have ht : HasDerivAt (fun s => position s x y) ((1+x) • tangent t) t :=
    ((circle_deriv t).const_smul (1+x)).add_const (y • coordVec 2)
  have hr : HasDerivAt (fun u => position t u y) (circle t) x := by
    simpa only [one_smul] using! (((hasDerivAt_id' x).const_add 1).smul_const (circle t)).add_const
      (y • coordVec 2)
  have hz : HasDerivAt (fun v => position t x v) (coordVec 2) y := by
    simpa only [one_smul] using! ((hasDerivAt_id' y).smul_const (coordVec 2)).const_add
      ((1+x) • circle t)
  have dt := ((hasDerivAt_sin t).neg.fun_mul ((coord 0).comp_hasDerivAt t ht)).fun_add
    ((hasDerivAt_cos t).fun_mul ((coord 1).comp_hasDerivAt t ht))
  have dx := ((hasDerivAt_id' x).const_add 1).fun_mul
    ((((coord 0).comp_hasDerivAt x hr).const_mul (cos t)).fun_add
      (((coord 1).comp_hasDerivAt x hr).const_mul (sin t)))
  have dy := ((coord 2).comp_hasDerivAt y hz).const_mul (1+x)
  have trace := (radial_trace t L).trans (h.div_eq_zero _ hm)
  unfold radial angular at trace
  unfold density fluxX fluxY radial angular
  simp only [Function.comp_apply,Pi.neg_apply] at dt dx dy
  rw [dt.deriv,dx.deriv,dy.deriv]
  have pr (i : Fin 3) (v : Euclid3) : (EuclideanSpace.proj i : Euclid3 →L[ℝ] ℝ) v = v i := rfl
  simp only [ContinuousLinearMap.comp_apply,map_smul,smul_eq_mul,pr]
  linear_combination (1+x)*trace

end PlasmaLean.Circular.Construction.Flow
