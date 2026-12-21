/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularPersistArea
public import PlasmaLean.Design.CircularPersistVariation
public import PlasmaLean.Design.CircularPersistTransport

/-! # Conservation of magnetic flux through the perturbed section -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist
open Metric

theorem weighted_return {V : Set Space} {B : Space → Space} {x : Plane}
    (vac : VacuumField V B) (tr : Travels V B (2*π) x) :
    AnalyticAt ℝ (back B (2*π)) x ∧
    fluxWeight B (back B (2*π) x) * (fderiv ℝ (back B (2*π)) x).det = fluxWeight B x := by
  obtain ⟨an,y,J,y0,yT,j0,jT,sol⟩ := variation two_pi_pos.le vac tr
  refine ⟨an,?_⟩
  let d := fun t => angular t (B (point (t,y t)))
  let G := fun t => d t * (J t).det
  have der (t : ℝ) (ht : t ∈ Icc 0 (2*π)) : HasDerivAt G 0 t := by
    obtain ⟨hu,m,p,dj⟩ := sol t ⟨(neg_nonpos.mpr two_pi_pos.le).trans ht.1,ht.2⟩
    have line : HasFDerivAt (fun x : Plane => (t,x))
        (ContinuousLinearMap.inr ℝ ℝ Plane) (y t) :=
      (hasFDerivAt_const t _).prodMk (hasFDerivAt_id _)
    have eq : fderiv ℝ (speedOf B t) (y t) =
        (fderiv ℝ (Function.uncurry (speedOf B)) (t,y t)).comp (ContinuousLinearMap.inr ℝ ℝ Plane) :=
      ((speed_analytic vac m p).differentiableAt.hasFDerivAt.comp _ line).fderiv
    rw [eq] at dj
    exact FlowVariation.liouville dj (density_deriv vac hu m p)
  have b := (convex_Icc (0:ℝ) (2*π)).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun t ht => (der t ht).hasDerivWithinAt) (C := 0) (by simp)
    (left_mem_Icc.mpr two_pi_pos.le) (right_mem_Icc.mpr two_pi_pos.le)
  rw [zero_mul] at b
  have eq := sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm b (norm_nonneg _)))
  have det : (ContinuousLinearMap.id ℝ Plane).det = 1 := LinearMap.det_id
  rw [yT,jT]
  simpa [det,G,d,point,position,circle,angular,y0,j0,fluxWeight] using eq

end Persist

end PlasmaLean.Circular.Construction.Flow
