/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphInteriorDynamics
public import PlasmaLean.Design.CircularPersistAction

/-! # Magnetic action of contractible launch loops -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

open PhaseData Stress Metric Persist

namespace Persist

variable {A B : Plane → ℝ} {U V : Plane → Plane}

/-- The two parametrizations may use different primitives and different
period conventions, provided their pulled forms are periodic. -/
theorem action_transfer
    (pu : Function.Periodic (coeff A U (0,1)) ((2*π,0) : Plane))
    (pv : Function.Periodic (coeff B V (0,1)) ((2*π,0) : Plane))
    (u : ∀ q ∈ cell, ContDiffAt ℝ 2 U q) (v : ∀ q ∈ cell, ContDiffAt ℝ 2 V q)
    (a : ∀ q ∈ cell, ContDiffAt ℝ 1 A (U q)) (b : ∀ q ∈ cell, ContDiffAt ℝ 1 B (V q))
    (law : ∀ q ∈ cell, fderiv ℝ A (U q) (0,1) * (fderiv ℝ U q).det =
      fderiv ℝ B (V q) (0,1) * (fderiv ℝ V q).det) :
    action A (fun t => U (t,1)) - action B (fun t => V (t,1)) =
    action A (fun t => U (t,0)) - action B (fun t => V (t,0)) := by
  let F := fun e => coeff A U e - coeff B V e
  have c (e) (q) (m : q ∈ cell) : ContDiffAt ℝ 1 (F e) q :=
    (coeff_smooth (a q m) (u q m) e).sub (coeff_smooth (b q m) (v q m) e)
  have eq (q) (m : q ∈ cell) : fderiv ℝ (F (1,0)) q (0,1) = fderiv ℝ (F (0,1)) q (1,0) := by
    have d (e) := ((coeff_smooth (a q m) (u q m) e).differentiableAt one_ne_zero).hasFDerivAt.sub
      ((coeff_smooth (b q m) (v q m) e).differentiableAt one_ne_zero).hasFDerivAt
    unfold F
    rw [(d _).fderiv,(d _).fderiv]
    simp only [sub_apply]
    linarith [coeff_curl (a q m) (u q m),coeff_curl (b q m) (v q m),law q m]
  have p (s : ℝ) (_ : s ∈ Icc (0:ℝ) 1) : F (0,1) (2*π,s) = F (0,1) (0,s) := by
    simpa [F] using (pu.sub pv) (0,s)
  have h := rectangle (c _) (c _) eq p
  have e {s} (hs : s ∈ Icc (0:ℝ) 1) := coeff_edge hs u a
  have g {s} (hs : s ∈ Icc (0:ℝ) 1) := coeff_edge hs v b
  simp only [F,Pi.sub_apply] at h
  have l := left_mem_Icc.mpr (zero_le_one : (0:ℝ) ≤ 1)
  have r := right_mem_Icc.mpr (zero_le_one : (0:ℝ) ≤ 1)
  rw [intervalIntegral.integral_sub (e r).1 (g r).1,intervalIntegral.integral_sub (e l).1 (g l).1,
    (e r).2,(g r).2,(e l).2,(g l).2] at h
  exact h


theorem coeff_periodic_cartesian (h : Function.Periodic U ((2*π,0) : Plane)) (e : Plane) :
    Function.Periodic (coeff A U e) ((2*π,0) : Plane) := by
  intro q
  unfold coeff
  rw [h,← fderiv_comp_add_right,funext h]

/-- A return preserving the area density on a disk preserves the action of
every loop which can be filled within the disk. No fixed point is needed. -/
theorem cartesian_action {D : Set Plane} (cD : Convex ℝ D) (zero : (0:Plane) ∈ D)
    {P : Plane → Plane} (cp : ∀ q ∈ D, ContDiffAt ℝ 2 P q)
    (ca : ∀ q ∈ D ∪ P '' D, ContDiffAt ℝ 1 A q)
    (law : ∀ q ∈ D, fderiv ℝ A (P q) (0,1) * (fderiv ℝ P q).det = fderiv ℝ A q (0,1))
    {Y : ℝ → Plane} (cy : ContDiff ℝ 2 Y) (py : Function.Periodic Y (2*π))
    (my : ∀ t, Y t ∈ D) : action A (P ∘ Y) = action A Y := by
  let G := fun q : Plane => q.2 • Y q.1
  have cg : ContDiff ℝ 2 G := contDiff_snd.smul (cy.comp contDiff_fst)
  have mg (q) (m : q ∈ cell) : G q ∈ D := by
    simpa [G] using cD zero (my q.1) (sub_nonneg.mpr m.2.2) m.2.1 (sub_add_cancel 1 q.2)
  have pg : Function.Periodic G ((2*π,0) : Plane) := by
    rintro ⟨x,y⟩
    simp [G,py x]
  have mul (L M : Plane →L[ℝ] Plane) : (L.comp M).det = L.det * M.det :=
    LinearMap.det_comp L.toLinearMap M.toLinearMap
  have eq := action_transfer (A := A) (B := A)
    (coeff_periodic_cartesian (pg.comp P) _) (coeff_periodic_cartesian pg _)
    (fun q m => (cp _ (mg q m)).comp q cg.contDiffAt) (fun _ _ => cg.contDiffAt)
    (fun q m => ca _ (Or.inr (mem_image_of_mem _ (mg q m)))) (fun q m => ca _ (Or.inl (mg q m)))
    (fun q m => by
      rw [fderiv_comp q ((cp _ (mg q m)).differentiableAt (by norm_num))
        (cg.differentiable (by norm_num) q),mul,← mul_assoc,
        Function.comp_apply,law _ (mg q m)])
  have z (x : Plane) : action A (fun _ => x) = 0 := by simp [action]
  change action A (fun t => P (Y t)) = action A Y
  simpa only [G,Function.comp_apply,one_smul,zero_smul,z,sub_self,sub_eq_zero] using eq

variable {f : ℝ → ℝ} {r : ℝ} {C : Plane → Plane}

/-- The action comparison holds for a general degree-one pair of curves. -/
theorem chart_action_transfer
    (cf : ContDiff ℝ 2 f) (pf : Function.Periodic f (2*π))
    (pa : Function.Periodic A ((2*π,0):Plane)) (pc : Function.Periodic C ((2*π,0):Plane))
    (ca : ∀ q ∈ band f r, ContDiffAt ℝ 1 A q)
    (cb : ∀ q ∈ band f r, ContDiffAt ℝ 1 B (C q))
    (cc : ∀ q ∈ band f r, ContDiffAt ℝ 2 C q)
    (law : ∀ q ∈ band f r,
      fderiv ℝ A q (0,1) = fderiv ℝ B (C q) (0,1) * (fderiv ℝ C q).det)
    {Y Z : ℝ → Plane} (cy : ContDiff ℝ 2 Y) (cz : ContDiff ℝ 2 Z)
    (dy : ∀ t, Y (t+2*π) = Y t + ((2*π,0):Plane))
    (dz : ∀ t, Z (t+2*π) = Z t + ((2*π,0):Plane))
    (my : ∀ t, Y t ∈ band f r) (mz : ∀ t, Z t ∈ band f r)
    (eq : action B (C ∘ Y) = action B (C ∘ Z)) : action A Y = action A Z := by
  let x := fun q : Plane => (1-q.2)*(Y q.1).1 + q.2*(Z q.1).1
  let G := fun q : Plane => (x q,f (x q) + ((1-q.2)*((Y q.1).2 - f (Y q.1).1)
    + q.2*((Z q.1).2 - f (Z q.1).1)))
  have cg : ContDiff ℝ 2 G := by unfold G x; fun_prop
  have dg : degree G := by
    intro q
    have dx : x (q+((2*π,0):Plane)) = x q + 2*π := by
      simp [x,dy,dz]
      ring
    simp [G,dx,dy,dz,pf (x q),pf (Y q.1).1,pf (Z q.1).1]
  have mg (q) (m : q ∈ cell) : G q ∈ band f r := by
    unfold band G
    simp only [mem_ofPred_eq,add_sub_cancel_left]
    have h := convex_Ioo (-r) r
      (show (Y q.1).2 - f (Y q.1).1 ∈ Ioo (-r) r from abs_lt.mp (my _))
      (show (Z q.1).2 - f (Z q.1).1 ∈ Ioo (-r) r from abs_lt.mp (mz _))
      (sub_nonneg.mpr m.2.2) m.2.1 (sub_add_cancel 1 q.2)
    exact abs_lt.mpr h
  have pg : Function.Periodic (C ∘ G) ((2*π,0):Plane) := fun q => by
    simp only [Function.comp_apply,dg q,pc (G q)]
  have mul (L M : Plane →L[ℝ] Plane) : (L.comp M).det = L.det * M.det :=
    LinearMap.det_comp L.toLinearMap M.toLinearMap
  have e := action_transfer (A := A) (B := B)
    (coeff_per pa dg _) (coeff_periodic_cartesian pg _)
    (fun _ _ => cg.contDiffAt) (fun q m => (cc _ (mg q m)).comp q cg.contDiffAt)
    (fun q m => ca _ (mg q m)) (fun q m => cb _ (mg q m))
    (fun q m => by
      rw [fderiv_comp q ((cc _ (mg q m)).differentiableAt (by norm_num))
        (cg.differentiable (by norm_num) q),mul,← mul_assoc,Function.comp_apply,law _ (mg q m)])
  have top (t) : G (t,1) = Z t := by simp [G,x]
  have bot (t) : G (t,0) = Y t := by simp [G,x]
  simp only [Function.comp_def,top,bot] at e eq
  rw [eq] at e
  exact (sub_left_inj.mp e).symm

end Persist
end PlasmaLean.Circular.Construction.Flow
