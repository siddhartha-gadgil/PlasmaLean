/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularForced

/-! # Second derivatives of the angular right-hand side and observables -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Set Harmonic Axis Filter MeasureTheory
open scoped Topology

variable {p : Poly}

theorem smooth_two (hh : IsHarmonic p) (hp : Seed.Fits p) (t : ℝ) :
    ContDiffAt ℝ 2 (Function.uncurry (speed p)) (t,0) ∧
    ContDiffAt ℝ 2 (magAt p) (t,0) ∧ ContDiffAt ℝ 2 (arcAt p) (t,0) := by
  let chart := fun w : ℝ × Plane => position w.1 w.2.1 w.2.2
  have h : VacuumField domain (target p) := PolynomialField.toroidal_vacuum 2 p hh
  have hc : chart (t,0) ∈ domain := by simpa [chart,position] using circle_mem t
  have hf : ContDiffAt ℝ 2 (field p) (t,0) :=
    (h.contDiffOn.contDiffAt (h.isOpen.mem_nhds hc)).comp (t,0)
      (show ContDiffAt ℝ 2 chart (t,0) by unfold chart position circle; fun_prop)
  have co (i : Fin 3) := (contDiffAt_piLp 2).mp hf i
  have c : ContDiffAt ℝ 2 (fun w : ℝ × Plane => cos w.1) (t,0) := by fun_prop
  have s : ContDiffAt ℝ 2 (fun w : ℝ × Plane => sin w.1) (t,0) := by fun_prop
  have hr := (c.mul (co 0)).add (s.mul (co 1))
  have he := (s.neg.mul (co 0)).add (c.mul (co 1))
  have hx : ContDiffAt ℝ 2 (fun w : ℝ × Plane => 1+w.2.1) (t,0) := by fun_prop
  have hn : angular t (field p (t,0)) ≠ 0 := by
    have ha : angular t (field p (t,0)) = 2-cos t := by
      simp [field,position,axis_field hp,angular,tangent,coordVec]
      linear_combination (2-cos t)*sin_sq_add_cos_sq t
    rw [ha]; linarith [cos_le_one t]
  have hv : ContDiffAt ℝ 2 (Function.uncurry (speed p)) (t,0) :=
    ((hx.mul hr).div he hn).prodMk ((hx.mul (co 2)).div he hn)
  refine ⟨hv,hf.norm ℝ ?_,?_⟩
  · intro hz
    apply hn
    simp [hz,angular]
  · have hs : ContDiffAt ℝ 2 (arc p) (t,0) := by
      unfold arc tangent circle
      exact ContDiffAt.add (ContDiffAt.add (by fun_prop) (hv.fst.smul (by fun_prop)))
        (hv.snd.smul contDiffAt_const)
    apply hs.norm ℝ
    have hsq : ‖tangent t‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp [Fin.sum_univ_three,tangent,coordVec,sin_sq_add_cos_sq]
    simp [arc,speed,velocity_zero hp]
    intro hz
    simp [hz] at hsq

def forcing (p : Poly) (x y t : ℝ) : Plane :=
  let v := ((0:ℝ),displacement x y t)
  (1/2:ℝ) • fderiv ℝ (fderiv ℝ (Function.uncurry (speed p))) (t,0) v v


theorem forcing_cont (hh : IsHarmonic p) (hp : Seed.Fits p) (x y : ℝ) :
    Continuous (forcing p x y) := by
  have cv : Continuous (fun t => ((0:ℝ),displacement x y t)) :=
    continuous_const.prodMk (continuous_iff_continuousAt.mpr
      fun t => (linearized hh hp x y t).continuousAt)
  apply continuous_iff_continuousAt.mpr
  intro t
  have h : ContDiffAt ℝ 1 (fderiv ℝ (Function.uncurry (speed p))) (t,0) :=
    (smooth_two hh hp t).1.fderiv_right (by norm_num)
  have c := (h.continuousAt_fderiv one_ne_zero).comp
    (f := fun s : ℝ => (s,(0:Plane))) (x := t) (by fun_prop)
  exact (continuousAt_const (y := (1/2:ℝ))).smul
    ((c.clm_apply cv.continuousAt).clm_apply cv.continuousAt)

theorem second_solution (hh : IsHarmonic p) (hp : Seed.Fits p) (x y : ℝ) :
    ∃ W : ℝ → Plane, W 0 = 0 ∧ ∀ t, HasDerivAt W
      (fderiv ℝ (Function.uncurry (speed p)) (t,0) (0,W t) + forcing p x y t) t := by
  let F := forcing p x y
  let P := fun t => √(2-cos t) * (F t).1
  let Q := fun t => √(2-cos t) * (F t).2
  have h : Continuous F := forcing_cont hh hp x y
  have c : Continuous (fun t => √(2-cos t)) := by fun_prop
  obtain ⟨X,Y,hx,hy,hf⟩ := Control.driven_exists (P := P) (Q := Q) (c.mul h.fst) (c.mul h.snd)
  refine ⟨physicalDriven X Y,by simp [physicalDriven,hx,hy],?_⟩
  intro t
  have eq : physicalDriven P Q t = F t := by
    simp [physicalDriven,P,Q,mul_div_cancel_left₀ _ (Control.strength t).ne']
  have hd := physical_driven hh hp t (hf t)
  rw [eq] at hd
  exact hd

theorem first_solution (hh : IsHarmonic p) (hp : Seed.Fits p) (x y t : ℝ) :
    HasDerivAt (displacement x y)
      (fderiv ℝ (Function.uncurry (speed p)) (t,0) (0,displacement x y t)) t := by
  let v := displacement x y t
  have h : HasDerivAt (fun e : ℝ => (t,e • v)) ((0:ℝ),v) 0 := by
    simpa using ((hasDerivAt_const (0:ℝ) t).prodMk ((hasDerivAt_id' (0:ℝ)).smul_const v))
  have hd : DifferentiableAt ℝ (Function.uncurry (speed p)) (t,(0:ℝ) • v) := by
    rw [zero_smul]
    exact (smooth_two hh hp t).1.differentiableAt (by norm_num)
  have hu := hd.hasFDerivAt.comp_hasDerivAt (f := fun e : ℝ => (t,e • v)) 0 h
  rw [zero_smul] at hu
  rw [show fderiv ℝ (Function.uncurry (speed p)) (t,0) (0,displacement x y t) =
    deriv (fun e : ℝ => speed p t (e • v)) 0 from hu.deriv.symm]
  exact linearized hh hp x y t

end PlasmaLean.Circular.Construction.Flow
