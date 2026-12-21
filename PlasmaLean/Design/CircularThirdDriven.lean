/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularPolarOrbit
public import PlasmaLean.Design.CircularThirdRadial

/-! # Zero-launch solutions of the third variational equation -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Set Harmonic Axis Filter MeasureTheory
open scoped Topology

variable {p : Poly}

private theorem toroidal_regular (t : ℝ) (n : WithTop ℕ∞) : ContDiffAt ℝ n toroidal (circle t) := by
  have hr : ContDiff ℝ n r2 := by unfold r2; fun_prop
  have hm : r2 (circle t) ≠ 0 := (show 0 < r2 (circle t) from circle_mem t).ne'
  have hw : ContDiffAt ℝ n winv (circle t) := hr.contDiffAt.inv hm
  have cx (i : Fin 3) : ContDiffAt ℝ n (fun x : Euclid3 => x i) (circle t) :=
    (EuclideanSpace.proj i : Euclid3 →L[ℝ] ℝ).contDiff.contDiffAt
  apply (contDiffAt_piLp 2).mpr
  intro i
  fin_cases i
  · exact (cx 1).neg.mul hw
  · exact (cx 0).mul hw
  · exact contDiffAt_const

/-- The field pulled back to cylindrical coordinates is regular to all orders. -/
theorem field_axis_regular (p : Poly) (t : ℝ) (n : WithTop ℕ∞) :
    ContDiffAt ℝ n (field p) (t,0) := by
  let chart := fun w : ℝ × Plane => position w.1 w.2.1 w.2.2
  have hc : ContDiffAt ℝ n chart (t,0) := by unfold chart position circle; fun_prop
  have ht : ContDiffAt ℝ n (target p) (chart (t,0)) := by
    have eq : chart (t,0) = circle t := by simp [chart,position]
    rw [eq]
    exact (contDiffAt_const.smul (toroidal_regular t n)).add (field_regular p n).contDiffAt
  exact ht.comp (t,0) hc

/-- On the fitted axis the angular denominator stays nonzero, so the
transverse field-line velocity inherits the field regularity. -/
theorem speed_axis_regular (hp : Seed.Fits p) (t : ℝ) (n : WithTop ℕ∞) :
    ContDiffAt ℝ n (Function.uncurry (speed p)) (t,0) := by
  have hf := field_axis_regular p t n
  have co (i : Fin 3) := (contDiffAt_piLp 2).mp hf i
  have c : ContDiffAt ℝ n (fun w : ℝ × Plane => cos w.1) (t,0) := by fun_prop
  have s : ContDiffAt ℝ n (fun w : ℝ × Plane => sin w.1) (t,0) := by fun_prop
  have hr := (c.mul (co 0)).add (s.mul (co 1))
  have he := (s.neg.mul (co 0)).add (c.mul (co 1))
  have hx : ContDiffAt ℝ n (fun w : ℝ × Plane => 1+w.2.1) (t,0) := by fun_prop
  have hn : angular t (field p (t,0)) ≠ 0 := by
    have ha : angular t (field p (t,0)) = 2-cos t := by
      simp [field,position,axis_field hp,angular,tangent,coordVec]
      linear_combination (2-cos t)*sin_sq_add_cos_sq t
    rw [ha]; linarith [cos_le_one t]
  exact ((hx.mul hr).div he hn).prodMk ((hx.mul (co 2)).div he hn)

/-- Third-order regularity for the variational equation. -/
theorem speed_three (_hh : IsHarmonic p) (hp : Seed.Fits p) (t : ℝ) :
    ContDiffAt ℝ 3 (Function.uncurry (speed p)) (t,0) :=
  speed_axis_regular hp t 3

/-- Nonlinear source at third order, with variational coefficients
normalized as Taylor coefficients. -/
def thirdForcing (p : Poly) (W : Plane → ℝ → Plane) (z : Plane) (t : ℝ) :=
  let D := ((0:ℝ),displacement z.1 z.2 t)
  let U := ((0:ℝ),W z t)
  let A := fderiv ℝ (fderiv ℝ (Function.uncurry (speed p)))
  (1/2:ℝ) • (A (t,0) U D + A (t,0) D U) + (1/6:ℝ) • fderiv ℝ A (t,0) D D D

private theorem third_cont (hh : IsHarmonic p) (hp : Seed.Fits p) {W : Plane → ℝ → Plane}
    (cw : Continuous (Function.uncurry W)) :
    Continuous (Function.uncurry (thirdForcing p W)) := by
  let D := fun a : Plane × ℝ => ((0:ℝ),displacement a.1.1 a.1.2 a.2)
  let U := fun a : Plane × ℝ => ((0:ℝ),W a.1 a.2)
  let L := fun a : Plane × ℝ => (a.2,(0:Plane))
  let J := fderiv ℝ (Function.uncurry (speed p))
  let A := fderiv ℝ J
  have cD : Continuous D := by
    unfold D displacement Linear.R Linear.Z X Y Rotation.u Rotation.v
    apply Continuous.prodMk continuous_const
    apply Continuous.prodMk <;> exact Continuous.div (by fun_prop) (by fun_prop)
      (fun a => (Control.strength a.2).ne')
  have cU : Continuous U := continuous_const.prodMk cw
  have cL : Continuous L := by unfold L; fun_prop
  apply continuous_iff_continuousAt.mpr
  intro a
  have cj : ContDiffAt ℝ 2 J (L a) := (speed_three hh hp a.2).fderiv_right (by norm_num)
  have ca : ContDiffAt ℝ 1 A (L a) := cj.fderiv_right (by norm_num)
  have h2 := ca.continuousAt.comp (cL.continuousAt (x := a))
  have h3 := (ca.continuousAt_fderiv one_ne_zero).comp (cL.continuousAt (x := a))
  have d := cD.continuousAt (x := a)
  have w := cU.continuousAt (x := a)
  exact ((continuousAt_const (y := (1/2:ℝ))).smul
      (((h2.clm_apply w).clm_apply d).add ((h2.clm_apply d).clm_apply w))).add
    ((continuousAt_const (y := (1/6:ℝ))).smul (((h3.clm_apply d).clm_apply d).clm_apply d))

private theorem driven_cont {P Q : Plane → ℝ → ℝ}
    (cp : Continuous (Function.uncurry P)) (cq : Continuous (Function.uncurry Q)) (t : ℝ) :
    Continuous (fun z => physicalDriven (Control.drivenX (P z) (Q z))
      (Control.drivenY (P z) (Q z)) t) := by
  have cx (x y : ℝ) : Continuous (fun a : Plane × ℝ => X 3 (5/2) omega x y a.2) := by
    unfold X Rotation.u Rotation.v
    fun_prop
  have cy (x y : ℝ) : Continuous (fun a : Plane × ℝ => Y 3 (5/2) omega x y a.2) := by
    unfold Y Rotation.u Rotation.v
    fun_prop
  have f := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (μ := volume) (f := fun z s => Y 3 (5/2) omega 0 1 s * P z s - X 3 (5/2) omega 0 1 s * Q z s)
    (((cy 0 1).mul cp).sub ((cx 0 1).mul cq)) 0 t
  have g := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (μ := volume) (f := fun z s => X 3 (5/2) omega 1 0 s * Q z s - Y 3 (5/2) omega 1 0 s * P z s)
    (((cx 1 0).mul cq).sub ((cy 1 0).mul cp)) 0 t
  apply Continuous.prodMk <;>
    exact ((continuous_const.mul f).add (continuous_const.mul g)).div_const _

/-- Global second and third variational solutions with zero initial data.
Their coefficients depend continuously on the launch direction. -/
theorem third_solution (hh : IsHarmonic p) (hp : Seed.Fits p) :
    ∃ W V : Plane → ℝ → Plane, (∀ z, W z 0 = 0 ∧ ∀ t, HasDerivAt (W z)
      (fderiv ℝ (Function.uncurry (speed p)) (t,0) (0,W z t) + forcing p z.1 z.2 t) t) ∧
    (∀ t, Polar.Quad (fun z => W z t)) ∧ (∀ t, Continuous (fun z => W z t)) ∧
    (∀ z, V z 0 = 0 ∧ ∀ t, HasDerivAt (V z)
      (fderiv ℝ (Function.uncurry (speed p)) (t,0) (0,V z t) + thirdForcing p W z t) t) ∧
    ∀ t, Continuous (fun z => V z t) := by
  obtain ⟨W,hw,qw⟩ := polar_orbit hh hp
  have cw (z : Plane) : Continuous (W z) :=
    continuous_iff_continuousAt.mpr fun t => ((hw z).2 t).continuousAt
  have joint : Continuous (Function.uncurry W) := by
    have h : Function.uncurry W = fun a : Plane × ℝ =>
        (a.1.1^2-a.1.1*a.1.2) • W (1,0) a.2 + (a.1.2^2-a.1.1*a.1.2) • W (0,1) a.2 +
        (a.1.1*a.1.2) • W (1,1) a.2 := funext fun a => qw a.2 a.1
    rw [h]
    fun_prop
  let F := thirdForcing p W
  let P := fun z t => √(2-cos t) * (F z t).1
  let Q := fun z t => √(2-cos t) * (F z t).2
  have cf : Continuous (Function.uncurry F) := third_cont hh hp joint
  have c : Continuous (fun a : Plane × ℝ => √(2-cos a.2)) := by fun_prop
  have cp : Continuous (Function.uncurry P) := c.mul cf.fst
  have cq : Continuous (Function.uncurry Q) := c.mul cf.snd
  refine ⟨W,fun z => physicalDriven (Control.drivenX (P z) (Q z))
    (Control.drivenY (P z) (Q z)),hw,qw,fun t => joint.comp
      (continuous_id.prodMk (continuous_const (y := t))),?_,driven_cont cp cq⟩
  intro z
  have hpz : Continuous (P z) := cp.comp ((continuous_const (y := z)).prodMk continuous_id)
  have hqz : Continuous (Q z) := cq.comp ((continuous_const (y := z)).prodMk continuous_id)
  obtain ⟨hx,hy,hf⟩ := Control.driven_formula hpz hqz
  refine ⟨by simp [physicalDriven,hx,hy],?_⟩
  intro t
  have eq : physicalDriven (P z) (Q z) t = F z t := by
    simp [physicalDriven,P,Q,mul_div_cancel_left₀ _ (Control.strength t).ne']
  have hd := physical_driven hh hp t (hf t)
  rw [eq] at hd
  exact hd

end PlasmaLean.Circular.Construction.Flow
