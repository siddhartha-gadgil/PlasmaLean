/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMagneticFamily

/-! # A cubic coordinate change cannot absorb the magnetic control -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Set Harmonic Axis Filter MeasureTheory Control
open scoped Topology

def monodromy (z : Plane) : Plane :=
  (X 3 (5/2) omega z.1 z.2 (2*π),Y 3 (5/2) omega z.1 z.2 (2*π))

theorem monodromy_area (x y : ℝ) (z : Plane) :
    pairing x y (monodromy z) = y*z.1-x*z.2 := by
  have e (a b : ℝ) :
      monodromy (a,b) = a • monodromy (1,0) + b • monodromy (0,1) := by
    ext <;> simp [monodromy,X,Y,Rotation.u,Rotation.v] <;> ring
  have d : (monodromy (1,0)).1*(monodromy (0,1)).2 -
      (monodromy (0,1)).1*(monodromy (1,0)).2 = 1 :=
    determinant (by unfold omega; positivity) omega_sq (2*π)
  change (monodromy (x,y)).2 * (monodromy z).1 -
    (monodromy (x,y)).1 * (monodromy z).2 = _
  obtain ⟨a,b⟩ := z
  rw [e x y,e a b]
  simp only [Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
  linear_combination (y*a-x*b)*d

def ellipse (A B α : ℝ) : Plane := (ellipseX A α,ellipseY B α)

theorem ellipse_shift (A B α : ℝ)
    (ha : (5/2+3)*B/omega=A) (hb : (3-5/2)*A/omega=B) :
    monodromy (ellipse A B α) = ellipse A B (α+omega*(2*π)) := by
  have c : cos (3*(2*π)) = 1 := by
    rw [show (3:ℝ)*(2*π) = 2*π+2*π+2*π by ring]; simp
  have s : sin (3*(2*π)) = 0 := by
    rw [show (3:ℝ)*(2*π) = 2*π+2*π+2*π by ring]; simp
  ext <;> simp only [monodromy,ellipse,X,Y,c,s,one_mul,zero_mul,sub_zero,zero_add,
    Rotation.u,Rotation.v,ellipseX,ellipseY,cos_add,sin_add]
  · linear_combination -sin (omega*(2*π))*sin α*ha
  · linear_combination -sin (omega*(2*π))*cos α*hb

/-- Mean angular component, normalized to match the fourth-degree control. -/
def angularMean (A B : ℝ) (C : Plane → Plane) :=
  (∫ α in (0:ℝ)..2*π, pairing (ellipseX A α) (ellipseY B α) (C (ellipse A B α))) / (4*(2*π))

/-- Adding a cubic coboundary does not affect the averaged pairing. -/
theorem moment_identity {p q : Poly} (g : Flow p (2*π)) (f : Flow q (2*π))
    (A B : ℝ) (ha : (5/2+3)*B/omega=A) (hb : (3-5/2)*A/omega=B)
    (H : Plane → Plane) (ch : Continuous H) (C : Plane → Plane) (cc : Continuous C)
    (h : ∀ z : Plane,
      Tendsto (fun e => (e^3)⁻¹ • (f.ray z.1 z.2 e (2*π) - g.ray z.1 z.2 e (2*π)))
        (𝓝[≠] 0) (𝓝 (H (monodromy z) - monodromy (H z) + C z))) :
    g.moment f A B = angularMean A B C := by
  let E := ellipse A B
  let G := fun α => (E α).2*(H (E α)).1 - (E α).1*(H (E α)).2
  have ce : Continuous E := by unfold E ellipse ellipseX ellipseY; fun_prop
  have cg : Continuous G := by unfold G; fun_prop
  have per : Function.Periodic G (2*π) := by
    intro α
    simp [G,E,ellipse,ellipseX,ellipseY]
  let W := fun α => pairing (E α).1 (E α).2 (C (E α))
  have cw : Continuous W := by unfold W pairing X Y Rotation.u Rotation.v; fun_prop
  have eq (α : ℝ) : limUnder (𝓝[≠] (0:ℝ))
      (g.change f (ellipseX A α) (ellipseY B α)) = G (α+omega*(2*π)) - G α + W α := by
    have ct : Continuous (pairing (E α).1 (E α).2) := by unfold pairing; fun_prop
    have t : Tendsto (g.change f (ellipseX A α) (ellipseY B α)) (𝓝[≠] 0)
        (𝓝 (pairing (E α).1 (E α).2 (H (monodromy (E α)) - monodromy (H (E α)) + C (E α)))) :=
      (ct.tendsto _).comp (h (E α))
    rw [t.limUnder_eq,show monodromy (E α) = E (α+omega*(2*π)) from ellipse_shift A B α ha hb]
    have d := monodromy_area (E α).1 (E α).2 (H (E α))
    have v : monodromy (E α) = E (α+omega*(2*π)) := ellipse_shift A B α ha hb
    unfold G W
    rw [← v]
    unfold pairing at *
    simp only [Prod.fst_sub,Prod.snd_sub,Prod.fst_add,Prod.snd_add,monodromy] at *
    linear_combination -d
  unfold moment
  simp_rw [eq]
  rw [intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
    (cw.intervalIntegrable _ _),intervalIntegral.integral_sub
    (Continuous.intervalIntegrable (by fun_prop) _ _) (cg.intervalIntegrable _ _),
    intervalIntegral.integral_comp_add_right,zero_add,add_comm (2*π),
    per.intervalIntegral_add_eq _ 0,zero_add,sub_self,zero_add]
  rfl

/-- Even a continuous correction on the ellipse cannot give this cubic
difference as a coboundary of the linearized return. -/
theorem no_coboundary {p : Poly} (g : Flow p (2*π)) (hh : IsHarmonic p) (hp : Seed.Fits p)
    (k : ℝ) (hk : k ≠ 0) (b : Program) (f : Flow (p + Control.tail k b) (2*π)) :
    ¬ ∃ H : Plane → Plane, Continuous H ∧ ∀ z : Plane,
      Tendsto (fun e => (e^3)⁻¹ • (f.ray z.1 z.2 e (2*π) - g.ray z.1 z.2 e (2*π)))
        (𝓝[≠] 0) (𝓝 (H (monodromy z) - monodromy (H z))) := by
  rintro ⟨H,ch,h⟩
  obtain ⟨A,B,_,_,ha,hb,hd⟩ := magnetic_axes
  have zero := g.moment_identity f A B ha hb H ch 0 continuous_zero (by simpa using h)
  have ez : angularMean A B 0 = 0 := by simp [angularMean,pairing]
  rw [ez] at zero
  rw [g.return_moment hh hp k b f A B ha hb hd] at zero
  exact (mul_ne_zero hk (by unfold magneticSlope omega; positivity)) zero

/-- Two arbitrary members of the same family, with independently
chosen fifth-order programs, have a prescribed relative moment. -/
theorem relative_moment {p : Poly} (g : Flow p (2*π)) (hh : IsHarmonic p) (hp : Seed.Fits p)
    (k l : ℝ) (b c : Program) (f : Flow (p + Control.tail k b) (2*π))
    (r : Flow (p + Control.tail l c) (2*π)) (A B : ℝ)
    (ha : (5/2+3)*B/omega=A) (hb : (3-5/2)*A/omega=B)
    (hd : A^2-B^2=4*(5/2)/omega) :
    r.moment f A B = (k-l) * magneticSlope (5/2) omega := by
  have lim (x y : ℝ) : Tendsto (r.change f x y) (𝓝[≠] 0)
      (𝓝 (4*(k-l)*∫ t in (0:ℝ)..2*π, realFourth (Rotation.u 3 (5/2) omega x y t)
        (Rotation.v 3 (5/2) omega x y t))) := by
    rw [mul_sub,sub_mul]
    apply ((g.magnetic_change hh hp k b f x y).sub
      (g.magnetic_change hh hp l c r x y)).congr'
    filter_upwards with e
    simp only [change,pairing,Prod.smul_fst,Prod.smul_snd,Prod.fst_sub,Prod.snd_sub,smul_eq_mul]
    ring
  unfold moment
  simp_rw [(lim _ _).limUnder_eq]
  rw [intervalIntegral.integral_const_mul,magnetic_average A B ha hb hd]
  field_simp

end PlasmaLean.Circular.Construction.Flow
