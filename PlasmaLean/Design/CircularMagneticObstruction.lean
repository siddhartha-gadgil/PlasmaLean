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

private theorem area (x y : ℝ) (z : Plane) :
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

private theorem shift (A B α : ℝ)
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

/-- Even a continuous correction on the ellipse cannot give this cubic
difference as a coboundary of the linearized return. -/
theorem no_coboundary {p : Poly} (g : Flow p (2*π)) (hh : IsHarmonic p) (hp : Seed.Fits p)
    (k : ℝ) (hk : k ≠ 0) (b : Program) (f : Flow (p + Control.tail k b) (2*π)) :
    ¬ ∃ H : Plane → Plane, Continuous H ∧ ∀ z : Plane,
      Tendsto (fun e => (e^3)⁻¹ • (f.ray z.1 z.2 e (2*π) - g.ray z.1 z.2 e (2*π)))
        (𝓝[≠] 0) (𝓝 (H (monodromy z) - monodromy (H z))) := by
  rintro ⟨H,ch,h⟩
  obtain ⟨A,B,_,_,ha,hb,hd⟩ := magnetic_axes
  let E := ellipse A B
  let G := fun α => (E α).2*(H (E α)).1 - (E α).1*(H (E α)).2
  have ce : Continuous E := by unfold E ellipse ellipseX ellipseY; fun_prop
  have cg : Continuous G := by unfold G; fun_prop
  have per : Function.Periodic G (2*π) := by
    intro α
    simp [G,E,ellipse,ellipseX,ellipseY]
  have eq (α : ℝ) : limUnder (𝓝[≠] (0:ℝ))
      (g.change f (ellipseX A α) (ellipseY B α)) = G (α+omega*(2*π)) - G α := by
    have ct : Continuous (pairing (E α).1 (E α).2) := by unfold pairing; fun_prop
    have t : Tendsto (g.change f (ellipseX A α) (ellipseY B α)) (𝓝[≠] 0)
        (𝓝 (pairing (E α).1 (E α).2 (H (monodromy (E α)) - monodromy (H (E α))))) :=
      (ct.tendsto _).comp (h (E α))
    rw [t.limUnder_eq,show monodromy (E α) = E (α+omega*(2*π)) from shift A B α ha hb]
    have d := area (E α).1 (E α).2 (H (E α))
    have v : monodromy (E α) = E (α+omega*(2*π)) := shift A B α ha hb
    unfold G
    rw [← v]
    unfold pairing at *
    simp only [Prod.fst_sub,Prod.snd_sub]
    change _ = Y _ _ _ _ _ _ * _ - X _ _ _ _ _ _ * _ - _
    linear_combination -d
  have zero : g.moment f A B = 0 := by
    unfold moment
    simp_rw [eq]
    rw [intervalIntegral.integral_sub
      (Continuous.intervalIntegrable (by fun_prop) _ _) (cg.intervalIntegrable _ _),
      intervalIntegral.integral_comp_add_right,zero_add,add_comm (2*π),
      per.intervalIntegral_add_eq _ 0,zero_add,sub_self,zero_div]
  rw [g.return_moment hh hp k b f A B ha hb hd] at zero
  exact (mul_ne_zero hk (by unfold magneticSlope omega; positivity)) zero

end PlasmaLean.Circular.Construction.Flow
