/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularFlow
public import PlasmaLean.Theory.Circular.Fubini

/-! # Inhomogeneous transverse response in physical cylindrical coordinates -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction
open PolynomialField Real Harmonic Axis Rotation

/-- Convert a pair in flux-normalized units to physical radial and vertical offsets. -/
def physicalDriven (X Y : ℝ → ℝ) (t : ℝ) : Plane := (X t / √(2-cos t), Y t / √(2-cos t))

private theorem speed_linear {p : Poly} (hh : IsHarmonic p) (hp : Seed.Fits p) (t x y : ℝ) :
    fderiv ℝ (Function.uncurry (speed p)) (t,0) (0,(x,y)) =
      (((-sin t/2 - (5/2)*(2-cos t)*sin (6*t))*x + ((5/2)*(2-cos t)*cos (6*t))*y)/(2-cos t),
       (((5/2)*(2-cos t)*cos (6*t))*x + (-sin t/2 + (5/2)*(2-cos t)*sin (6*t))*y)/(2-cos t)) := by
  obtain ⟨r,K,hr,reg⟩ := velocity_tube hh hp |t|
  have ht : t ∈ Set.Icc (-|t|) |t| := ⟨neg_abs_le _,le_abs_self _⟩
  have hc : DifferentiableAt ℝ (Function.uncurry (speed p)) (t,0) :=
    (((reg t ht).2 0 (Metric.mem_closedBall_self hr.le)).2.2).differentiableAt one_ne_zero
  have hd : HasDerivAt (fun e : ℝ => (t,e • (x,y))) ((0:ℝ),(x,y)) 0 := by
    simpa using ((hasDerivAt_const (0:ℝ) t).prodMk ((hasDerivAt_id' (0:ℝ)).smul_const (x,y)))
  have hc' : DifferentiableAt ℝ (Function.uncurry (speed p)) (t,(0:ℝ) • (x,y)) := by
    simpa using hc
  have hu := hc'.hasFDerivAt.comp_hasDerivAt (f := fun e : ℝ => (t,e • (x,y))) 0 hd
  rw [zero_smul] at hu
  exact hu.unique (velocity_deriv hh hp t x y)

/-- The inhomogeneous normalized system transforms into the actual linearized
field-line equation plus the rescaled forcing. -/
theorem physical_driven {p : Poly} (hh : IsHarmonic p) (hp : Seed.Fits p)
    {X Y P Q : ℝ → ℝ} (t : ℝ) (h : Driven X Y P Q t) :
    HasDerivAt (physicalDriven X Y)
      (fderiv ℝ (Function.uncurry (speed p)) (t,0) (0,physicalDriven X Y t) +
        physicalDriven P Q t) t := by
  obtain ⟨hx,hy⟩ := h
  have hb : 0 < 2 - cos t := by linarith [cos_le_one t]
  have hs := (Control.strength t).ne'
  unfold physicalDriven
  rw [speed_linear hh hp, show (6:ℝ)*t = 2*(3*t) by ring, sin_two_mul,cos_two_mul']
  convert (Linear.unscale hx).prodMk (Linear.unscale hy) using 1
  apply Prod.ext <;> simp only [Prod.fst_add,Prod.snd_add] <;> field_simp <;> ring

end PlasmaLean.Circular.Construction
