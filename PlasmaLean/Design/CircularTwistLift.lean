/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularAnnulusIntersection
public import PlasmaLean.Design.CircularActionCoordinates
public import PlasmaLean.Design.CircularPolarAngle

/-! # Lifting the rescaled magnetic return to angle and action -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Set Harmonic Axis Filter MeasureTheory Control
open scoped Topology

variable {p : Poly} {A B τ : ℝ}

def twistStep (τ s : ℝ) (E : Plane → Plane) (x : Plane) : Plane :=
  (x.1 + omega*(2*π) + s^2 * (τ*x.2 + (E x).1), x.2 + s^2 * (E x).2)

def liftError (A B : ℝ) (P Q : ℝ × Plane → ℝ) (w : ℝ × Plane) : Plane :=
  (Q (w.1,polarPoint A B w.2),P (w.1,polarPoint A B w.2))

theorem lift_period (A B : ℝ) (P Q : ℝ × Plane → ℝ) (s : ℝ) (x : Plane) :
    liftError A B P Q (s,(x.1+2*π,x.2)) = liftError A B P Q (s,x) := by
  simp only [liftError,polar_period]

theorem lift_smooth {n : ℕ} {P Q : ℝ × Plane → ℝ} {R : ℝ × Plane → Plane}
    (x : Plane) (hx : 0 < x.2)
    (h : ContDiffAt ℝ n (fun u => (R u,P u,Q u)) (0,polarPoint A B x)) :
    ContDiffAt ℝ n (liftError A B P Q) (0,x) := by
  have c : ContDiffAt ℝ n (fun w : ℝ × Plane => (w.1,polarPoint A B w.2)) (0,x) :=
    contDiffAt_fst.prodMk ((polar_smooth A B x hx n).comp (f := fun w : ℝ × Plane => w.2) (0,x) contDiffAt_snd)
  exact (h.snd.snd.comp (f := fun w : ℝ × Plane => (w.1,polarPoint A B w.2)) (0,x) c).prodMk (h.snd.fst.comp (f := fun w : ℝ × Plane => (w.1,polarPoint A B w.2)) (0,x) c)

theorem lift_step (hA : 0 < A) (hB : 0 < B) (hab : A*B=2)
    (ha : (5/2+3)*B/omega=A) (hb : (3-5/2)*A/omega=B)
    (P Q : ℝ × Plane → ℝ) (s : ℝ) (x y : Plane) (hx : 0 < x.2)
    (hd : 0 < ellipseDot A B (monodromy (polarPoint A B x)) y)
    (he : energy A B y = energy A B (polarPoint A B x) + s^3 * P (s,polarPoint A B x))
    (hf : angle A B (monodromy (polarPoint A B x)) y =
      s^2 * (τ * energy A B (polarPoint A B x)) + s^3 * Q (s,polarPoint A B x)) :
    let v := twistStep τ s (fun z => s • liftError A B P Q (s,z)) x
    0 < v.2 ∧ y = polarPoint A B v := by
  have lin : monodromy (polarPoint A B x) =
      √x.2 • ellipse A B (x.1+omega*(2*π)) := by
    rw [polarPoint,monodromy_smul,ellipse_shift A B _ ha hb]
  rw [lin] at hd hf
  obtain ⟨pos,eq⟩ := polar_angle hA hB hab (Real.sqrt_pos.mpr hx) y hd
  rw [polar_energy hA hB hab x hx] at he hf
  let v := twistStep τ s (fun z => s • liftError A B P Q (s,z)) x
  have ve : energy A B y = v.2 := by
    simp only [he,v,twistStep,liftError,Prod.smul_snd,smul_eq_mul]
    ring
  have vf : x.1+omega*(2*π)+angle A B (√x.2 • ellipse A B (x.1+omega*(2*π))) y = v.1 := by
    simp only [hf,v,twistStep,liftError,Prod.smul_fst,smul_eq_mul]
    ring
  rw [ve,vf] at eq
  exact ⟨ve ▸ pos,eq⟩

end PlasmaLean.Circular.Construction.Flow
