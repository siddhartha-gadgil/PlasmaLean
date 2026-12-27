/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphPlanarDriven

/-! # Tangential and normal Maxwell waves from an arbitrary incoming magnetic step -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Planar
open Fields MeasureTheory Set Filter Topology Real
open scoped RealInnerProductSpace ContDiff

open Metric
namespace Line

/-- The incoming solenoidal jump in the two tangential components. Only
these components enter the one-dimensional Maxwell solution. -/
def transverse (x : Space) : Space := !₂[x 0,x 1,0]

def recoverE (p q r s n : ℝ) : Space := !₂[(p+q)/2,(r+s)/2,n]
def recoverB (p q r s : ℝ) : Space := !₂[(s-r)/2,(p-q)/2,0]

variable (W : ℝ → Space) (J : ℝ × ℝ → Space)

def p₀ := mode 1 (fun x => W x 1) (fun z => J z 0)
def m₀ := mode (-1) (fun x => -W x 1) (fun z => J z 0)
def p₁ := mode 1 (fun x => -W x 0) (fun z => J z 1)
def m₁ := mode (-1) (fun x => W x 0) (fun z => J z 1)
def normal (J : ℝ × ℝ → Space) := mode 0 0 (fun z => J z 2)

def electric (z : ℝ × ℝ) :=
  recoverE (p₀ W J z) (m₀ W J z) (p₁ W J z) (m₁ W J z) (normal J z)

def magnetic (z : ℝ × ℝ) :=
  recoverB (p₀ W J z) (m₀ W J z) (p₁ W J z) (m₁ W J z)

theorem transverse_eq {x : Space} (h : x 2 = 0) : transverse x = x := by
  ext i
  fin_cases i <;> simp [transverse,h]

theorem launch (x : ℝ) :
    electric W J (0,x) = 0 ∧ magnetic W J (0,x) = transverse (W x) := by
  constructor <;> ext i <;> fin_cases i <;>
    simp [electric,magnetic,recoverE,recoverB,p₀,m₀,p₁,m₁,normal,mode,driven,transverse]

theorem modes (z : ℝ × ℝ) :
    electric W J z 0 + magnetic W J z 1 = p₀ W J z ∧
    electric W J z 0 - magnetic W J z 1 = m₀ W J z ∧
    electric W J z 1 - magnetic W J z 0 = p₁ W J z ∧
    electric W J z 1 + magnetic W J z 0 = m₁ W J z ∧
    electric W J z 2 = normal J z ∧ magnetic W J z 2 = 0 := by
  simp [electric,magnetic,recoverE,recoverB]
  constructor
  · ring
  constructor
  · ring
  constructor <;> ring

theorem driven_modes (z : ℝ × ℝ) :
    electric 0 J z 0 + magnetic 0 J z 1 = driven 1 (fun z => J z 0) z ∧
    electric 0 J z 0 - magnetic 0 J z 1 = driven (-1) (fun z => J z 0) z ∧
    electric 0 J z 1 - magnetic 0 J z 0 = driven 1 (fun z => J z 1) z ∧
    electric 0 J z 1 + magnetic 0 J z 0 = driven (-1) (fun z => J z 1) z ∧
    electric 0 J z 2 = driven 0 (fun z => J z 2) z ∧ magnetic 0 J z 2 = 0 := by
  simpa [p₀,m₀,p₁,m₁,normal,mode] using modes 0 J z

theorem split (z : ℝ × ℝ) :
    electric W J z = electric W 0 z + electric 0 J z ∧
    magnetic W J z = magnetic W 0 z + magnetic 0 J z := by
  constructor <;> ext i <;> fin_cases i <;>
    simp [electric,magnetic,recoverE,recoverB,p₀,m₀,p₁,m₁,normal,mode,driven] <;> ring

/-- The electromagnetic part of the positive local energy inequality
after moving the work term to the same side as the differential terms. -/
def em (E B J : Space) (φ a b : ℝ) :=
  -((‖E‖^2 + ‖B‖^2)/2*a + cross E B 2*b) + ⟪E,J⟫*φ

theorem work_algebra (p q r s n : ℝ) (j : Space) (φ a b : ℝ) :
    (1/4:ℝ) * ((((-(p^2*(a + 1*b)) + 2*p*j 0*φ) +
      (-(q^2*(a + (-1)*b)) + 2*q*j 0*φ)) +
      (-(r^2*(a + 1*b)) + 2*r*j 1*φ)) +
      (-(s^2*(a + (-1)*b)) + 2*s*j 1*φ) +
      2 * (-(n^2*(a + 0*b)) + 2*n*j 2*φ)) =
      em (recoverE p q r s n) (recoverB p q r s) j φ a b := by
  simp [em,recoverE,recoverB,cross,crossProduct,EuclideanSpace.norm_sq_eq,
    PiLp.inner_apply,Fin.sum_univ_three]
  ring

end Line
end PlasmaLean.Circular.Construction.Flow.Persist.Planar
