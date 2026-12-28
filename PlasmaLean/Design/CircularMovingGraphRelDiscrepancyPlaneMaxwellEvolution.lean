/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelDiscrepancyPlaneMaxwellRay

/-! # The linear planar Maxwell system with both traces -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse.Discrepancy.Rays.Maxwell.Plane
open Fields MeasureTheory Set Filter Topology Real Metric
open scoped ENNReal ContDiff

open Planar Planar.Line
open scoped RealInnerProductSpace

variable {T D : ℝ} {φ a b : ℝ → ℝ → ℝ}
    {W : ℝ → Space} {J : ℝ × ℝ → Space}

def differential (E B J e : Space) (φ a b : ℝ) :=
  a * ⟪E,e⟫ + b * cross e B 2 - φ * ⟪J,e⟫

def Evolves (T : ℝ) (X Y J : ℝ × ℝ → Space) (A : ℝ → Space) :=
  ∀ φ a b, Partials φ a b → Window T φ → ∀ e : Space,
    Balance T (fun z => differential (X z) (Y z) (J z) e
      (φ z.1 z.2) (a z.1 z.2) (b z.1 z.2))
      (fun x => φ T x * ⟪X (T,x),e⟫ - φ 0 x * ⟪A x,e⟫)

private theorem ampere_identity (p q r s n : ℝ) (j e : Space) (φ a b : ℝ) :
    e 0/2*(p*(a+1*b)-j 0*φ) + e 0/2*(q*(a+-1*b)-j 0*φ) +
      e 1/2*(r*(a+1*b)-j 1*φ) + e 1/2*(s*(a+-1*b)-j 1*φ) +
      e 2*(n*(a+0*b)-j 2*φ) =
    differential (recoverE p q r s n) (recoverB p q r s) j e φ a b := by
  simp [differential,recoverE,recoverB,cross,crossProduct,PiLp.inner_apply,Fin.sum_univ_three]
  ring

private theorem faraday_identity (p q r s n : ℝ) (j e : Space) (φ a b : ℝ) :
    e 1/2*(p*(a+1*b)-j 0*φ) + (-e 1/2)*(q*(a+-1*b)-j 0*φ) +
      (-e 0/2)*(r*(a+1*b)-j 1*φ) + e 0/2*(s*(a+-1*b)-j 1*φ) =
    differential (recoverB p q r s) (-(recoverE p q r s n)) 0 e φ a b := by
  simp [differential,recoverE,recoverB,cross,crossProduct,PiLp.inner_apply,Fin.sum_univ_three]
  ring

theorem ampere (p : 0 ≤ T) (w : Line.Incident W D) (j : Line.Current J) :
    Evolves T (electric W J) (magnetic W J) J 0 := by
  intro φ a b h k e
  have v := (two_faces 1 p (w.coord 1) (j 0) h k).mul (e 0/2)
  have r := (two_faces (-1) p (w.neg_coord 1) (j 0) h k).mul (e 0/2)
  have u := (two_faces 1 p (w.neg_coord 0) (j 1) h k).mul (e 1/2)
  have l := (two_faces (-1) p (w.coord 0) (j 1) h k).mul (e 1/2)
  have n := (two_faces 0 p (I:=0) ⟨measurable_const,0,by simp⟩ (j 2) h k).mul (e 2)
  refine ((((v.add r).add u).add l).add n).replace ?_ ?_
  · intro z
    exact ampere_identity (p₀ W J z) (m₀ W J z) (p₁ W J z) (m₁ W J z)
      (Line.normal J z) (J z) e _ _ _
  intro x
  simp [electric,recoverE,p₀,m₀,p₁,m₁,Line.normal,PiLp.inner_apply,Fin.sum_univ_three]
  ring

theorem faraday (p : 0 ≤ T) (w : Line.Incident W D) (j : Line.Current J)
    (tangent : ∀ x, W x 2 = 0) :
    Evolves T (magnetic W J) (-electric W J) 0 W := by
  intro φ a b h k e
  have v := (two_faces 1 p (w.coord 1) (j 0) h k).mul (e 1/2)
  have r := (two_faces (-1) p (w.neg_coord 1) (j 0) h k).mul (-e 1/2)
  have u := (two_faces 1 p (w.neg_coord 0) (j 1) h k).mul (-e 0/2)
  have l := (two_faces (-1) p (w.coord 0) (j 1) h k).mul (e 0/2)
  refine (((v.add r).add u).add l).replace ?_ ?_
  · intro z
    exact faraday_identity (p₀ W J z) (m₀ W J z) (p₁ W J z) (m₁ W J z)
      (Line.normal J z) (J z) e _ _ _
  intro x
  simp [magnetic,recoverB,p₀,m₀,p₁,m₁,PiLp.inner_apply,Fin.sum_univ_three,tangent]
  ring


end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse.Discrepancy.Rays.Maxwell.Plane
