/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularCauchyReal

/-! # Cauchy matrices for the divergence and curl equations on a graph -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Cauchy
open Fields

def matrixUnit (j k : Fin 3) : Space →L[ℝ] Space :=
  (EuclideanSpace.proj k : Space →L[ℝ] ℝ).smulRight (EuclideanSpace.single j 1)

def matrixRow (i j : Fin 3) (a b : ℝ) : Space →L[ℝ] Space :=
  (1+a^2+b^2)⁻¹ • ((if i=0 then a else b) • matrixUnit j 2 - matrixUnit j i)

def matrices (i : Fin 3) (a b : ℝ) : Space →L[ℝ] Space :=
  (if i=0 then matrixUnit 0 2 else matrixUnit 1 2) - a • matrixRow i 0 a b - b • matrixRow i 1 a b + matrixRow i 2 a b

theorem matrices_analytic {a b : Plane → ℝ} {x : Plane} (ha : AnalyticAt ℝ a x)
    (hb : AnalyticAt ℝ b x) (i : Fin 3) : AnalyticAt ℝ (fun y => matrices i (a y) (b y)) x := by
  have ai : AnalyticAt ℝ (fun y => if i=0 then a y else b y) x := by
    by_cases hi : i = 0
    · simpa only [ite_eq_left hi] using ha
    · simpa only [ite_eq_right hi] using hb
  have inv : AnalyticAt ℝ (fun y => (1+a y^2+b y^2)⁻¹) x :=
    ((analyticAt_const.add (ha.pow 2)).add (hb.pow 2)).inv (by dsimp; positivity)
  have ar (j : Fin 3) : AnalyticAt ℝ (fun y => matrixRow i j (a y) (b y)) x :=
    inv.smul ((ai.smul (analyticAt_const (v := matrixUnit j 2))).sub (analyticAt_const (v := matrixUnit j i)))
  exact (((analyticAt_const (v := if i=0 then matrixUnit 0 2 else matrixUnit 1 2)).sub (ha.smul (ar 0))).sub (hb.smul (ar 1))).add (ar 2)

theorem matrices_eq (a b : ℝ) (X Y : Space) :
    let Z := matrices 0 a b X + matrices 1 a b Y
    Z 0 = X 2 - a*Z 2 ∧ Z 1 = Y 2 - b*Z 2 ∧ X 0 - a*Z 0 + (Y 1 - b*Z 1) + Z 2 = 0 := by
  have p : 0 < 1+a^2+b^2 := by positivity
  simp [matrices,matrixRow,matrixUnit]
  constructor
  · ring
  constructor
  · ring
  · field_simp
    ring

end PlasmaLean.Circular.Construction.Flow.Cauchy
