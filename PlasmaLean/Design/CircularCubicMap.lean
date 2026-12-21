/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularStraightening

/-! # Homogeneous cubic maps of the section plane -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Set Harmonic Axis Filter MeasureTheory Control
open scoped Topology

def CubicMap (F : Plane → Plane) : Prop :=
  ∃ a b c d : Plane, ∀ z : Plane, F z =
    z.1^3 • a + (z.1^2*z.2) • b + (z.1*z.2^2) • c + z.2^3 • d

variable {F G : Plane → Plane}

theorem CubicMap.cont (h : CubicMap F) : Continuous F := by
  obtain ⟨a,b,c,d,h⟩ := h
  rw [funext h]
  fun_prop

theorem CubicMap.scale (h : CubicMap F) (e : ℝ) (z : Plane) : F (e • z) = e^3 • F z := by
  obtain ⟨a,b,c,d,h⟩ := h
  rw [h,h z]
  simp only [Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
  module

theorem CubicMap.add (h : CubicMap F) (g : CubicMap G) : CubicMap (F+G) := by
  obtain ⟨a,b,c,d,h⟩ := h
  obtain ⟨u,v,w,x,g⟩ := g
  refine ⟨a+u,b+v,c+w,d+x,fun z => ?_⟩
  rw [Pi.add_apply,h,g]
  module

theorem CubicMap.smul (h : CubicMap F) (r : ℝ) : CubicMap (r • F) := by
  obtain ⟨a,b,c,d,h⟩ := h
  refine ⟨r • a,r • b,r • c,r • d,fun z => ?_⟩
  rw [Pi.smul_apply,h]
  module

theorem CubicMap.sub (h : CubicMap F) (g : CubicMap G) : CubicMap (F-G) := by
  rw [sub_eq_add_neg,← neg_one_smul ℝ G]
  exact h.add (g.smul _)

end PlasmaLean.Circular.Construction.Flow
