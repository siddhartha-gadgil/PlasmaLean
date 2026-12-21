/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Tactic.Module
public import Mathlib.Tactic.Ring

/-! # Linear and quadratic identities on the launch plane -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Polar
abbrev P := ℝ × ℝ
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

def Lin (f : P → E) : Prop :=
  ∀ z : P, f z = z.1 • f (1,0) + z.2 • f (0,1)

def Quad (f : P → E) : Prop :=
  ∀ z : P, f z = (z.1^2-z.1*z.2) • f (1,0) + (z.2^2-z.1*z.2) • f (0,1) +
    (z.1*z.2) • f (1,1)


variable {f g : P → E}

theorem Lin.pair_zero (h : Lin f) : Lin (fun z => ((0:ℝ),f z)) := by
  intro z
  exact Prod.ext (by simp) (h z)

theorem Lin.diag (h : Lin f) (L : E →L[ℝ] E →L[ℝ] F) :
    Quad (fun z => L (f z) (f z)) := by
  intro z
  have a : f (1,1) = f (1,0) + f (0,1) := by simpa using h (1,1)
  simp only [h z,a,map_add,map_smul,add_apply,smul_apply]
  module

theorem Quad.smul (h : Quad f) (a : ℝ) : Quad (fun z => a • f z) := by
  intro z
  simp only [h z]
  module

theorem Quad.add (h : Quad f) (k : Quad g) : Quad (fun z => f z + g z) := by
  intro z
  simp only [h z,k z]
  module

theorem Quad.sub (h : Quad f) (k : Quad g) : Quad (fun z => f z - g z) := by
  intro z
  simp only [h z,k z]
  module

theorem Quad.neg (h : Quad f) : Quad (fun z => -f z) := by
  intro z
  simp only [h z]
  module

theorem Quad.map (h : Quad f) (L : E →L[ℝ] F) : Quad (fun z => L (f z)) := by
  intro z
  simp only [h z,map_add,map_smul]

theorem Quad.pair_zero (h : Quad f) : Quad (fun z => ((0:ℝ),f z)) := by
  intro z
  exact Prod.ext (by simp) (h z)

variable {a b : P → ℝ}

theorem Lin.mul (h : Lin a) (k : Lin b) : Quad (fun z => a z * b z) := by
  intro z
  have u : a (1,1) = a (1,0) + a (0,1) := by simpa using h (1,1)
  have v : b (1,1) = b (1,0) + b (0,1) := by simpa using k (1,1)
  simp only [h z,k z,u,v,smul_eq_mul]
  ring

theorem Lin.add (h : Lin a) (k : Lin b) : Lin (fun z => a z + b z) := by
  intro z
  simp only [h z,k z,smul_eq_mul]
  ring

theorem Quad.const_mul (h : Quad a) (c : ℝ) : Quad (fun z => c * a z) := h.smul c

theorem Quad.mul_const (h : Quad a) (c : ℝ) : Quad (fun z => a z * c) := by
  simpa only [mul_comm c] using h.const_mul c

theorem Quad.div_const (h : Quad a) (c : ℝ) : Quad (fun z => a z / c) := by
  simpa only [div_eq_mul_inv] using h.mul_const c⁻¹

theorem Lin.sq (h : Lin a) : Quad (fun z => a z ^ 2) := by
  simpa only [pow_two] using h.mul h

end PlasmaLean.Circular.Polar
