/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularSlitControl

/-! # Joint differentiability of the branch and its twist -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.CoilControl.Newton
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval

open Setup JetData
namespace ComplexMetric

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {f : ComplexMetric} {T : E → ℂ} {Z W : E → Angles} {x : E}

theorem Good.along (h : f.Good (T x) (Z x) (W x)) (dt : DifferentiableAt ℂ T x)
    (dz : DifferentiableAt ℂ Z x) (dw : DifferentiableAt ℂ W x) :
    DifferentiableAt ℂ (fun y => f.H (T y) (Z y) (W y)) x ∧
    DifferentiableAt ℂ (fun y => f.V (T y) (Z y) (W y)) x ∧
    DifferentiableAt ℂ (fun y => f.Q (T y) (Z y) (W y)) x := by
  let U := fun y => ((W y).1,(Z y).2)
  have du : DifferentiableAt ℂ U x := dw.fst.prodMk dz.snd
  have db := h.b.comp x du
  have dc := h.c.comp x du
  have dd : DifferentiableAt ℂ (fun y => f.det (U y)) x :=
    ((h.a.comp x du).mul dc).sub (db.pow 2)
  have de : DifferentiableAt ℂ (fun y => f.level (T y) (U y)) x :=
    (h.e.comp x du).add (dt.const_mul 2)
  have ds : DifferentiableAt ℂ (fun y => f.disc (T y) (U y) (W y).2) x :=
    (dc.mul de).sub (dd.mul (dw.snd.pow 2))
  have dr := (sqrt_deriv h.slit).differentiableAt.comp x ds
  have nr : f.root (T x) (U x) (W x).2 ≠ 0 := by
    rw [root,sqrt_eq_exp (Complex.slitPlane_ne_zero h.slit)]
    exact Complex.exp_ne_zero _
  simp only [H,V,Q,div_eq_mul_inv]
  exact ⟨((db.mul dw.snd).sub dr).mul (dc.inv h.nz),
    (db.add ((dd.mul dw.snd).mul (dr.inv nr))).mul (dc.inv h.nz),
    (dd.mul de).mul ((dr.pow 3).inv (pow_ne_zero _ nr))⟩

theorem Good.fixed {t : ℂ} {z w : Angles} (h : f.Good t z w) :
    DifferentiableAt ℂ (f.H t z) w ∧ DifferentiableAt ℂ (f.V t z) w := by
  have d := Good.along (T := fun _ => t) (Z := fun _ => z) (W := id) (x := w) h
    (by fun_prop) (by fun_prop) (by fun_prop)
  exact ⟨d.1,d.2.1⟩

end ComplexMetric

end PlasmaLean.Circular.CoilControl.Newton
