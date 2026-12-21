/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularModeInverse
public import PlasmaLean.Design.CircularModeDouble
public import PlasmaLean.Design.CircularModeParameter
public import PlasmaLean.Design.CircularModeShift
public import PlasmaLean.Design.CircularModeIdentity

/-! # Fourier expansion of a bounded periodic holomorphic forcing -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.CoilControl.Newton
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval

namespace StripFunction
variable {s A r σ : ℝ} {f : Angles → ℂ} (h : StripFunction s A f)
include h

theorem row_per (j : ℤ) (y : ℂ) : row f j (y+2*π) = row f j y := by
  unfold row
  simp only [h.pu]

theorem row_diff (hs : 0 < s) (j : ℤ) (y : ℂ) (hy : |y.im| < s) :
    DifferentiableAt ℂ (row f j) y :=
  coeff_diff hs (fun z hx hy => h.hol z ⟨hx,hy⟩) j hy

theorem decay (pr : 0 < r) (rs : r < s) : Decay (coeff2 f) A r 0 := by
  intro k
  have bd (y : ℂ) (hy : |y.im| < s) : ‖row f k.1 y‖ ≤ A*Real.exp (-(r*|(k.1:ℝ)|)) :=
    coeff_bound (f := fun x => f (x,y))
      (fun x hx => (h.hol (x,y) ⟨hx,hy⟩).comp x (by fun_prop)) (fun x => h.pa x y)
      (fun x hx => h.bound (x,y) ⟨hx,hy⟩) pr rs _
  have up := coeff_bound (h.row_diff (pr.trans rs) k.1) (h.row_per _) bd pr rs k.2
  rw [pow_zero,mul_one,lengthK,mul_add,neg_add,Real.exp_add,← mul_assoc]
  exact up

omit h in
theorem summable_of_decay {a : Mode → ℂ} {n : ℕ} (ha : 0 ≤ A)
    (d : Decay a A r n) (ps : 0 < σ) (us : σ ≤ 1) (sr : σ < r) : Summable a := by
  have hz : (0:Angles) ∈ strip (r-σ) := by simp [strip,sub_pos.mpr sr]
  simpa [wave] using (d.sum ha ps us hz).1

theorem expand (ha : 0 ≤ A) (rs : r < s) (ps : 0 < σ) (us : σ ≤ 1) (sr : σ < r) :
    ∀ z ∈ strip (r-σ), series (coeff2 f) z = f z := by
  have pr := ps.trans sr
  have pos := pr.trans rs
  have d := h.decay pr rs
  apply strip_identity (fun z hz => (d.diff ha ps us hz).differentiableAt)
  · exact fun z hz => h.hol z ⟨hz.1.trans (by linarith),hz.2.trans (by linarith)⟩
  intro x y
  refine (recover_two x y ?_ ?_ ?_ ?_ (summable_of_decay ha d ps us sr)).tsum_eq
  · apply continuous_iff_continuousAt.mpr
    intro t
    exact (h.hol (t,y) (by simp [strip,pos])).continuousAt.comp (f := fun u : ℝ => ((u:ℂ),(y:ℂ))) (by fun_prop)
  · intro t
    simpa using h.pa t y
  · intro j
    apply continuous_iff_continuousAt.mpr
    intro t
    exact (h.row_diff pos j t (by simp [pos])).continuousAt.comp (by fun_prop)
  · intro j t
    simpa using h.row_per j t

end StripFunction

end PlasmaLean.Circular.CoilControl.Newton
