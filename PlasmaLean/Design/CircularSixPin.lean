/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularSixCompare

/-! # Fixing the angular origin in a Lipschitz comparison -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist
open Metric

open RotationSeries

theorem pin {T : Plane → Plane} {H I : ℝ → ℝ} {ω a b A s t v d : ℝ}
    {Y Z : ℂ → Angles} (z : StripLift T H I ω a b Z) (pb : 0 < b) (pa : 0 < A)
    (sl : ∀ u : ℂ, |u.im| < b → ‖deriv Z u‖ ≤ A)
    (hs : (traceReal Y s).1 = 0) (ht : (traceReal Z t).1 = 0)
    (near : ∀ u : ℂ, |u.im| < b → ‖Z (u+v)-Y u‖ ≤ d) :
    ∀ u : ℂ, |u.im| < b → ‖Z (u+t)-Y (u+s)‖ ≤ (8*A+1)*d := by
  let f := fun x => (traceReal Z x).1
  have df : Differentiable ℝ f := fun x => (z.1.1 x trivial).differentiableAt.fst
  have mono : Monotone (fun x => f x - x/8) := by
    apply monotone_of_deriv_nonneg (df.sub (differentiable_id.div_const _))
    intro x
    rw [((df x).hasDerivAt.sub ((hasDerivAt_id x).div_const 8)).deriv]
    exact sub_nonneg.mpr (z.1.2.2.1 x)
  have sm : |f (s+v)| ≤ d := by
    have h := near s (by simp [pb])
    rw [← Complex.ofReal_add] at h
    have l := (Complex.abs_re_le_norm _).trans ((norm_fst_le (Z ↑(s+v)-Y s)).trans h)
    simpa [f,traceReal,show (Y s).1.re = 0 from hs] using l
  have diff : |t-(s+v)| ≤ 8*d := by
    change f t = 0 at ht
    have h := abs_le.mp sm
    rw [abs_le]
    rcases le_total t (s+v) with h'|h' <;>
      have m : _ := mono h' <;> dsimp only at m <;> constructor <;> linarith
  intro u hu
  have cv : Convex ℝ {z : ℂ | |z.im| < b} := by
    rw [show {z : ℂ | |z.im| < b} = Complex.imCLM ⁻¹' Ioo (-b) b by
      ext x; exact abs_lt (a := x.im) (b := b)]
    exact (convex_Ioo _ _).linear_preimage Complex.imCLM.toLinearMap
  have h := cv.norm_image_sub_le_of_norm_deriv_le (fun x hx => z.2.2 x hx) (fun x hx => sl x hx)
    (show u+↑(s+v) ∈ {x : ℂ | |x.im| < b} by simpa using hu)
    (show u+t ∈ {x : ℂ | |x.im| < b} by simpa using hu)
  simp only [add_sub_add_left_eq_sub,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs] at h
  refine (norm_sub_le_norm_sub_add_norm_sub _ (Z (u+↑(s+v))) _).trans ?_
  have e := near (u+s) (by simpa using hu)
  rw [add_assoc,← Complex.ofReal_add] at e
  nlinarith

end Persist

end PlasmaLean.Circular.Construction.Flow
