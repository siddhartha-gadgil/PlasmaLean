/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularCorrectionQuadratic

/-! # The graph condition from real derivative bounds and agreement of the return maps -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace RotationSeries

theorem graph_trace {P : Angles → Angles} {Y : ℂ → Angles} {Q : Plane → Plane}
    (hit : MeetsGraphs 1 5 Q) (Ω : ℝ) (H I : ℝ → ℝ)
    (dh : Differentiable ℝ H) (di : Differentiable ℝ I)
    (deg : ∀ t, H (t+2*π) = H t+2*π) (per : Function.Periodic I (2*π))
    (hi : ∀ t, I t ∈ Icc 1 5) {a M : ℝ} (pa : 0 < a) (pm : 0 ≤ M)
    (low : ∀ t, a ≤ deriv H t) (up : ∀ t, |deriv I t| ≤ M)
    (real : ∀ t : ℝ, Y t = embedPoint (H t,I t))
    (agree : ∀ x : Plane, x.2 ∈ Icc 1 5 → P (embedPoint x) = embedPoint (Q x)) :
    GraphTrace P Y Ω (M/a) := by
  have inc : StrictMono H := strictMono_of_deriv_pos fun t => pa.trans_le (low t)
  let G := (inc.orderIsoOfSurjective H (degree_one two_pi_pos dh.continuous deg)).toHomeomorph
  refine ⟨Q,G,I,hit,di.continuous,deg,per,hi,?_,?_⟩
  · have mon : Monotone (fun t => H t - a*t) := by
      apply monotone_of_deriv_nonneg (by fun_prop)
      intro t
      rw [((dh t).hasDerivAt.fun_sub ((hasDerivAt_id' t).const_mul a)).deriv,mul_one]
      exact sub_nonneg.mpr (low t)
    intro x y
    have bound : a * |x-y| ≤ |H x-H y| := by
      rcases le_total x y with h|h
      · rw [abs_of_nonpos (sub_nonpos.mpr h),abs_of_nonpos (sub_nonpos.mpr (inc.monotone h))]
        linarith [show H x-a*x ≤ H y-a*y from mon h]
      · rw [abs_of_nonneg (sub_nonneg.mpr h),abs_of_nonneg (sub_nonneg.mpr (inc.monotone h))]
        linarith [show H y-a*y ≤ H x-a*x from mon h]
    have b := (convex_univ : Convex ℝ (univ : Set ℝ)).norm_image_sub_le_of_norm_deriv_le
      (fun t _ => di t) (fun t _ => by rw [Real.norm_eq_abs]; exact up t : ∀ t ∈ univ, ‖deriv I t‖ ≤ M)
      (mem_univ y) (mem_univ x)
    simp only [Real.norm_eq_abs] at b
    refine b.trans ?_
    change M * |x-y| ≤ M / a * |H x-H y|
    rw [div_mul_eq_mul_div,le_div_iff₀ pa,mul_assoc,mul_comm |x-y|]
    exact mul_le_mul_of_nonneg_left bound pm
  · intro t
    rw [residual,real,agree _ (hi t),← Complex.ofReal_add,real]
    rfl

end RotationSeries

end PlasmaLean.Circular.Construction.Flow
