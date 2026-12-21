/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularPersistRotation

/-! # The increasing angular dynamics on the central graph -/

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

theorem order_lift {T : Plane → Plane} {f : ℝ → ℝ}
    (cf : Continuous f) (pf : Function.Periodic f (2*π))
    (an : ∀ x, AnalyticAt ℝ T (x,f x))
    (inv : ∀ x, (T (x,f x)).2 = f (T (x,f x)).1)
    (inj : ∀ x y, T (x,f x) = T (y,f y) → x = y)
    (deg : ∀ x, T (x + ((2*π,0) : Plane)) = T x + ((2*π,0) : Plane)) :
    ∃ H : ℝ ≃o ℝ, (∀ x, H (x+2*π) = H x + 2*π) ∧ ∀ x, T (x,f x) = (H x,f (H x)) := by
  let g := fun x => (T (x,f x)).1
  have c : Continuous g := continuous_iff_continuousAt.mpr fun x =>
    ((an x).continuousAt.comp (f := fun y => (y,f y)) (x := x)
      (continuous_id.prodMk cf).continuousAt).fst
  have d (x) : g (x+2*π) = g x + 2*π := by
    simpa [g,pf x] using congrArg Prod.fst (deg (x,f x))
  have sur := degree_one two_pi_pos c d
  have j : Function.Injective g := fun x y e => inj x y (Prod.ext e
    ((inv x).trans ((congrArg f e).trans (inv y).symm)))
  have mono : StrictMono g := by
    intro x y xy
    by_contra! le
    obtain ⟨n,hn⟩ := exists_nat_gt ((g x-g y)/(2*π))
    have a : g x < g y + n • (2*π) := by
      rw [nsmul_eq_mul]
      linarith [(div_lt_iff₀ two_pi_pos).mp hn]
    have per : Function.Periodic (fun t => g t - t) (2*π) :=
      fun t => by simp [d]
    have e := per.nsmul n y
    have b : g x ≤ g (y+n • (2*π)) := by linarith
    obtain ⟨z,hz,ez⟩ := intermediate_value_Icc (show y ≤ y+n • (2*π) by
      rw [nsmul_eq_mul]; exact le_add_of_nonneg_right (by positivity)) c.continuousOn ⟨le,b⟩
    exact xy.not_ge ((j ez) ▸ hz.1)
  exact ⟨mono.orderIsoOfSurjective g sur,d,fun x => Prod.ext rfl (inv x)⟩

end Persist

end PlasmaLean.Circular.Construction.Flow
