/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularWallWeakShell

/-! # The physical pairing and uniqueness of the weak minimum -/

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

theorem LeastShell.unique {D : Set Space} {B : Space → Space} {v w : ShellL2 D}
    (a : LeastShell D B v) (b : LeastShell D B w) : v = w := by
  have e := a.2.2 w b.1
  have f := b.2.2 v a.1
  rw [norm_sub_rev] at e
  exact sub_eq_zero.mp (norm_eq_zero.mp (by nlinarith : ‖v-w‖ = 0))

theorem LeastShell.pair {D U : Set Space} {Φ : Space ≃ₜ Space} {Y B : Space → Space}
    {v : ShellL2 (Φ '' D)} (a : LeastShell (Φ '' D) B v)
    (vac : VacuumField U Y) (inc : Φ '' D ⊆ U)
    (reg : ContDiff ℝ 1 Φ) {γ : ℝ} {u : RegionStep γ} {E : Set Space}
    (m : u.Mapped D E Y) (eb : u.B = B ∘ Φ) (ex : u.X = Y ∘ Φ)
    (ej : u.J = fun y => |(fderiv ℝ Φ y).det|) :
    (∫ y in Φ '' D, inner ℝ (v y) (Y y)) = ∫ y in D, ‖Y y‖^2 := by
  have test : ClosedTest (Φ '' D) Y := ⟨U,vac.isOpen,inc,
    vac.contDiffOn.of_le (by norm_num),vac.curl_eq_zero⟩
  rw [a.1 Y test,integral_image_eq_integral_abs_det_fderiv_smul volume m.measurable
    (fun x _ => (reg.differentiable one_ne_zero x).hasFDerivAt.hasFDerivWithinAt)
    Φ.injective.injOn]
  have eq := u.pair
  rw [m.measure,eb,ex,ej] at eq
  refine eq.trans (setIntegral_congr_fun m.measurable ?_)
  obtain ⟨_,_,go⟩ := m.map
  intro y hy
  simp only [(go y hy).2.2.1]

end Persist

end PlasmaLean.Circular.Construction.Flow
