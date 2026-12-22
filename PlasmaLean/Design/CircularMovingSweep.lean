/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingStripMetric

/-! # Complex sweeps of a phase-normalized strip family -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist
open Metric PhaseData Stress

variable {p : Poly} {F : Flow p (2*π)} {R z : ℝ → ℝ → ℝ} {ι : ℝ}
  {V : Set Space} {B : Space → Space} {σ c τ β x : ℝ}
  {f : ℝ → ℝ} {r : ℝ} {H : ℝ ≃o ℝ} {d : SectionWitness F R z ι}

open CoilControl

open RotationSeries

open PlasmaLean.Circular.Construction.Flow.Cauchy


def SweepLip {E : Type} [NormedAddCommGroup E] (W : Set ℝ) (U : Set Angles)
    (G : ℝ → Angles → E) :=
  ∃ M : ℝ, 0 ≤ M ∧ (∀ y ∈ W, ∀ z ∈ U, ‖G y z‖ ≤ M) ∧
    ∀ y ∈ W, ∀ x ∈ W, ∀ z ∈ U, ‖G y z - G x z‖ ≤ M * |y-x|

def sweepArg (d : SectionWitness F R z ι) (Y : ℝ → ℂ → Angles) (y : ℝ) (z : Angles) :=
  Y (offset d y) (y*z.2-z.1)

def sweepLift {E : Type} (d : SectionWitness F R z ι) (Y : ℝ → ℂ → Angles)
    (G : ℂ × Angles → E) (y : ℝ) (z : Angles) :=
  G (z.2,sweepArg d Y y z)

variable {E : Type} [NormedAddCommGroup E] {W : Set ℝ} {U : Set Angles}
  {Y : ℝ → ℂ → Angles} {γ b D δ : ℝ} {T : Plane → Plane}

theorem PinnedStrip.sweep_bound {G : ℂ × Angles → E} {S : Set (ℂ × Angles)}
    (h : PinnedStrip T H f (offset d x) γ r b D δ Y)
    (win : ∀ y ∈ W, |offset d y-offset d x| < δ ∧ offset d y/(2*π) ∈ retained γ 6)
    (ins : ∀ y ∈ W, ∀ z ∈ U, |((y:ℂ)*z.2-z.1).im| < b ∧ (z.2,sweepArg d Y y z) ∈ S)
    {A M : ℝ} (pa : 0 ≤ A) (pm : 0 ≤ M) (tm : ∀ z ∈ U, ‖z.2‖ ≤ M)
    (sl : ∀ y ∈ W, ∀ t : ℂ, |t.im| < b → ‖deriv (Y (offset d y)) t‖ ≤ A)
    (bd : ∀ p ∈ S, ‖G p‖ ≤ M)
    (lip : ∀ p ∈ S, ∀ q ∈ S, ‖G p - G q‖ ≤ M * ‖p-q‖) :
    let C := max M (M*(A*M+D*(2*π)))
    (∀ y ∈ W, ∀ z ∈ U, ‖sweepLift d Y G y z‖ ≤ C) ∧
    ∀ y ∈ W, ∀ x ∈ W, ∀ z ∈ U, ‖sweepLift d Y G y z - sweepLift d Y G x z‖ ≤ C*|y-x| := by
  let C := M*(A*M+D*(2*π))
  refine ⟨fun y wy z uz =>
    (bd _ (ins y wy z uz).2).trans (le_max_left _ _),?_⟩
  intro y wy v wv z uz
  have cv : Convex ℝ {t : ℂ | |t.im| < b} := by
    rw [show {t : ℂ | |t.im| < b} = Complex.imCLM ⁻¹' Ioo (-b) b by
      ext t; exact abs_lt (a := t.im) (b := b)]
    exact (convex_Ioo _ _).linear_preimage Complex.imCLM.toLinearMap
  have a := cv.norm_image_sub_le_of_norm_deriv_le
    (fun t ht => (h.2.1 _ (win y wy)).1.2.2 t ht) (fun t ht => sl y wy t ht)
    (show (v:ℂ)*z.2-z.1 ∈ {t : ℂ | |t.im| < b} from (ins v wv z uz).1)
    (show (y:ℂ)*z.2-z.1 ∈ {t : ℂ | |t.im| < b} from (ins y wy z uz).1)
  rw [sub_sub_sub_cancel_right,← sub_mul,norm_mul,← Complex.ofReal_sub,Complex.norm_real,
    Real.norm_eq_abs] at a
  have bnd := h.2.2 _ (win v wv) _ (win y wy) _ (ins v wv z uz).1
  rw [show offset d y-offset d v = -(2*π)*(y-v) by unfold offset; ring,
    abs_mul,abs_neg,abs_of_pos two_pi_pos] at bnd
  refine (lip _ (ins y wy z uz).2 _ (ins v wv z uz).2).trans ?_
  rw [Prod.mk_sub_mk,sub_self,Prod.norm_def,norm_zero,max_eq_right (norm_nonneg _)]
  apply le_trans _ (mul_le_mul_of_nonneg_right (le_max_right M C) (abs_nonneg _))
  unfold C
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ((norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
    ((add_le_add a bnd).trans ?_)) pm
  exact (add_le_add (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (tm z uz) (abs_nonneg _)) pa) le_rfl).trans_eq (by ring)

theorem PinnedStrip.sweep {G : ℂ × Angles → E} {S : Set (ℂ × Angles)}
    (h : PinnedStrip T H f (offset d x) γ r b D δ Y)
    (win : ∀ y ∈ W, |offset d y-offset d x| < δ ∧ offset d y/(2*π) ∈ retained γ 6)
    (ins : ∀ y ∈ W, ∀ z ∈ U, |((y:ℂ)*z.2-z.1).im| < b ∧ (z.2,sweepArg d Y y z) ∈ S)
    {A M : ℝ} (pa : 0 ≤ A) (pm : 0 ≤ M) (tm : ∀ z ∈ U, ‖z.2‖ ≤ M)
    (sl : ∀ y ∈ W, ∀ t : ℂ, |t.im| < b → ‖deriv (Y (offset d y)) t‖ ≤ A)
    (bd : ∀ p ∈ S, ‖G p‖ ≤ M)
    (lip : ∀ p ∈ S, ∀ q ∈ S, ‖G p - G q‖ ≤ M * ‖p-q‖) :
    SweepLip W U (sweepLift d Y G) := by
  exact ⟨_,le_max_of_le_left pm,h.sweep_bound win ins pa pm tm sl bd lip⟩

theorem PinnedStrip.sweep_analytic [NormedSpace ℂ E] {G : ℂ × Angles → E}
    (h : PinnedStrip T H f (offset d x) γ r b D δ Y)
    (win : ∀ y ∈ W, |offset d y-offset d x| < δ ∧ offset d y/(2*π) ∈ retained γ 6)
    (ins : ∀ y ∈ W, ∀ z ∈ U, |((y:ℂ)*z.2-z.1).im| < b ∧ AnalyticAt ℂ G (z.2,sweepArg d Y y z)) :
    ∀ y ∈ W, AnalyticOnNhd ℂ (sweepLift d Y G y) U := by
  intro y wy z uz
  have op : IsOpen {t : ℂ | |t.im| < b} := isOpen_lt (by fun_prop) continuous_const
  have an : AnalyticAt ℂ (Y (offset d y)) ((y:ℂ)*z.2-z.1) :=
    DifferentiableOn.analyticAt (fun t ht => ((h.2.1 _ (win y wy)).1.2.2 t ht).differentiableWithinAt)
      (op.mem_nhds (ins y wy z uz).1)
  have ak : AnalyticAt ℂ (fun w : Angles => (y:ℂ)*w.2-w.1) z :=
    (analyticAt_const.mul analyticAt_snd).sub analyticAt_fst
  exact (ins y wy z uz).2.comp (f := fun w => (w.2,sweepArg d Y y w)) (x := z)
    (analyticAt_snd.prod (an.comp (f := fun w => (y:ℂ)*w.2-w.1) (x := z) ak))

end Persist
end PlasmaLean.Circular.Construction.Flow
