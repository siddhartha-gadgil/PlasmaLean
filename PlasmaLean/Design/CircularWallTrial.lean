/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularWallCanonicalStep

/-! # Propagation of the launch constraint and the analytic margins -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace RotationSeries

structure WallTrial (P : Angles → Angles) (Z X : ℂ → Angles) (v : Angles)
    (Ω b d e : ℝ) : Prop where
  pin : X 0 = Z 0
  hol : ∀ z : ℂ, |z.im| < b → DifferentiableAt ℂ X z
  real : ∀ t : ℝ, RealPair (X t)
  periods : Periods P X (fun _ => 1)
  vr : RealPair v
  size : ‖v‖ ≤ d
  near : ∀ z : ℂ, |z.im| < b → ‖X z-Z z‖ ≤ d
  slope : ∀ z : ℂ, |z.im| < b → ‖deriv X z-deriv Z z‖ ≤ d
  small : ∀ z : ℂ, |z.im| < b → ‖residual (fun x => P x+v) X Ω z‖ ≤ e

variable {P : Angles → Angles} {Z X Y : ℂ → Angles} {v a : Angles} {Ω b d e σ r E : ℝ}

theorem WallTrial.weaken (h : WallTrial P Z X v Ω b d e) {D : ℝ} (le : d ≤ D) :
    WallTrial P Z X v Ω b D e :=
  { h with
    size := h.size.trans le, near := fun z hz => (h.near z hz).trans le,
    slope := fun z hz => (h.slope z hz).trans le}

theorem WallTrial.next (h : WallTrial P Z X v Ω b d e)
    (p : 0 < σ) (u : σ ≤ 1) (ar : RealPair a) (ba : ‖a‖ ≤ r)
    (pin : Y 0 = X 0) (per : Periods (fun x => P x+v) Y (fun _ => 1))
    (real : ∀ t : ℝ, RealPair (Y t))
    (mv : ∀ z : ℂ, |z.im| < b-2*σ → DifferentiableAt ℂ Y z ∧ ‖Y z-X z‖ ≤ r ∧
      ‖residual (fun x => P x+v+a) Y Ω z‖ ≤ E) :
    WallTrial P Z Y (v+a) Ω (b-3*σ) (d+r/σ) E := by
  have l : r ≤ r/σ := (le_div_iff₀ p).mpr
    (mul_le_of_le_one_right ((norm_nonneg _).trans ba) u)
  refine ⟨pin.trans h.pin,fun z hz => (mv z (by linarith)).1,real,
    ⟨per.curve,h.periods.ret,h.periods.density⟩,?_,
    (norm_add_le _ _).trans (add_le_add h.size (ba.trans l)),?_,?_,?_⟩
  · simp [RealPair,h.vr.1,h.vr.2,ar.1,ar.2]
  · intro z hz
    exact (norm_sub_le_norm_sub_add_norm_sub _ (X z) _).trans
      ((add_le_add ((mv z (by linarith)).2.1.trans l) (h.near z (by linarith))).trans_eq
        (add_comm _ _))
  · intro z hz
    have df (t : ℂ) (ht : |t.im| < b-2*σ) :
        DifferentiableAt ℂ (fun w => Y w-X w) t :=
      (mv t ht).1.sub (h.hol _ (by linarith))
    have bd := strip_deriv p df (fun t ht => (mv t ht).2.1) (z := z) (by linarith)
    rw [deriv_fun_sub (mv z (by linarith)).1 (h.hol z (by linarith))] at bd
    exact (norm_sub_le_norm_sub_add_norm_sub _ (deriv X z) _).trans
      ((add_le_add bd (h.slope z (by linarith))).trans_eq (add_comm _ _))
  · intro z hz
    simpa only [add_assoc] using (mv z (by linarith)).2.2

end RotationSeries

end PlasmaLean.Circular.Construction.Flow
