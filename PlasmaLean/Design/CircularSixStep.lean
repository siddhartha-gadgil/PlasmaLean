/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularSixAdvance
public import PlasmaLean.Design.CircularSixClose
public import PlasmaLean.Design.CircularPersistDivisor

/-! # Quadratic iteration step for retained rotations of exponent six -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace RotationSeries

def sixCost (M K L J : ℝ) := 2*M^4 * nonlinearCost M K L J

def shiftCost (M K e σ : ℝ) := stepRadius M K e (budget σ) / budget σ

theorem step_six {T : Plane → Plane} {H I : ℝ → ℝ}
    (hit : Persist.IntersectionData T H I) :
    ∃ δ L : ℝ, 0 < δ ∧ 0 ≤ L ∧ ∀ {P : Angles → Angles} {q : Angles → ℂ}
      {X : ℂ → Angles} {Ω γ M K J R b d a e σ : ℝ},
      (∀ x, P (embedPoint x) = embedPoint (T x)) →
      Ω/(2*π) ∈ CoilControl.retained γ 6 → 0 < γ →
      Trial P X q H I Ω γ M b d e → CloseGraph X H I a →
      StepData P X q Ω b M K γ e J R → Reality P X q →
      0 ≤ e → 0 < σ → σ ≤ 1 → 3*σ < b →
      stepRadius M K e (budget σ) ≤ R → a + shiftCost M K e σ ≤ δ →
      ∃ Y : ℂ → Angles,
        Trial P Y q H I Ω γ M (b-3*σ) (d + shiftCost M K e σ)
          (sixCost M K L J * e^2 / (budget σ)^8) ∧
        CloseGraph Y H I (a + shiftCost M K e σ) ∧
        ∀ z : ℂ, |z.im| < b-3*σ → ‖Y z - X z‖ ≤ stepRadius M K e (budget σ) := by
  obtain ⟨δ,L,pδ,pl,tr⟩ := correction_trace hit
  refine ⟨δ,L,pδ,pl,?_⟩
  intro P q X Ω γ M K J R b d a e σ agree hf pg x near h real pe p u lt fits small
  obtain ⟨pd,ds,_⟩ := budget_bounds p u
  have du := ds.trans u
  obtain ⟨Y,c⟩ := h.advance_six pg (lower_six hf pg) real pe pl p u (by linarith) fits
  have hx : ∀ z : ℂ, |z.im| < b-2*σ+2*budget σ → DifferentiableAt ℂ X z :=
    fun z hz => x.hol z (by linarith)
  have close := c.close hx pd du (by linarith) near
  have trace := tr P agree c (by linarith) close small
  refine ⟨Y,⟨fun z hz => c.hol z (by linarith),c.real,c.periods,?_,?_,?_⟩,close,
    fun z hz => c.move z (by linarith)⟩
  · intro z hz
    have mv := c.move z (by linarith)
    have bd := mv.trans ((le_div_iff₀ pd).mpr
      (mul_le_of_le_one_right ((norm_nonneg _).trans mv) du))
    exact (norm_sub_le_norm_sub_add_norm_sub _ (X z) _).trans
      ((add_le_add bd (x.close z (by linarith))).trans_eq (add_comm _ _))
  · intro z hz
    have bd := c.slope hx pd (z := z) (by linarith)
    exact (norm_sub_le_norm_sub_add_norm_sub _ (deriv X z) _).trans
      ((add_le_add bd (x.slope z (by linarith))).trans_eq (add_comm _ _))
  · intro z hz
    refine (c.defect trace z (by linarith)).trans_eq ?_
    have pm := zero_lt_one.trans_le h.one
    unfold sixCost
    field_simp

end RotationSeries

end PlasmaLean.Circular.Construction.Flow
