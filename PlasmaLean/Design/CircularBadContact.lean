/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularBadEndpoints
public import PlasmaLean.Design.CircularTraceContact

/-! # Strict contraction at a contact of two zero-period fields -/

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

theorem trace_contact {K X Y : ℝ × ℝ → Space}
    (tx : ∃ m, TraceForm K X 1 m) (ty : ∃ n, TraceForm K Y 1 n)
    (strict : ∀ q, ‖X q‖^2 < ‖Y q‖^2) :
    ∃ q, ∃ r : ℝ, X q = r • Y q ∧ |r| < 1 := by
  obtain ⟨m,h⟩ := tx
  obtain ⟨n,g⟩ := ty
  have nz : n ≠ 0 := by
    rintro rfl
    obtain ⟨q,e⟩ := g.zero_period
    have l := strict q
    rw [e,norm_zero] at l
    nlinarith [sq_nonneg ‖X q‖]
  obtain ⟨q,e⟩ := h.contact g nz
  refine ⟨q,m/n,e,?_⟩
  have l := strict q
  rw [e,norm_smul,Real.norm_eq_abs] at l
  by_contra! le
  exact (not_lt_of_ge (pow_le_pow_left₀ (norm_nonneg _) (le_mul_of_one_le_left
    (norm_nonneg (Y q)) le) 2)) l

end Persist

end PlasmaLean.Circular.Construction.Flow
