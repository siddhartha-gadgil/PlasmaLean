/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphPulseSpace
public import PlasmaLean.Design.CircularMovingGraphPulseDilationExit

/-! # Quadratic time windows at fixed field strength under spatial dilation -/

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


open Stress CoilControl Liouville
open scoped RealInnerProductSpace


open PhaseData


theorem dilate_exit {B : Space → Space} {U : Set Space} {a β L c δ : ℝ} (pl : 0 < L)
    (h : ExitBelow (L • B) U a β 1 (c*L) δ) :
    ExitBelow (fun x => B (L⁻¹ • x)) ((fun x => L • x) '' U) a β 1 (c*L^2) δ := by
  have eq : lorentz (a*1) (cartField (L • B)) = lorentz (a*L) (cartField B) := by
    funext x i
    fin_cases i <;> simp [lorentz,cartField] <;> ring
  have old : ExitBelow B U a β L (c*L) δ := by
    unfold ExitBelow at h ⊢
    rwa [← eq]
  rw [show c*L^2 = L*(c*L) by ring]
  exact old.dilate pl

/-- The two simultaneous estimates refer to the same reference cells and
the same Maxwellian velocity weights. Only positions and time are dilated. -/
theorem quadratic_exit {ι : Type} [Finite ι] {B : Space → Space} {U : ι → Set Space}
    {a β : ι → ℝ} {δ : ℝ} (cells : ∀ i, ThermalExit B (U i))
    (ha : ∀ i, a i ≠ 0) (hb : ∀ i, 0 < β i) (pd : 0 < δ) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ L : ℝ in atTop, ∀ i,
      ExitBelow (L • B) (U i) (a i) (β i) 1 (c*L) δ ∧
      ExitBelow (fun x => B (L⁻¹ • x)) ((fun x => L • x) '' U i) (a i) (β i) 1 (c*L^2) δ := by
  obtain ⟨c,pc,go⟩ := linear_exit cells ha hb pd
  refine ⟨c,pc,?_⟩
  filter_upwards [eventually_gt_atTop (0:ℝ),go] with L pl e i using
    ⟨e i,dilate_exit pl (e i)⟩

end Persist
end PlasmaLean.Circular.Construction.Flow
