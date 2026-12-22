/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularWallCutTests

/-! # Equivalence of continuous cut constraints and closed-form moments -/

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

theorem CutTests.iff_moments {Q : BoxPoint → Space} {F G : Space → Space} (t : CutTests Q F G)
    (cq : ContDiff ℝ 1 Q) (ang : Angles Q) (inj : InjOn Q (openCell 1))
    {B V : Space → Space} {W Z : BoxPoint → BoxPoint} (w : BoxFlux 1 W) (z : BoxFlux 1 Z)
    (ref : ∀ p ∈ cutBox 1, fderiv ℝ Q p (W p) = boxJac cartEquiv Q p • B (Q p))
    (mov : ∀ p ∈ cutBox 1, fderiv ℝ Q p (Z p) = boxJac cartEquiv Q p • V (Q p)) :
    TwoCuts 1 W Z ↔ Moments (Q '' cutBox 1) B V := by
  refine ⟨fun h => h.moments cq ang inj w z ref mov,fun m => ?_⟩
  obtain ⟨a,b⟩ := t.2.2 B W w ref
  obtain ⟨c,d⟩ := t.2.2 V Z z mov
  have nz : 2*π ≠ 0 := by positivity
  exact ⟨mul_left_cancel₀ nz (a.symm.trans ((m F t.1).symm.trans c)),
    mul_left_cancel₀ nz (b.symm.trans ((m G t.2.1).symm.trans d))⟩

theorem LeastShell.cut_values {Q : BoxPoint → Space} {F G : Space → Space} (t : CutTests Q F G)
    {B : Space → Space} {W : BoxPoint → BoxPoint} (w : BoxFlux 1 W)
    (ref : ∀ p ∈ cutBox 1, fderiv ℝ Q p (W p) = boxJac cartEquiv Q p • B (Q p))
    {v : ShellL2 (Q '' cutBox 1)} (a : LeastShell (Q '' cutBox 1) B v) :
    (∫ y in Q '' cutBox 1, inner ℝ (v y) (F y)) = 2*π * firstCut 1 W 0 ∧
    (∫ y in Q '' cutBox 1, inner ℝ (v y) (G y)) = 2*π * secondCut 1 W 0 := by
  rw [a.1 F t.1,a.1 G t.2.1]
  exact t.2.2 B W w ref

theorem CurvedFace.displaced_tests (i : CurvedFace) {d : ℝ} (sep : i.UniqueBand d)
    {b : Label} (hb : Height b d) {Φ : Space ≃ₜ Space} (reg : ContDiff ℝ 1 Φ)
    (inj : InjOn (i.tube ∘ stretch b) (openCell 1))
    (nz : ∀ p ∈ cutBox 1, boxJac cartEquiv (Φ ∘ (i.tube ∘ stretch b)) p ≠ 0) :
    ∃ F G, CutTests (Φ ∘ (i.tube ∘ stretch b)) F G := by
  have cp : ContDiff ℝ 1 (i.tube ∘ stretch b) :=
    (i.tube_analytic i.normal_analytic).contDiff.comp (stretch_regular hb.reg)
  apply ((i.stretch_seams sep hb).post Φ).cut_tests (reg.comp cp) _
    (Φ.injective.injOn.comp inj (mapsTo_univ _ _)) nz
  constructor <;> intros <;> simp only [Function.comp_apply,stretch,hb.px,hb.py,
    i.tube_angles.1,i.tube_angles.2]

end Persist

end PlasmaLean.Circular.Construction.Flow
