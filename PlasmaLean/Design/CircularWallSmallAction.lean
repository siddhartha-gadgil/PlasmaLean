/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularWallSmallTest
public import PlasmaLean.Design.CircularWallTestBound

/-! # Control of closed tests in thin shells -/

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

namespace CurvedFace

def Detects (i : CurvedFace) (G : Plane → ℂ) :=
  ∃ A B : Space → Space, ClosedTest (range i.toTestFace.map) A ∧
    ClosedTest (range i.toTestFace.map) B ∧
    ∀ q, G q = (inner ℝ (i.Y (i.toTestFace.map q)) (A (i.toTestFace.map q)) : ℝ) +
      (inner ℝ (i.Y (i.toTestFace.map q)) (B (i.toTestFace.map q)) : ℝ) * Complex.I

def Action (i : CurvedFace) (D : Set Space) (v : ShellL2 D) (Z : Space → Space)
    (Φ : ℝ → Space ≃ₜ Space) :=
  ∀ F, ClosedTest D F → (∫ x in D, inner ℝ (v x) (F x)) =
    i.surfaceRate Φ (fun x => inner ℝ (Z x) (F x))

theorem small_action (i : CurvedFace) {F : Space → Space}
    (t : ClosedTest (range i.toTestFace.map) F) {ε : ℝ} (pe : 0 < ε) :
    ∃ V : Set Space, IsOpen V ∧ range i.toTestFace.map ⊆ V ∧
    ∀ D ⊆ V, IsCompact D → ∀ (v : ShellL2 D) (Z : Space → Space) (Φ : ℝ → Space ≃ₜ Space),
      i.Action D v Z Φ →
      (i.surfaceRate Φ (fun x => inner ℝ (Z x) (F x)))^2 ≤ ‖v‖^2 * ε := by
  obtain ⟨Ω,op,sub,c,curl⟩ := t
  obtain ⟨V,ov,sv,inc,bd⟩ := i.small_test op sub c.continuousOn pe
  refine ⟨V,ov,sv,?_⟩
  intro D hd cp v Z Φ act
  have test : ClosedTest D F := ⟨Ω,op,hd.trans inc,c,curl⟩
  rw [← act F test]
  exact (shell_test_bound v (test.mem cp)).trans
    (mul_le_mul_of_nonneg_left (bd D hd cp).le (sq_nonneg _))

end CurvedFace

end Persist

end PlasmaLean.Circular.Construction.Flow
