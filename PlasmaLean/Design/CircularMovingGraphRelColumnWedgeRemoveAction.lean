/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelColumnWedgeRemoveTest

/-! # Angular and transport commutators in the signed weak estimate -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Column.Change
open Fields MeasureTheory Set Filter Topology Real Metric
open scoped ENNReal ContDiff

open Planar Flight Flight.Species Rel.Kernel Kernel.Local.Reaction
open scoped NNReal RealInnerProductSpace Convolution

namespace Wedge.Remove

abbrev Angular := (Space → ℝ) → Space → ℝ

def Commutes (A : Angular) : Prop :=
  ∀ (b : ℝ) f p, A (fun y => χ b y * f y) p = χ b p * A f p

theorem jump_commutes (ν : Space → ℝ) (δ : ℝ) :
    Commutes (fun f p => AngleTest.operator f p (ν p) δ) :=
  fun b f p => jump b f p (ν p) δ

theorem lap_commutes (ν : Space → ℝ) :
    Commutes (fun f p => ν p * AngleTest.lap f p) := by
  intro b f p
  dsimp only
  rw [lap,mul_left_comm]

def action (V : Domain → Point) (A : Angular) (φ : Domain → ℝ) (z : Domain) :=
  fderiv ℝ φ z (1,V z) + A (sliceP φ z) z.2.2

/-- The terms are signed. The last coefficient can account for a field error
against the absolute momentum derivative of a comparison test. -/
def stage (V : Domain → Point) (A : Angular) (m g h φ : Domain → ℝ) (z : Domain) :=
  m z * action V A φ z + g z * φ z + h z * ‖grad φ z‖

variable {V : Domain → Point} {A : Angular} {m g h φ : Domain → ℝ}
  {b : ℝ} {z : Domain}

theorem action_mask (V : Domain → Point) (c : Commutes A) (l : 0 < b)
    (d : DifferentiableAt ℝ φ z) :
    action V A (mask b φ) z = χ b z.2.2 * action V A φ z +
      φ z * fderiv ℝ (χ b) z.2.2 (V z).2 := by
  have e : sliceP (mask b φ) z = fun x => χ b x * sliceP φ z x := rfl
  rw [action,dmask l d,e,c,action]
  change χ b z.2.2 * fderiv ℝ φ z (1,V z) + φ z * fderiv ℝ (χ b) z.2.2 (V z).2 + _ = _
  ring

theorem stage_sub (V : Domain → Point) (m g h : Domain → ℝ)
    (c : Commutes A) (l : 0 < b) (d : DifferentiableAt ℝ φ z) :
    stage V A m g h (mask b φ) z - mask b (stage V A m g h φ) z =
      m z * φ z * fderiv ℝ (χ b) z.2.2 (V z).2 +
      h z * (‖grad (mask b φ) z‖ - χ b z.2.2 * ‖grad φ z‖) := by
  change _ - χ b z.2.2 * stage V A m g h φ z = _
  rw [stage,stage,action_mask V c l d]
  simp only [mask]
  ring

theorem stage_error (V : Domain → Point) (m g h : Domain → ℝ)
    (c : Commutes A) (l : 0 < b) (d : DifferentiableAt ℝ φ z) :
    ‖stage V A m g h (mask b φ) z - mask b (stage V A m g h φ) z‖ ≤
      (|m z| * ‖(V z).2‖ + |h z|) * |φ z| * cost b z := by
  rw [stage_sub V m g h c l d]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul,norm_mul,norm_mul]
  have u : ‖fderiv ℝ (χ b) z.2.2 (V z).2‖ ≤ cost b z * ‖(V z).2‖ :=
    ContinuousLinearMap.le_opNorm _ _
  have v : ‖‖grad (mask b φ) z‖ - χ b z.2.2 * ‖grad φ z‖‖ ≤ |φ z| * cost b z :=
    grad_error l d
  refine (add_le_add (mul_le_mul_of_nonneg_left u (by positivity))
    (mul_le_mul_of_nonneg_left v (norm_nonneg _))).trans ?_
  simp only [Real.norm_eq_abs]
  exact le_of_eq (by ring)

end Wedge.Remove
end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Column.Change
