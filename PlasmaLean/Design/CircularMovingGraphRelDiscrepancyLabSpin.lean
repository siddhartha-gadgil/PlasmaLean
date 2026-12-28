/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelDiscrepancyLabSupport
public import PlasmaLean.Design.CircularMovingGraphRelColumnTensorLimit

/-! # Spacetime evaluation of the physical angular term -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse.Discrepancy.Rays
open Fields MeasureTheory Set Filter Topology Real Metric Planar
open MaxwellGroup Flight Flight.Species RelJump MaxwellGroup.Kirchhoff Retarded
open Average (Spacetime)
open scoped ENNReal ContDiff RealInnerProductSpace

namespace Lab
open Column Rel.Kernel Rel.Kernel.Local.Reaction Rel.Transfer Sample Transport

variable {S T t L C R e r : ℝ} {g Q : SpaceSlots} {τ : ℕ → ℝ} {f : ℕ → ℝ → Total}
    {a : ℕ → Space} {s : Sensors} {P : Parameters} {F : Fin 6 → ℕ → Spacetime → Space → ℝ}
    {z : ℕ → ℕ} {d : Calibrated} {D : Set Space} {b : Space}
    {rate : Fin 6 → ℝ → ℝ} {U : Spacetime → Values} {ψ : ℝ × Space → ℝ}
    {j : Species.Momentum → ℝ} {χ : Space → ℝ} {init : Space → Cell}
    {H : Space → Space} {Y : Space → MaxwellGroup.Fiber} {G : Species.Phase → ℝ}
    {V : MaxwellGroup.State} {J : ℝ → MaxwellGroup.State}


theorem spin_slice (h : ∀ i, LimitBox C (g i)) (L : ℝ) (rate : Fin 6 → ℝ → ℝ)
    (φ : Weight) (y : ℝ × Space) :
    slice (spinPart L g rate φ) y =
      cellLap φ rate (WithLp.toLp 2 y) (cellsOf L g (WithLp.toLp 2 y)) := by
  apply Finset.sum_congr rfl
  intro i _
  apply integral_congr_ae
  filter_upwards [cropped_slot h L (WithLp.toLp 2 y) i] with p e
  rw [e]
  rfl

variable (w : Sample τ f S L C a s P F z g) (l : Localized t D χ j ψ) (c : IsCompact D)
include w l c

theorem spin_amount (lt : t ≤ S) (pr : L ≤ R)
    (sg : Sample.Singular L rate) (mr : ∀ i, Measurable (rate i)) :
    amount t R D (spinPart L g rate (Column.tensor ψ j)) =
      angularLimit t L g (Column.tensor ψ j) rate := by
  obtain ⟨i,a⟩ := tensor_limit w lt l.probe l.smooth l.compact mr sg
  rw [a,Column.strip,integral_prod _ i,
    iterated c (spin_int l c w.bound sg pr) (spin_off l c g rate pr)]
  simp_rw [spin_slice w.bound]

end Lab

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse.Discrepancy.Rays
