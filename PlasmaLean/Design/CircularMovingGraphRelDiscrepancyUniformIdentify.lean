/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelDiscrepancyUniformPrefix

/-! # Uniform cone convergence on an identified planar comparison patch -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse.Discrepancy.Uniform
open Fields MeasureTheory Set Filter Topology Metric Planar Column Sheet Discrepancy.Comparison Lateral
open MaxwellGroup Flight Flight.Species RelJump
open Average (Spacetime)
open scoped ENNReal ContDiff RealInnerProductSpace
open Sample Transport

open Column Column.Sheet Column.Change Rel.Transfer Rel.Kernel Rel.Kernel.Local.Reaction Planar
open Column.Change.WeakSpin

variable {T e B P N Z L : ℝ} {d : Calibrated} {par : Parameters}
    {angle : Fin 6 → ℝ → ℝ} {H : ℝ → Space} {l r₀ : Seed (charges e)}
    (c : Coordinates) (r : Realization T e B P N Z L d par angle H l r₀)
    {Q : Fin 6 → ℝ × ℝ → Space → ℝ}
    {S A C R ε K : ℝ} {τ : ℕ → ℝ} {f : ℕ → ℝ → Total} {a : ℕ → Space}
    {s : Sensors} {g : Fin 6 → Spacetime → Space → ℝ}
    {F : Fin 6 → ℕ → Spacetime → Space → ℝ} {z ι : ℕ → ℕ}
    {M : Fin 6 → XP → ℝ} {δ : ℕ → ℝ}
    {D : Set Space} {φ χ : Weight} {ψ : Spacetime → ℝ} {W : Fin 6 → ℝ → ℝ}
    {U : Spacetime → Values} {V : ℕ → Spacetime → Values} {F₀ : ℕ → Discrepancy.Comparison.Profile}

variable {Y : ℝ} {α : Fin 6 → ℝ} {m : Fin 6 → Wedge.Remove.Domain → ℝ} {f₁ : Cone.Box}


def line (i : Fin 6) (x : Domain) := Change.density L (linePhase r.b r.g) i x.1 (c.O x.2)

theorem density_rotation {g : Fin 6 → ℝ × ℝ → Space → ℝ} (w : Kinetic.PhaseBox C g)
    (i : Fin 6) (L : ℝ) :
    Measurable (fun x : Domain => Change.density L g i x.1 (c.O x.2)) := by
  have hm : Measurable (fun x : Domain => (x.1,c.O x.2)) :=
    measurable_fst.prodMk (c.O.continuous.measurable.comp measurable_snd)
  have j := (Change.density_meas w i L).comp hm
  exact j

theorem line_meas (i : Fin 6) : Measurable (line c r i) :=
  density_rotation c r.solution.bounds.phase i L

theorem line_bound (i : Fin 6) (x : Domain) : |line c r i x| ≤ |r.C| := by
  unfold line Change.density
  by_cases h : c.O x.2 ∈ closedBall (0:Space) L
  · rw [indicator_of_mem h]
    have b := (r.solution.bounds.phase i).2 x.1 (c.O x.2)
    exact (abs_of_nonneg b.1).trans_le (b.2.trans (le_abs_self _))
  rw [indicator_of_notMem h,abs_zero]
  exact abs_nonneg _


end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse.Discrepancy.Uniform
