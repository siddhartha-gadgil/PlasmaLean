/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelColumnProjectTest

/-! # Product tests for local three-dimensional kinetic limits -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Column
open Fields MeasureTheory Set Filter Topology Metric MaxwellGroup Flight Flight.Species Average
open Kernel.Local.Reaction Planar
open scoped RealInnerProductSpace ContDiff NNReal ENNReal

/-- Product tests on a spatial ball. The test vanishes at the terminal time. -/
def ProductLaw (n : ℕ) (b T e L : ℝ) (d : Calibrated) (P : Parameters)
    (ν : Fin 6 → Space → ℝ) (E B : ℝ × Space → Space)
    (u₀ : Space → Cell) (g : Fin 6 → Spacetime → Space → ℝ) : Prop :=
  ∀ f : Species.Momentum → ℝ, Kinetic.Probe f → ∀ ψ : ℝ × Space → ℝ,
    ContDiff ℝ n ψ → HasCompactSupport ψ → (∀ x, ψ (T,x) = 0) →
    (∀ z, ψ z ≠ 0 → ‖z.2‖ < b) →
    Balance3 T
      (fun z => -transport3 f e (E z) (B z) ν
        (cellsOf L g (WithLp.toLp 2 z)) ψ z)
      (fun x => integralTest f (u₀ x) * ψ (0,x))
      (fun z => Kinetic.sourceMoment d P f (cellsOf L g (WithLp.toLp 2 z)) * ψ z)

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Column
