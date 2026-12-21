/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularWireVolume

/-! # The inverse-radius probability average on a conductor cross-section -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.CoilControl
open Set Filter Topology MeasureTheory Metric

abbrev DiskPoint := EuclideanSpace ℝ (Fin 2)

def diskMass (R ρ : ℝ) := ∫ p in closedBall (0 : DiskPoint) ρ, (R + p 0)⁻¹

def diskMean {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (R ρ : ℝ)
    (g : DiskPoint → E) :=
  (diskMass R ρ)⁻¹ • ∫ p in closedBall (0 : DiskPoint) ρ, (R + p 0)⁻¹ • g p

end PlasmaLean.Circular.CoilControl
