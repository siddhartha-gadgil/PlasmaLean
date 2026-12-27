/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelColumnMomentTest

/-! # Directional kinetic tests along the translated null rays -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild
open Fields MeasureTheory Set Filter Topology Metric MaxwellGroup Flight Flight.Species
open scoped NNReal ENNReal RealInnerProductSpace ContDiff
namespace Column

open Mild.Pulse
open Average (V V_smooth)

def probeW (m q : Fin 6 → ℝ) (σ : ℝ) (j : Fin 3) (t : ℝ) (χ : Space → ℝ) : Weight :=
  fun i z => χ (z.2.1 - (σ*(z.1-t)) • axis) * weight m q σ j i z.2.2

def forceW (m q : Fin 6 → ℝ) (D H : Flight.Field) (σ : ℝ) (j : Fin 3)
    (t : ℝ) (χ : Space → ℝ) : Weight :=
  fun i z => χ (z.2.1 - (σ*(z.1-t)) • axis) *
    fderiv ℝ (weight m q σ j i) z.2.2 (Flight.force (m i) (q i) D H z.1 z.2).2

def sideW (m q : Fin 6 → ℝ) (σ : ℝ) (j : Fin 3) (t : ℝ) (χ : Space → ℝ) : Weight :=
  fun i z => fderiv ℝ χ (z.2.1 - (σ*(z.1-t)) • axis)
    (V (m i) z.2.2 - V (m i) z.2.2 2 • axis) * weight m q σ j i z.2.2

def gradientW (m q : Fin 6 → ℝ) (σ : ℝ) (j : Fin 3) (t : ℝ) (χ : Space → ℝ) : Weight :=
  fun i z => fderiv ℝ χ (z.2.1 - (σ*(z.1-t)) • axis) axis * (q i * V (m i) z.2.2 j)

end Column
end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild
