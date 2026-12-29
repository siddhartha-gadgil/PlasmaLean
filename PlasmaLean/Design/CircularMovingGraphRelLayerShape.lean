/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelLaunchZone

/-! # Dipole and traceless quadrupole modulation of a common radial spectrum -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace

namespace Layer


variable {ι : Type} [Fintype ι]

def tracefree (b u : Space) : ℝ :=
  ⟪b,u⟫^2 - ‖b‖^2 * ‖u‖^2 / 3

def tensor (c : ι → ℝ) (b : ι → Space) (u : Space) : ℝ :=
  ∑ i, c i * tracefree (b i) u

def shape (N : ℝ) (a : Space) (c : ι → ℝ) (b : ι → Space) (u : Space) : ℝ :=
  N + ⟪a,u⟫ + tensor c b u

end Layer

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
