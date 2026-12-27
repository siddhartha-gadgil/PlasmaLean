/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelColumnCellPacketTest

/-! # Measure laws of the six homogeneous populations -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild
open Fields MeasureTheory Set Filter Topology

open Metric Real
open scoped NNReal
open scoped Interval
open MaxwellGroup Flight Flight.Species
open scoped ENNReal

namespace Column

open Metric
open scoped RealInnerProductSpace ContDiff
open Rel.Kernel Rel.Kernel.Local

variable {a : Preparation} {c N t : ℝ} (z : Zone a c N)

def speciesLaw : Fin 6 → ℝ → Measure Space :=
  ![z.deuterons,z.tritons,z.electronFlow,z.slow,z.helium,z.neutral]

theorem species_zero (i : Fin 6) : speciesLaw z i 0 = initialLaw z i := by
  fin_cases i <;> rfl

abbrev Inventory := ∀ i, PacketPath 10 (speciesLaw z i)

end Column

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild
