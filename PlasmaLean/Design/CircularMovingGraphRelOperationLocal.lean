/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelOperationSI
public import PlasmaLean.Design.CircularMovingGraphRelColumnInventoryBounds
public import PlasmaLean.Design.CircularMovingGraphRelPerturbInitial

/-! # Microscopic locality for normalized lengths -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse.Operation

open Fields MeasureTheory Set Filter Topology Metric
open Flight Flight.Species Rel.Transfer Rel.Kernel.Local.Reaction
open PlasmaLean.Circular.Construction.Flow.Persist.Burn
open Planar.Kinetic GraphMetric.Cuts
open scoped NNReal ENNReal RealInnerProductSpace ContDiff

open Column Rel.Kernel

variable {a : Preparation} {c : ℝ}

/-- The three prescribed cells, evaluated on a single time slice. -/
def LocalPiece (u : ℝ → Space → Cell) (z : Zone a c 1) (w : Zone a c 0.9)
    (A O : Set Space) (t : ℝ) (x : Space) :=
  SI.System.Split A O (u t x = (inventory z).cell t)
    (u t x = (inventory w).cell t) (u t x = 0) x

/-- Locality is stated in the length units of the argument `u`. The same
statement applies in metres after restoring the spatial coordinates. -/
structure Local (u : ℝ → Space → Cell) (z : Zone a c 1) (w : Zone a c 0.9)
    (A O : Set Space) (R : ℝ) : Prop where
  /-- All six species agree in the number, energy, velocity, momentum and
  stress readings at launch. The distributions may differ in the collar. -/
  initial : ∀ᵐ x ∂volume, GraphMetric.Perturb.InitialPiece (u 0 x) z w A O x
  exterior : ∀ t ∈ Icc (0:ℝ) 10, ∀ᵐ x ∂volume, x ∉ cthickening R O → u t x = 0
  clear : ∀ t ∈ Icc (0:ℝ) 10, ∀ᵐ x ∂volume, x ∉ cthickening R (frontier A) →
    x ∉ cthickening R (frontier O) → LocalPiece u z w A O t x

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse.Operation
