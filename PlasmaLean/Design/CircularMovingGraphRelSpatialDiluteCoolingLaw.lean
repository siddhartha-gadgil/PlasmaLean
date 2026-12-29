/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialDiluteCooling

/-! # A sharp saturation threshold and unchanged six-population source -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Bath.Burn Bath.Burn.Rel Rel.Mild CoilControl
open Rel.Kernel.Local.Reaction (Parameters)
open Rel.Transfer (Sensors)
open Fields MeasureTheory Set Filter Topology Metric Flight Flight.Species
open Pulse Cuts PhaseData
open Burn.Operating hiding I Layer SpatialLedger SpatialErrors
open Spatial Stress Forms Contract Design.RationalStellarator PolynomialField
open Rel.Kernel Vacuum Bath.Burn.Retain MeteredRun
open scoped NNReal RealInnerProductSpace
open MaxwellGroup Column

open scoped ContDiff ENNReal
namespace Dilute


open Rel.Transfer Rel.Kernel.Local.Reaction
open PlasmaLean.Circular.Construction.Flow.Persist.Burn
open Real

namespace Cooling

variable {a : Preparation} {c N t : ℝ} {P : Parameters} {z : Zone a c N}
    {p : Inventory z} {b : Calibrated} {u : Cell} {ℓ : ℝ}

/-- Both mechanisms act by the same number-preserving cold electron
replacement operator. An energy equality by itself would be weaker. -/
def law (b : Calibrated) (P : Parameters) (u : Cell) (ℓ : ℝ) (y : Flight.Species.Momentum) :=
  rawGate b u * (
    Kernel.Local.Reaction.physical P (fun p => u (0,p)) (fun p => u (1,p)) y +
    3 * (rawFast u * place 3 b.ash.density y - place 4 Window.alphaGate y * u y) +
    removed b P u ℓ / (rawCount u 2 * (rawMean u - b.low.energy)) *
      (rawCount u 2 * place 2 b.low.density y - place 2 (fun _ => 1) y * u y) +
    rawDeposit u / (rawCount u 2 * (b.high.energy - rawMean u)) *
      (rawCount u 2 * place 2 b.high.density y - place 2 (fun _ => 1) y * u y))

theorem extracted (v : 1 ≤ excess b P u) (g : rawGate b u = 1) :
    Operation.extracted b P u = excess b P u := by
  rw [Operation.extracted,Operation.removed,rawLoss,Operation.radiation,g,one_mul,one_mul,
    ← nominal,removed,controller,sub_zero,smoothTransition.one_of_one_le v]
  ring

theorem threshold (v : 1 ≤ excess b P u) (g : rawGate b u = 1) :
    (1 ≤ excess b P u - ℓ ↔ ℓ ≤ Operation.extracted b P u - 1) ∧
    ((∃ X : ℝ, 0 ≤ X ∧ rawRadiation u + ℓ + X = rawRemoved b P u) ↔
        ℓ ≤ Operation.extracted b P u) := by
  have h : rawRemoved b P u = rawRadiation u + excess b P u := by
    rw [← nominal,removed,controller,sub_zero,smoothTransition.one_of_one_le v,add_zero,mul_one]
  rw [extracted v g,h]
  constructor
  · constructor <;> intro a <;> linarith
  constructor
  · rintro ⟨X,l,e⟩
    linarith
  intro a
  exact ⟨_,sub_nonneg.mpr a,by ring⟩

theorem respond (v : 7.929 < excess b P u) (j : 1 < excess b P u - ℓ) :
    1 < controller b P u ℓ ∧
    controller b P u ℓ = controller b P u 0 - ℓ ∧
    removed b P u ℓ = rawRemoved b P u ∧
    law b P u ℓ = rawLaw b P u := by
  have h (r : ℝ) (a : 1 < excess b P u - r) :
      controller b P u r = excess b P u - r := by
    rw [controller,smoothTransition.one_of_one_le a.le,mul_one]
  have f := h ℓ j
  have g := h 0 (by linarith)
  have k : removed b P u ℓ = rawRemoved b P u := by
    rw [← nominal,removed,removed,f,g]
    ring
  refine ⟨f.symm ▸ j,by rw [f,g,sub_zero],k,?_⟩
  funext y
  rw [law,rawLaw,k]

end Cooling

end Dilute
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
