/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelMatchedMeasureObservable
public import PlasmaLean.Design.CircularMovingGraphRelSpatialStabilityActivation
public import PlasmaLean.Design.CircularMovingGraphRelOperationSources

/-! # Heat deposited by the smooth pulse on each time slice -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace
open Layer Flight.Species Kernel
namespace Matched.Resolved
open Mild Rel.Transfer Mollifier Column
open Mild.Pulse Flight Rel.Kernel.Local.Reaction PhaseData
open scoped Classical

variable {τ β c e M w Λ L F t A B C : ℝ} {v : Device τ β}
    {x : Zone v.a c 1} {y : Zone v.a c 0.9} {rate : Fin 6 → ℝ → ℝ}
    {S₀ : ℝ → Ray.MatrixField} {u : Traces v} {J : Gaps u}
    {W : Set Space} {hi : Rel.Collision.A+7000 ≤ F}
    {b₀ : Family J x e M 10} {U : ℝ → Space → Cell}

variable (g : Radials b₀ y L hi)
variable (d : BalancedPulse b₀ W S₀ w Λ L F hi rate)

def depositPrice (b : Family J x e M 10) (hi : Rel.Collision.A+7000 ≤ F) :=
  (Stability.alphaCost (gate b hi) v.a.p : ℝ)

theorem depositPrice_nonneg (b : Family J x e M 10) (hi : Rel.Collision.A+7000 ≤ F) :
    0 ≤ depositPrice b hi := NNReal.coe_nonneg _

theorem deposit_zero (b : Calibrated) : Operation.deposit b 0 = 0 := by
  rw [Operation.deposit,gate_zero,zero_mul]

include g in
theorem Radials.deposit (tr : Trace d.profile d.evolution U)
    (h : Compared U x y Λ B) (ht : t ∈ Icc 0 10) :
    ReadGap (fun z => Operation.deposit v.a.p (U t z))
      (fun z => Operation.deposit v.a.p (sharpCells x y Λ t z)) (depositPrice b₀ hi*B) := by
  have m := h.lip d.length ht (readable d.profile d.evolution tr t)
    (Stability.gatedAlpha_lip (gate b₀ hi) v.a.p) (by
      rw [Stability.gatedAlpha_eq (vacuum_covered g),deposit_zero])
  simp only [fun z => Stability.gatedAlpha_eq (g.covered d tr t z) v.a.p,
    fun z => Stability.gatedAlpha_eq (g.sharp_covered ht Λ z) v.a.p] at m
  exact m

end Matched.Resolved
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
