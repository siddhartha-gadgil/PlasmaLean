/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalRevenueSensors

/-! # Pass from a masked discrepancy to raw cell readings -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace

open Layer
namespace Matched
open PhaseData CoilControl CoilControl.SmoothBoundary CurvedFace Dilute.FirstFlux
open Fields.QSRank Vacuum RelBackground

namespace Resolved
open Kernel Flight Flight.Species Rel.Mild MaxwellGroup
open Rel.Kernel.Local.Reaction (Parameters Activation)
open Rel.Transfer (Sensors)
open Rel.Transfer.Sensors (shift)
open scoped Interval
open Pulse SheetRun Column
open Pulse.Discrepancy Pulse.Discrepancy.Exterior Pulse.Discrepancy.Comparison
open Pulse.Exterior Mollifier
open Forms Contract
open Mild.Pulse.Spatial Cuts Bath.Burn.Retain
open Burn.Operating hiding I Layer SpatialLedger SpatialErrors
open Rel.Kernel.Local.Reaction Rel.Transfer RelJump
open MeteredRun Conduction Planar.Kinetic

namespace WallPhysical
open Angular Pulse.Every
open Discrepancy.Rays
open Average (Spacetime)

variable {τ β c ε M w Λ L F : ℝ} {v : Device τ β}
    {x : Zone v.a c 1} {y : Zone v.a c 0.9} {rate : Fin 6 → ℝ → ℝ}
    {S : ℝ → Ray.MatrixField} {u : Traces v} {J : Gaps u}
    {W : Set Space} {hi : Rel.Collision.A + 7000 ≤ F}
    {b : Family J x (Spatial.chargeUnit ε) M 10}
variable {α : Fin 6 → ℝ}

variable {K : ℝ} {d : Loaded b W S w Λ}
    {η τ₀ : ℝ} {χ : Weight}

namespace Fast.Charged
variable {u₀ u₁ : Cell} {G : Cell → ℝ} {C : ℝ≥0}
    {j k f : Species.Phase → ℝ} {Y : ℝ → RelJump.Square}
    {A D E U : Set Space} {t H : ℝ}

variable {s : Sensors} {P : Parameters} {g : Species.Momentum → ℝ}

theorem Blind.cell (i : Blind G) (l : LipschitzWith C G)
    (a : Operation.Covered P s L u₀) (b : Operation.Covered P s L u₁)
    (h : ∀ᵐ p ∂Species.μ, g p = if p.1 ≠ 5 then u₀ p - u₁ p else 0)
    (sq : IntegrableOn (fun p => (g p) ^ 2) (allSlots L) Species.μ) :
    (G u₀ - G u₁) ^ 2 ≤
      (C:ℝ) ^ 2 * (Species.μ.real (allSlots L) *
        ∫ p in allSlots L, (g p) ^ 2 ∂Species.μ) := by
  have m : MeasurableSet {p : Species.Momentum | p.1 ≠ 5} :=
    (measurableSet_singleton (5:Fin 6)).compl.preimage measurable_fst
  have k : MemLp g 1 Species.μ := by
    apply (((Lp.memLp u₀).sub (Lp.memLp u₁)).indicator m.nullMeasurableSet).ae_eq
    filter_upwards [h] with p j
    rw [j]
    by_cases h : p.1 ≠ 5 <;> simp [indicator,h]
  apply i.cell_le l k _ _ sq
  · filter_upwards [h] with p e j
    rw [e,ite_eq_left j]
  filter_upwards [h,a.support,b.support] with p e j k o
  have n : p.2 ∉ closedBall (0:Space) L := fun y => o ⟨mem_univ _,y⟩
  rw [e,j n,k n,sub_zero,ite_self]

end Fast.Charged

end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
