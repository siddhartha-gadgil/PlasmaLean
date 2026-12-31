/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastFreezeFuelData
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallTailSource

/-! # Radial fuel monotonicity as an order inequality in phase space -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace

open scoped Classical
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



variable {X Z : RelJump.Square}

/-- Positive tests supported on the fuel slots. -/
def FuelTest (Z : RelJump.Square) : Prop :=
  ∀ᵐ u ∂Species.ν, 0 ≤ Z u ∧ (Z u ≠ 0 → u.2.1 = 0 ∨ u.2.1 = 1)

theorem fuel_derivative (s : Inventory.ReactionSlice b L X Z) :
    ∀ᵐ p ∂Species.ν, (p.2.1 = 0 ∨ p.2.1 = 1) → Z p ≤ 0 := by
  obtain ⟨U,_,o⟩ := s
  have m : MeasurableSet {p : Species.Phase | p.2.1 = 0 ∨ p.2.1 = 1} :=
    (measurable_snd.fst (measurableSet_singleton (0:Fin 6))).union
      (measurable_snd.fst (measurableSet_singleton (1:Fin 6)))
  have k : MeasurableSet {p : Species.Phase | (p.2.1 = 0 ∨ p.2.1 = 1) → Z p ≤ 0} := by
    simp only [imp_iff_not_or]
    exact m.compl.union (measurableSet_le (Lp.stronglyMeasurable Z).measurable measurable_const)
  apply (Measure.ae_prod_iff_ae_ae k).mpr
  filter_upwards [o] with z l
  filter_upwards [l.2,WallTail.source_le v.a.p l.1] with p x y j
  change (p.1 = 0 ∨ p.1 = 1) at j
  rw [x]
  rcases j with j|j <;> apply y <;> norm_num [WallTail.outside,Rel.Kernel.Local.Reaction.place,j]

theorem fuel_test_monotone (h : Chamber d L hi) (f : L ≤ F) (y : Isotropic d L hi Y)
    (q : FuelTest Z) :
    AntitoneOn (fun t => ⟪Z,Y t⟫) (Icc (0:ℝ) 10) := by
  obtain ⟨V,_,k⟩ := Inventory.reaction_derivative h f y
  let o := innerSL ℝ Z
  have p : ContinuousOn (o ∘ Y) (Icc (0:ℝ) 10) := o.continuous.comp_continuousOn y.continuous
  refine antitoneOn_of_hasDerivWithinAt_nonpos (f':=fun t => ⟪Z,V t⟫) (convex_Icc ..) p ?_ ?_
  · rw [interior_Icc]
    intro t h
    exact (o.hasFDerivAt.comp_hasDerivAt t (k t h).1).hasDerivWithinAt
  rw [interior_Icc]
  intro t h
  rw [L2.inner_def]
  apply integral_nonpos_of_ae
  filter_upwards [q,fuel_derivative (k t h).2] with p r e
  change ⟪Z p,V t p⟫ ≤ 0
  rw [Real.inner_apply]
  by_cases n : Z p = 0
  · simp [n]
  exact mul_nonpos_of_nonneg_of_nonpos r.1 (e (r.2 n))

end Fast.Charged
end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
