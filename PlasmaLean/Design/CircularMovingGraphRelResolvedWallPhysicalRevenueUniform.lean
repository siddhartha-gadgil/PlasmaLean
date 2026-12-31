/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalRevenueMeter
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastOpeningNear

/-! # Event and heating rates at arbitrary cuts off the initial collar -/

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

structure Readings (r : Physical d L hi α K) (y : Zone v.a c 0.9) (η : ℝ) : Prop where
  count : ∀ {U}, U ⊆ (expand Λ W)ᶜ → ∀ {t}, t ∈ Icc 0 10 →
    |Stability.count v.a.p b.P r.cells U t - referenceRate x y Λ U t| ≤ η
  heat : ∀ {U}, U ⊆ (expand Λ W)ᶜ → ∀ {t}, t ∈ Icc 0 10 →
    |alphaRate v.a.p r.cells U t - referenceAlpha x y Λ U t| ≤ η

theorem Controlled.rates (f : Controlled d L hi) (h : Chamber d L hi)
    (g : Radials b y L hi) (mw : MeasurableSet W) (e : 0 < η) :
    ∃ H > (0 : ℝ), ∀ α : Fin 6 → ℝ, (∀ i, 0 ≤ α i) → (∀ i, i ≠ 5 → H ≤ α i) →
      ∀ {K} (r : Physical d L hi α K), Readings r y η := by
  obtain ⟨Y,j⟩ := h.limit
  let A := responseCost b Λ L (Stability.cost (gate b hi) v.a.p b.P 1)
  let B := responseCost b Λ L (Stability.alphaCost (gate b hi) v.a.p)
  have a : 0 ≤ A := Real.sqrt_nonneg _
  have k : 0 ≤ B := Real.sqrt_nonneg _
  have u : 0 < 1 + A + B := by positivity
  have p := div_pos e u
  obtain ⟨H,q,l⟩ := f.near h j mw p
  refine ⟨H,q,?_⟩
  intro α n i K r
  have c (X : ℝ) (s : X ≤ 1 + A + B) : X * (η / (1 + A + B)) ≤ η := by
    rw [← mul_div_assoc, div_le_iff₀ u,mul_comm X]
    exact mul_le_mul_of_nonneg_left s e.le
  constructor
  · intro U s t ht
    exact ((l α n i r t ht).events h j g mw ht s).trans (c A (by linarith only [k]))
  intro U s t ht
  exact ((l α n i r t ht).deposit h j g mw ht s).trans (c B (by linarith only [a]))

end Fast.Charged

end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
