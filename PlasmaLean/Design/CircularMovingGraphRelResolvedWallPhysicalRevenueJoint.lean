/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalRevenuePaid
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalRevenueContact
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastOpeningClearing

/-! # A funded pulse, thermal arrivals and Maxwell radiation at fixed geometry -/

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

/-- With a fixed prepared launch, all the listed conclusions hold for one
pulse, even with a freely streaming neutron population. The bound K is
independent of the requested accuracy and all six rates. -/
theorem fixed_gain (b : Family J x (Spatial.chargeUnit ε) M 10) (cover : Covers b y)
    (pw : 0 < w) :
    ∃ L₀ > b.Q + 2, ∀ L ≥ L₀, ∀ F ≥ L, ∀ hi : Rel.Collision.A + 7000 ≤ F,
    ∀ {Λ : ℝ} {W : Set Space} {S : ℝ → Ray.MatrixField} (d : Loaded b W S w Λ),
    Bornology.IsBounded W → MeasurableSet W → Surplus d y → Reserve d →
    ∀ δ > (0 : ℝ), ∀ l ≥ (1 : ℝ), 240 * WallBirth.bound b.P ≤ l →
    ∃ K ≥ (0 : ℝ), ∀ η > (0 : ℝ), ∃ H > (0 : ℝ), ∀ α : Fin 6 → ℝ, (∀ i, 0 ≤ α i) →
    (∀ i, i ≠ 5 → H ≤ α i) →
    ∃ r : Physical d L hi α K, Contact r δ l ∧ Funded r ∧
      (∫ t in (0:ℝ)..10, ‖r.evolution.J t‖) ≤ η ∧
      ∀ t ∈ Icc (0:ℝ) 10, Wave.Approx r t η ∧
        ∀ D ⊆ Wave.cleared d t, Wave.Quiet r D t η := by
  obtain ⟨L₀,o,h⟩ := fixed_charged b pw
  refine ⟨L₀,o,?_⟩
  intro L z F f hi Λ W S d bw mw p q δ n l a m
  obtain ⟨g,r,_⟩ := h L z F f hi d
  obtain ⟨K,k,A,i,j⟩ := contact g n a m
  obtain ⟨B,_,v⟩ := r.paid g cover f bw mw p q
  refine ⟨K,k,?_⟩
  intro η e
  obtain ⟨C,_,u⟩ := Wave.charged_current_small g r e
  obtain ⟨D,_,y⟩ := Wave.charged_clearing g r e
  refine ⟨max (max A B) (max C D),i.trans_le ((le_max_left ..).trans (le_max_left ..)),?_⟩
  intro α t z
  have x (i) (w : i ≠ 5) := max_le_iff.mp (z i w)
  obtain ⟨r',m⟩ := j α t fun i w => (max_le_iff.mp (x i w).1).1
  exact ⟨r',m,v α t (fun i w => (max_le_iff.mp (x i w).1).2) r',
    u α t (fun i w => (max_le_iff.mp (x i w).2).1) r',
    y α t (fun i w => (max_le_iff.mp (x i w).2).2) r'⟩

end Fast.Charged

end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
