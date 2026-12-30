/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedPassageRiceEulerMonotone

/-! # The marked Rice formula for all nonnegative Borel observables -/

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
open scoped Classical

namespace Resolved
open Kernel Flight Flight.Species Rel.Mild MaxwellGroup
open Rel.Kernel.Local.Reaction (Parameters Activation)
open Rel.Transfer (Sensors)
open Rel.Transfer.Sensors (shift)
open scoped Interval

open Pulse SheetRun Column
open Pulse.Discrepancy Pulse.Discrepancy.Exterior Pulse.Discrepancy.Comparison
open Pulse.Exterior Mollifier
variable {τ β c ε M w Λ L F : ℝ} {v : Device τ β}
    {x : Zone v.a c 1} {y : Zone v.a c 0.9} {rate : Fin 6 → ℝ → ℝ}
    {S : ℝ → Ray.MatrixField} {u : Traces v} {J : Gaps u}
    {W : Set Space} {hi : Rel.Collision.A+7000 ≤ F}
    {b : Family J x (Spatial.chargeUnit ε) M 10} {a : Space} {z : ℝ → Space → Cell}

open Forms Contract

open Mild.Pulse.Spatial Cuts Bath.Burn.Retain
open Burn.Operating hiding I Layer SpatialLedger SpatialErrors
variable {α : Fin 6 → ℝ} {d : BalancedPulse b W S w Λ L F hi (fun i t => α i/t^3)}

variable {A D : Set Space} {i : Fin 4} {n : Space} {ℓ : ℝ}
open Gross.Tree.Kinetic
namespace Orbit.Magnetic.Passage

namespace Rice
open Gross Gross.Tree Gross.Transition
open CoilControl.Newton Sheet
open scoped Classical
variable {X : Gross.Angle → Space} {R Z : ℝ → ℝ → ℝ} {σ : ℝ}

namespace Encounter
variable {k : Preparation} {P : Measure Kinetic.Book} {g u₀ : Kinetic.State → ℝ}
  {j : Chart A X} {ξ : Zone k c 1}

/-- Includes exact phase bins, hard thresholds, continuous and
discontinuous time gates, and unbounded nonnegative observables. -/
def Formula (j : Chart A X) (ξ : Zone k c 1) (i : Fin 4) (σ : ℝ)
    (P : Measure Kinetic.Book) :=
  ∀ G : Kinetic.State → ℝ≥0∞, Measurable G → Tallies j ξ i σ P G

theorem Law.borel {Q : Fin 4 → Measure Kinetic.Book} {r : Measurement d}
    (h : Law r A X Q) :
    ∃ j : Chart A X, ∀ (i : Fin 4) (σ : ℝ), |σ| = 1 → Formula j x i σ (Q i) := by
  obtain ⟨j,t⟩ := h.phase
  exact ⟨j,fun i σ s _ m =>
    Tallies.borel (fun g c => Reads.of_flux c (t i σ s g c)) m⟩

/-- A trajectory has almost surely no encounter at any point of a
measurable phase set avoiding all positive-flux marks. The assertion concerns all
real hit times on each such track. -/
theorem Formula.avoid (f : Formula j ξ i σ P) {E : Set Kinetic.State}
    (e : MeasurableSet E)
    (l : ∀ z ∈ block ξ i ×ˢ angularCell, 0 < price j ξ i σ z → Chart.mark X z ∉ E) :
    ∀ᵐ z ∂P, ∀ t ∈ times A σ z, travel z t ∉ E := by
  let G := E.indicator (fun _ => (1:ℝ≥0∞))
  have h := f G (measurable_const.indicator e)
  have q : (∫⁻ z, collect A σ G z ∂P) = 0 := by
    rw [h.eq,lintegral_eq_zero_iff h.area]
    filter_upwards [ae_restrict_mem ((block_compact ξ i).measurableSet.prod
      (measurableSet_Ioc.prod measurableSet_Ioc))] with z w
    change ENNReal.ofReal (price j ξ i σ z) * G (Chart.mark X z) = 0
    by_cases k : 0 < price j ξ i σ z
    · rw [show G (Chart.mark X z) = 0 from indicator_of_notMem
        (l z ⟨w.1,angles_le w.2⟩ k) _,mul_zero]
    rw [ENNReal.ofReal_eq_zero.mpr (le_of_not_gt k),zero_mul]
  filter_upwards [(lintegral_eq_zero_iff' h.paths).mp q] with z w
  intro t b g
  have u : G (travel z t) ≤ collect A σ G z :=
    Finset.single_le_sum (f:=fun t => G (travel z t)) (fun _ _ => zero_le) b
  rw [w] at u
  simp [G,g] at u

end Encounter

end Rice
end Orbit.Magnetic.Passage
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
