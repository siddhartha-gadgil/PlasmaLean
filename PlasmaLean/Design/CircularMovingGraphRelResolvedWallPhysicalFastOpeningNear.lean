/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastOpeningRim
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastChargedStrong
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalRevenueComparison

/-! # Charged-phase convergence through launch on unchanged initial data -/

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
open Forms Contract
open Mild.Pulse.Spatial Cuts Bath.Burn.Retain
open Burn.Operating hiding I Layer SpatialLedger SpatialErrors
open Gross.Tree.Kinetic Gross.Tree.Kinetic.Joint
open Rel.Kernel.Local.Reaction Rel.Transfer RelJump
open MeteredRun Conduction Planar.Kinetic

namespace WallPhysical
open Occupation.Variable Orbit

variable {τ β c ε M w Λ L F : ℝ} {v : Device τ β}
    {x : Zone v.a c 1} {y : Zone v.a c 0.9} {rate : Fin 6 → ℝ → ℝ}
    {S : ℝ → Ray.MatrixField} {u : Traces v} {J : Gaps u}
    {W : Set Space} {hi : Rel.Collision.A+7000 ≤ F}
    {b : Family J x (Spatial.chargeUnit ε) M 10}
variable {α : Fin 6 → ℝ}

namespace Fast
open Angular
variable {d : Loaded b W S w Λ} {η ρ s : ℝ} {χ ψ : Weight} {Y : ℝ → RelJump.Square}


namespace Charged

/-- Localizing a phase error does not increase its global L² bound. -/
theorem restrict_bound {A : Set Species.Phase} {f : Species.Phase → ℝ}
    (h : MeasurableSet A) (b : Bound f η) : Bound (A.indicator f) η := by
  have m := b.mem.indicator h.nullMeasurableSet
  refine Bound.of_eLpNorm m ((eLpNorm_mono m.aestronglyMeasurable ?_).trans b.eLp) b.nonneg
  intro z
  by_cases p : z ∈ A <;> simp [p]

/-- The launch slice and a common right neighborhood require no
threshold on the scattering rates outside the preparation collar. -/
theorem near_zero (h : Chamber d L hi) (y : Isotropic d L hi Y)
    (mw : MeasurableSet W) (e : 0 < η) :
    ∃ s ∈ Ioo (0:ℝ) 10, ∀ α : Fin 6 → ℝ, (∀ i, 0 ≤ α i) →
      ∀ {K} (r : Physical d L hi α K), ∀ t ∈ Icc 0 s, Near r Y t η := by
  obtain ⟨s,p,g⟩ := h.opening_window y e
  refine ⟨s,p,?_⟩
  intro α a K r t ht
  obtain ⟨f,b,u⟩ := g α a r t ht
  have i : MeasurableSet (expand Λ W)ᶜ := (mw.preimage (by fun_prop)).compl
  refine ⟨f,(restrict_bound ((Mild.measurable_marked slots).inter
    (i.preimage measurable_fst)) b).congr ?_,u⟩
  filter_upwards with z
  by_cases m : z.1 ∈ expand Λ W
  · simp [m]
  simp [Set.indicator,spin_off d m,m]

/-- Strong convergence on all ten seconds outside the preparation
collar. The threshold concerns precisely the five charged coefficients
and is uniform even if the neutron coefficient vanishes. -/
theorem Controlled.near (f : Controlled d L hi) (h : Chamber d L hi)
    (y : Isotropic d L hi Y) (mw : MeasurableSet W) (e : 0 < η) :
    ∃ H > (0:ℝ), ∀ α : Fin 6 → ℝ, (∀ i, 0 ≤ α i) → (∀ i, i ≠ 5 → H ≤ α i) →
      ∀ {K} (r : Physical d L hi α K), ∀ t ∈ Icc 0 10, Near r Y t η := by
  obtain ⟨s,p,g⟩ := near_zero h y mw e
  obtain ⟨H,j,o⟩ := f.strong y p e
  refine ⟨H,j,?_⟩
  intro α a l K r t ht
  rcases le_total t s with i|i
  · exact g α a r t ⟨ht.1,i⟩
  obtain ⟨F,b,u⟩ := o α a l r t ⟨i,ht.2⟩
  have m : MeasurableSet (expand Λ W)ᶜ := (mw.preimage (by fun_prop)).compl
  refine ⟨F,(restrict_bound (m.preimage measurable_fst) b).congr ?_,u⟩
  filter_upwards with z
  by_cases k : z.1 ∈ expand Λ W <;> simp [Set.indicator,k]

end Charged

end Fast
end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
