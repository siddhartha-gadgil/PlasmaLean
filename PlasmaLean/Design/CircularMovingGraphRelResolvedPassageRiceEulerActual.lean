/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedPassageRiceEulerGrid

/-! # Pathwise marked sums on actual crossing times -/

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
variable {Y : SI.System W} {P : Measure Kinetic.Book} {z : Kinetic.Book}
    {t : ℝ} {f : ℝ → Space} {v₀ : Space}

/-- The finite list uses actual hits of the chosen orientation and does
not depend on a sampling scheme. Its fallback is used only off a full
measure set of tracks. -/
def times (A : Set Space) (σ : ℝ) (z : Kinetic.Book) : Finset ℝ :=
  if h : (hits A z).Finite then h.toFinset.filter (fun t => orientation A z t = σ) else ∅

def sum (A : Set Space) (σ : ℝ) (g : Kinetic.State → ℝ) (z : Kinetic.Book) :=
  ∑ t ∈ times A σ z, g (travel z t)

theorem Good.mem_times (h : Good A i z) :
    t ∈ times A σ z ↔ t ∈ hits A z ∧ orientation A z t = σ := by
  simp only [times,dite_eq_left h.finite,Finset.mem_filter,h.finite.mem_toFinset]

theorem Good.grid_times (h : Good A i z) (s : |σ| = 1) :
    ∀ᶠ n in atTop, ∀ g : Kinetic.State → ℝ,
      Tally.grid A σ g n z = ∑ t ∈ times A σ z, g (travel z (after n t)) := by
  filter_upwards [h.grid_sum s] with n k
  intro g
  rw [times,dite_eq_left h.finite,Finset.sum_filter,k g]

/-- The full sequence of uniform grids converges. Only continuity at
the actual encounters is used, so hard cutoffs are permitted when the
crossing phases miss their discontinuity set. -/
theorem Good.grid_limit (h : Good A i z) (s : |σ| = 1)
    {g : Kinetic.State → ℝ} (c : ∀ t ∈ times A σ z, ContinuousAt g (travel z t)) :
    Tendsto (fun n => Tally.grid A σ g n z) atTop (𝓝 (sum A σ g z)) := by
  have e : ∀ t ∈ times A σ z,
      Tendsto (fun n => g (travel z (after n t))) atTop (𝓝 (g (travel z t))) := by
    intro t w
    have k := (h.mem_times.mp w).1
    exact (c _ w).tendsto.comp ((h.cont t k.1).tendsto.comp (h.after_limit k))
  exact (tendsto_finsetSum _ e).congr' ((h.grid_times s).mono fun _ k => (k g).symm)

/-- A continuous reading returns exactly its value at each true
transverse encounter, with no overcount from the frozen endpoints. -/
theorem Good.marked (h : Good A i z) (s : |σ| = 1)
    {g : Kinetic.State → ℝ} (c : ∀ t ∈ times A σ z, ContinuousAt g (travel z t)) :
    Tally.marked A σ g z = sum A σ g z :=
  ((h.grid_limit s c).comp Tally.mesh_top).limsup_eq

theorem Good.eventual_count (h : Good A i z) (s : |σ| = 1) :
    ∀ᶠ n in atTop, changes σ (side A z) n = ((times A σ z).card : ℝ) := by
  filter_upwards [h.grid_times s] with n e
  simpa only [Tally.grid,Tally.reading,Tally.mass,mul_one,Finset.sum_const,
    nsmul_eq_mul,changes] using e (fun _ => 1)

end Encounter

end Rice
end Orbit.Magnetic.Passage
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
