/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedPassageRiceEulerMarked

/-! # Convergence of the integrated marked sums -/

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

namespace Tally
variable {Y : SI.System W} {P : Measure Kinetic.Book} {z : Kinetic.Book}
  {g : Kinetic.State → ℝ} {U : Transition.Jet Kinetic.State}

theorem Budget.dominated (a : Budget A σ P) (p : Process D Y i P)
    (k : ∀ s ∈ chamber D Y i 0 10, g s ∈ Icc (0:ℝ) 1) :
    ∀ᵐ z ∂P, ∀ n, ‖grid A σ g n z‖ ≤ total A σ z := by
  filter_upwards [a.bounded,p.histories] with z h b
  have v (t : ℝ) (u : t ∈ I) : g (travel z t) ∈ Icc (0:ℝ) 1 := k _ (b.2.2.2.2.2.1 t u)
  intro n
  rw [grid,Real.norm_of_nonneg (reading_nonneg σ (side A z) (fun t u => (v t u).1) n)]
  exact (reading_le _ _ (fun t u => (v t u).2) _).trans (h n)

theorem Budget.grid_int (a : Budget A σ P) (p : Process D Y i P)
    (c : Continuous g) (k : ∀ s ∈ chamber D Y i 0 10, g s ∈ Icc (0:ℝ) 1) (n : ℕ) :
    Integrable (grid A σ g n) P :=
  a.total_int.mono' (grid_meas a.measurable c σ n).aestronglyMeasurable
    ((a.dominated p k).mono fun _ l => l n)

theorem Budget.mean_limit (a : Budget A σ P) (p : Process D Y i P)
    (c : Continuous g) (k : ∀ s ∈ chamber D Y i 0 10, g s ∈ Icc (0:ℝ) 1) :
    Tendsto (fun n => ∫ z, grid A σ g (mesh n) z ∂P) atTop
      (𝓝 (∫ z, marked A σ g z ∂P)) :=
  tendsto_integral_of_dominated_convergence (total A σ)
    (fun n => (grid_meas a.measurable c σ (mesh n)).aestronglyMeasurable) a.total_int
    (fun n => (a.dominated p k).mono fun _ l => l (mesh n)) (a.limit p c k)

theorem Budget.marked_int (a : Budget A σ P) (p : Process D Y i P)
    (c : Continuous g) (k : ∀ s ∈ chamber D Y i 0 10, g s ∈ Icc (0:ℝ) 1) :
    Integrable (marked A σ g) P := by
  refine a.total_int.mono' (marked_meas a.measurable c σ).aestronglyMeasurable ?_
  filter_upwards [a.limit p c k,a.dominated p k] with z h b
  exact le_of_tendsto h.norm (Eventually.of_forall fun n => b (mesh n))

theorem Budget.mean_total (a : Budget A σ P) :
    (∫ z, total A σ z ∂P) = (∫⁻ z, passages A σ z ∂P).toReal :=
  integral_toReal (Rice.measurable a.measurable σ).aemeasurable
    (ae_lt_top (Rice.measurable a.measurable σ) a.finite)

end Tally

end Rice
end Orbit.Magnetic.Passage
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
