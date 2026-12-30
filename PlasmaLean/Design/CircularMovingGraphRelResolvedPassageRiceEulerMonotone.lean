/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedPassageRiceEulerEvents

/-! # Monotone convergence and the full nonnegative mark class -/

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

variable {G H : Kinetic.State → ℝ≥0∞}

theorem Tallies.scale (a : Tallies j ξ i σ P G) (q : ℝ≥0∞) :
    Tallies j ξ i σ P (fun s => q * G s) := by
  have l : collect A σ (fun s => q * G s) = fun z => q * collect A σ G z := by
    funext z; simp [collect,Finset.mul_sum]
  have r : intensity j ξ i σ (fun s => q * G s) =
      fun z => q * intensity j ξ i σ G z := by
    funext z; exact mul_left_comm _ _ _
  constructor
  · rw [l]; exact aemeasurable_const.mul a.paths
  · rw [r]; exact measurable_const.mul a.area
  rw [l,r,lintegral_const_mul'' _ a.paths,lintegral_const_mul _ a.area,a.eq]

theorem Tallies.add (a : Tallies j ξ i σ P G) (b : Tallies j ξ i σ P H) :
    Tallies j ξ i σ P (G+H) := by
  have l : collect A σ (G+H) = fun z => collect A σ G z + collect A σ H z := by
    funext z; simp [collect,Finset.sum_add_distrib]
  have r : intensity j ξ i σ (G+H) =
      fun z => intensity j ξ i σ G z + intensity j ξ i σ H z := by
    funext z; exact mul_add _ _ _
  constructor
  · rw [l]; exact a.paths.add b.paths
  · rw [r]; exact a.area.add b.area
  rw [l,r,lintegral_add_left' a.paths,lintegral_add_left a.area,a.eq,b.eq]

theorem Tallies.limit {f : ℕ → Kinetic.State → ℝ≥0∞} (m : Monotone f)
    (a : ∀ n, Tallies j ξ i σ P (f n)) :
    Tallies j ξ i σ P (fun s => ⨆ n, f n s) := by
  have l : collect A σ (fun s => ⨆ n, f n s) = fun z => ⨆ n, collect A σ (f n) z := by
    funext z
    exact ENNReal.finsetSum_iSup (f:=fun t n => f n (travel z t))
      fun n k => ⟨max n k,fun _ => ⟨m (le_max_left _ _) _,m (le_max_right _ _) _⟩⟩
  have r : intensity j ξ i σ (fun s => ⨆ n, f n s) =
      fun z => ⨆ n, intensity j ξ i σ (f n) z := by
    funext z; exact ENNReal.mul_iSup _ _
  constructor
  · rw [l]; exact AEMeasurable.iSup fun n => (a n).paths
  · rw [r]; exact Measurable.iSup fun n => (a n).area
  have x (z) : Monotone fun n => collect A σ (f n) z :=
    fun _ _ h => Finset.sum_le_sum (fun _ _ => m h _)
  have y : Monotone fun n => intensity j ξ i σ (f n) :=
    fun _ _ h _ => mul_le_mul_right (m h _) _
  rw [l,r,lintegral_iSup' (fun n => (a n).paths) (ae_of_all _ x),
    lintegral_iSup (fun n => (a n).area) y]
  exact iSup_congr fun n => (a n).eq

theorem Tallies.borel (a : ∀ g, Continuous g → Reads j ξ i σ P g)
    (m : Measurable G) : Tallies j ξ i σ P G := by
  refine Measurable.ennreal_induction (motive:=fun F => Tallies j ξ i σ P F) ?_ ?_ ?_ m
  · intro c E h
    have w : E.indicator (fun _ => c) = fun s => c * E.indicator (fun _ => (1:ℝ≥0∞)) s := by
      funext s; by_cases e : s ∈ E <;> simp [e]
    rw [w]
    exact (Tallies.event a h).scale c
  · exact fun _ _ _ _ _ b c => b.add c
  exact fun _ _ m t => Tallies.limit m t

end Encounter

end Rice
end Orbit.Magnetic.Passage
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
