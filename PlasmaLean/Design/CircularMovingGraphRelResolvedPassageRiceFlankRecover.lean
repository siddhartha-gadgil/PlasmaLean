/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedPassageRiceFlankGrowth

/-! # Recover the tail of one orientation even after removing all terminal hits -/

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
    {t Δ : ℝ}

variable {C V B u : ℝ}

/-- A lower bound at a larger horizon forces a tail even after charging
the final passage once on every visiting trajectory. -/
theorem ClockData.dir_recover (h : ClockData P A i) (s : |σ| = 1) (c : 0 < C) (v : 0 < V)
    (b : ∀ r ∈ Ioc (0:ℝ) 1, Real.sqrt r * lag P A r ≤ C * V)
    (m : 1 < B) (p : u ∈ Ioc (0:ℝ) 1) (e : B^2 * C * Real.sqrt u ≤ 1)
    (g : (4*C+2) * V * Real.sqrt u ≤ dirTotal P A σ (B^2 * u)) :
    V/(B^2 * Real.sqrt u) ≤ dirLag P A σ u - dirLag P A σ 10 := by
  have r := p.1
  have t := Real.sqrt_pos_of_pos r
  have f : u < B^2 * u := lt_mul_of_one_lt_left r (one_lt_pow₀ m (by decide))
  have a := h.root_cost (mul_pos c v) b p
  have n : dirLag P A σ 10 ≤ C * V :=
    (h.dir_le s 10).trans <| (h.lag_anti (by norm_num : (1:ℝ) ≤ 10)).trans (by simpa using b 1 (by norm_num))
  have j : B^2 * u * dirLag P A σ 10 ≤ V * Real.sqrt u := by
    calc
      _ ≤ B^2 * u * (C * V) := mul_le_mul_of_nonneg_left n (by positivity)
      _ = B^2 * C * Real.sqrt u * (V * Real.sqrt u) := by
        rw [show B^2 * C * Real.sqrt u * (V * Real.sqrt u) =
          B^2 * (Real.sqrt u)^2 * (C * V) by ring,Real.sq_sqrt r.le]
      _ ≤ _ := mul_le_of_le_one_left (by positivity) e

  have l := h.dir_growth s r f
  have w : V * Real.sqrt u ≤ B^2 * u * (dirLag P A σ u - dirLag P A σ 10) := by
    linarith only [g,l,a,j]
  have q : 0 < B := by linarith
  rw [div_le_iff₀ (by positivity)]
  apply le_of_mul_le_mul_right _ t
  rw [show (dirLag P A σ u - dirLag P A σ 10) * (B^2 * Real.sqrt u) * Real.sqrt u =
    B^2 * (Real.sqrt u)^2 * (dirLag P A σ u - dirLag P A σ 10) by ring,Real.sq_sqrt r.le]
  exact w

end Encounter

end Rice
end Orbit.Magnetic.Passage
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
