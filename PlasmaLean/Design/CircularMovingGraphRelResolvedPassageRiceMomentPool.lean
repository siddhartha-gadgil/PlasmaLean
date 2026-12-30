/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedPassageRiceMomentLaw

/-! # Adding the two sums before normalizing -/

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


variable {B C H δ₀ δ a Z₀ : ℝ} {U : Set Space} {p r h : ℝ}

def allPowers (A : Set Space) (p : ℝ) (z : Kinetic.Book) :=
  ∑ t ∈ allTimes A z, Capped.delay (allTimes A z) 10 t ^ p

def pooledMoment (P : Measure Kinetic.Book) (A : Set Space) (w p : ℝ) :=
  ((∫ z, allPowers A p z ∂P) - (10:ℝ)^p * (w*lag P A 10)) / (traffic P A - w*lag P A 10)

theorem ClockData.powers_sum (h : ClockData P A i) (u : 0 < p) :
    Integrable (allPowers A p) P ∧
    (∫ z, allPowers A p z ∂P) =
      (∫ z, powered A 1 p z ∂P) + ∫ z, powered A (-1) p z ∂P := by
  have a := (h.power_integral abs_one u).1
  have b := (h.power_integral (σ:=-1) (by simp) u).1
  have e : allPowers A p =ᵐ[P] fun z => powered A 1 p z + powered A (-1) p z := by
    filter_upwards [h.good] with z g
    exact Finset.sum_union g.disjoint_times
  exact ⟨(a.add b).congr e.symm,(integral_congr_ae e).trans (integral_add a b)⟩

theorem ClockData.traffic_sum (h : ClockData P A i) :
    traffic P A = dirTraffic P A 1 + dirTraffic P A (-1) :=
  (integral_congr_ae h.all_sum).trans
    (integral_add (h.finite 1 abs_one) (h.finite (-1) (by simp)))

theorem ClockData.lag_sum (h : ClockData P A i) (r : ℝ) :
    lag P A r = dirLag P A 1 r + dirLag P A (-1) r :=
  integral_add (h.late abs_one r) (h.late (σ:=-1) (by simp) r)

end Encounter
end Rice
end Orbit.Magnetic.Passage
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
