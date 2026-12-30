/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedPassageRiceFlankReturned

/-! # Conditioning a single direction on observing the next hit -/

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

variable {r : ℝ}

theorem ClockData.dir_recorded (h : ClockData P A i) (s : |σ| = 1) (p : r ≤ 10) :
    Integrable (count (dirReturned A σ r)) P ∧
    (∫ z, count (dirReturned A σ r) z ∂P) = dirLag P A σ r - dirLag P A σ 10 := by
  have e : count (dirReturned A σ r) =ᵐ[P]
      count (Encounter.late A σ r) - count (Encounter.late A σ 10) :=
    h.good.mono fun _ g => g.dirReturned_count σ p
  exact ⟨((h.late s _).sub (h.late s _)).congr e.symm,
    (integral_congr_ae e).trans (integral_sub (h.late s _) (h.late s _))⟩

theorem ClockData.dir_zero (h : ClockData P A i) (σ : ℝ) :
    dirLag P A σ 0 = dirTraffic P A σ := by
  apply integral_congr_ae
  filter_upwards [h.good] with z g
  have e : Encounter.late A σ 0 z = times A σ z := by
    rw [← g.delay_filter zero_lt_one]
    exact Finset.filter_true_of_mem fun _ _ => Capped.delay_pos zero_lt_one
  simp only [count,e]

theorem ClockData.dir_finite (h : ClockData P A i) (s : |σ| = 1) (p : r ≤ 10) :
    dirFraction P A σ 1 r =
      (∫ z, count (dirReturned A σ r) z ∂P) /
        (∫ z, count (dirReturned A σ 0) z ∂P) := by
  rw [dirFraction,(h.dir_recorded s p).2,(h.dir_recorded s (by norm_num : (0:ℝ) ≤ 10)).2,
    h.dir_zero,one_mul]

end Encounter

end Rice
end Orbit.Magnetic.Passage
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
