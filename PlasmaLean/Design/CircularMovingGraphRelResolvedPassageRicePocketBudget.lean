/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedPassageRicePocketPacking
public import PlasmaLean.Design.CircularMovingGraphRelResolvedPassageRicePocketMeasurable

/-! # Expected capped length dominates the weighted mean of occupied bins -/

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

variable {U : Set Space}

variable {s δ : ℝ}

theorem Good.packing (h : Good A i z) (e : Edge A U ℓ)
    (q : 0 < Δ) (J : Finset ℕ) :
    ∑ j ∈ J, (Wait.seen U ℓ Δ (Capped.centre Δ j)).indicator (fun _ => Δ) z ≤
      cost A Δ z := by
  simp only [indicator_apply,← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul]
  apply Capped.packing q
  intro j m
  exact (h.seen_iff e _ _).mp (Finset.mem_filter.mp m).2

theorem ClockData.budget (h : ClockData P A i) (g : Kinetic.Process D Y i P)
    (e : Edge A U ℓ) (q : 0 < Δ)
    (m : ∀ s, NullMeasurableSet (Wait.seen U ℓ Δ s) P) (J : Finset ℕ) :
    ∑ j ∈ J, P.real (Wait.seen U ℓ Δ (Capped.centre Δ j)) * Δ ≤
      ∫ z, Encounter.cost A Δ z ∂P := by
  have := g.finite
  let f := fun (j : ℕ) =>
    (Wait.seen U ℓ Δ (Capped.centre Δ j)).indicator (fun _ => Δ)
  have a (j : ℕ) (_ : j ∈ J) : Integrable (f j) P :=
    (integrable_const _).indicator₀ (m _)
  have x := integral_mono_ae (integrable_finsetSum J a) (h.cost q)
    (h.good.mono fun _ b => b.packing e q J)
  rw [integral_finsetSum _ a] at x
  refine le_trans (le_of_eq (Finset.sum_congr rfl ?_)) x
  intro j _
  unfold f
  rw [integral_indicator₀ (m _),setIntegral_const,smul_eq_mul]

end Encounter

end Rice
end Orbit.Magnetic.Passage
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
