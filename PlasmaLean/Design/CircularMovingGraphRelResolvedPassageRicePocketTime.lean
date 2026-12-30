/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedPassageRiceCapHits
public import PlasmaLean.Design.CircularMovingGraphRelResolvedPassageRiceWindowPaired

/-! # Closed time-window observations of the two orientations -/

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

def stampWindow (s Δ : ℝ) : Kinetic.State → ℝ≥0∞ :=
  {y : Kinetic.State | |y.1-s| ≤ Δ}.indicator (fun _ => 1)

theorem stampWindow_meas (s Δ : ℝ) : Measurable (stampWindow s Δ) :=
  measurable_const.indicator
    (isClosed_le (by fun_prop : Continuous (fun y : Kinetic.State => |y.1-s|))
      continuous_const).measurableSet

theorem collect_iff (a : ∀ t ∈ times A σ z, (travel z t).1 = t) (s Δ : ℝ) :
    0 < collect A σ (stampWindow s Δ) z ↔ ∃ t ∈ times A σ z, |t-s| ≤ Δ := by
  constructor
  · intro b
    by_contra! h
    refine b.ne (Finset.sum_eq_zero (s:=times A σ z)
      (f:=fun t => stampWindow s Δ (travel z t)) fun t u => ?_).symm
    simp [stampWindow,a t u,(h t u).not_ge]
  rintro ⟨t,k,e⟩
  apply lt_of_lt_of_le _ (Finset.single_le_sum
    (f:=fun t => stampWindow s Δ (travel z t)) (fun _ _ => bot_le) k)
  have j : |(travel z t).1-s| ≤ Δ := by rwa [a _ k]
  simp [stampWindow,j]

theorem Good.seen_iff (h : Good A i z) (e : Edge A U ℓ) (s Δ : ℝ) :
    z ∈ Wait.seen U ℓ Δ s ↔ ∃ t ∈ allTimes A z, |t-s| ≤ Δ := by
  constructor
  · rintro ⟨t,a,k,q⟩
    exact ⟨t,h.mem_all.mpr ⟨a.2,(e _).mpr q⟩,k⟩
  rintro ⟨t,m,p⟩
  have q := h.mem_all.mp m
  exact ⟨t,⟨Ioo_subset_Icc_self (h.interior _ q).2,q.1⟩,p,(e _).mp q.2⟩

end Encounter

end Rice
end Orbit.Magnetic.Passage
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
