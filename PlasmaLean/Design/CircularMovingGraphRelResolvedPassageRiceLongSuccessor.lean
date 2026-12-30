/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedPassageRiceLongReturned

/-! # The tail on finite successive passages -/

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

theorem Good.mem_returned (h : Good A i z) (l : r ≤ 10) :
    t ∈ returned A r z ↔ t ∈ hits A z ∧
      ∃ s ∈ hits A z, t < s ∧ t+r < s ∧ ∀ u ∈ hits A z, t < u → s ≤ u := by
  simp only [returned,Finset.mem_sdiff,Finset.mem_filter]
  let F := allTimes A z
  constructor
  · rintro ⟨⟨p,b⟩,q⟩
    have y : Capped.delay F 11 t ≤ 10 := le_of_not_gt (fun j => q ⟨p,j⟩)
    rcases Capped.mem_options.mp (Capped.delay_mem (F:=F) (d:=11) (t:=t)) with w|⟨s,u,k,a⟩
    · linarith
    refine ⟨h.mem_all.mp p,s,h.mem_all.mp u,k,(Capped.lt_delay_iff.mp b).2 s u k,?_⟩
    intro v m n
    linarith only [a.trans_le (Capped.delay_le_gap (h.mem_all.mpr m) n)]

  rintro ⟨p,s,u,k,n,j⟩
  refine ⟨⟨h.mem_all.mpr p,Capped.lt_delay_iff.mpr ⟨by linarith,?_⟩⟩,?_⟩
  · exact fun v m r₀ => n.trans_le (j v (h.mem_all.mp m) r₀)
  intro a
  have y : s-t ≤ 10 := by linarith only [show 0 ≤ t from p.1.1,show s ≤ 10 from u.1.2]
  exact a.2.not_ge ((Capped.delay_le_gap (h.mem_all.mpr u) k).trans y)

end Encounter

end Rice
end Orbit.Magnetic.Passage
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
