/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedPassageRiceShortGrid

/-! # Eventual exact recovery of the short-delay count -/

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

namespace Delay

theorem exact_count (h : Good A i z) (e : |σ| = 1) (Δ : ℝ) :
    ∀ᶠ n in atTop, (grid A σ Δ n z).card = (quick A σ Δ z).card := by
  have c : ∀ᶠ n in atTop, ∀ t ∈ hits A z, ∀ s ∈ hits A z,
      (prior n t < prior n s ∧ prior n s ≤ after n t + Δ) ↔ t < s ∧ s ≤ t+Δ :=
    h.finite.eventually_all.mpr fun _ a =>
      h.finite.eventually_all.mpr fun _ b => resolve h a b Δ
  filter_upwards [c,recognize h,h.inject] with n d p k
  have u := p (-σ) (by simpa using e)
  have a : grid A σ Δ n z = (quick A σ Δ z).image (bin n) := by
    ext j
    rw [grid,Finset.mem_filter,Finset.mem_range,Finset.mem_image]
    constructor
    · rintro ⟨v,g,l,m,o,w⟩
      obtain ⟨t,f,rfl⟩ := (p _ e _ v).mp g
      obtain ⟨s,b,rfl⟩ := (u _ (Finset.mem_range.mp m)).mp o
      exact ⟨t,mem_quick.mpr ⟨f,s,b,(d _ (h.mem_times.mp f).1 _ (h.mem_times.mp b).1).mp w⟩,rfl⟩
    rintro ⟨t,m,rfl⟩
    obtain ⟨b,s,g,w⟩ := mem_quick.mp m
    have x := (h.mem_times.mp b).1
    have y := (h.mem_times.mp g).1
    exact ⟨h.bin_lt x n,(p _ e _ (h.bin_lt x n)).mpr ⟨t,b,rfl⟩,
      _,Finset.mem_range.mpr (h.bin_lt y n),(u _ (h.bin_lt y n)).mpr ⟨s,g,rfl⟩,
      (d _ x _ y).mpr w⟩
  rw [a,Finset.card_image_of_injOn]
  exact k.mono fun _ t => (h.mem_times.mp (mem_quick.mp t).1).1

end Delay
end Encounter

end Rice
end Orbit.Magnetic.Passage
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
