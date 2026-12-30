/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedPassageRiceLatePaired

/-! # The immediate return in a specified window -/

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

/-- The next crossing occurs after a delay in (d,Δ]. Filtering the
initial times ensures that no passage contributes twice. -/
def windowHits (A : Set Space) (σ d Δ : ℝ) (z : Kinetic.Book) :=
  quick A σ Δ z \ quick A σ d z

theorem Good.immediate {d : ℝ} (h : Good A i z) :
    t ∈ windowHits A σ d Δ z ↔
      t ∈ times A σ z ∧ ∃ u ∈ times A (-σ) z, t < u ∧ u-t ∈ Ioc d Δ ∧
        ∀ s ∈ hits A z, t < s → u ≤ s := by
  constructor
  · intro g
    obtain ⟨l,e⟩ := Finset.mem_sdiff.mp g
    obtain ⟨u,q,b,c,j⟩ := h.next_hit l
    have m := quick_subset A σ Δ z l
    refine ⟨m,u,q,b,⟨?_,by linarith⟩,j⟩
    exact lt_of_not_ge fun p => e (mem_quick.mpr ⟨m,u,q,b,by linarith⟩)
  rintro ⟨m,u,q,j,⟨e,l⟩,f⟩
  refine Finset.mem_sdiff.mpr ⟨mem_quick.mpr ⟨m,u,q,j,by linarith⟩,?_⟩
  intro g
  obtain ⟨_,s,r,b,k⟩ := mem_quick.mp g
  linarith only [e,k,f _ (h.mem_times.mp r).1 b]

theorem window_count {d : ℝ} (p : d ≤ Δ) :
    ((windowHits A σ d Δ z).card : ℝ) = ((times A σ z).card : ℝ) -
      ((quick A σ d z).card : ℝ) - ((late A σ Δ z).card : ℝ) := by
  have m : quick A σ d z ⊆ quick A σ Δ z := quick_mono p
  have n := quick_subset A σ Δ z
  rw [windowHits,late,Finset.card_sdiff_of_subset m,Finset.card_sdiff_of_subset n,
    Nat.cast_sub (Finset.card_le_card m),Nat.cast_sub (Finset.card_le_card n)]
  ring

end Encounter

end Rice
end Orbit.Magnetic.Passage
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
