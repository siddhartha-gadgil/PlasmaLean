/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedPassageRiceEulerHeat

/-! # Phase marks and kinetic-energy readings at both physical tori -/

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
variable {P : Fin 4 → Measure Kinetic.Book} {r : Measurement d}

theorem torus (r : Measurement d) (h : d.Preserved y r.cells)
    (o : ObservationDomain v W w Λ A D) (p : ∀ i, Kinetic.Dynamics D r.system i (P i))
    {ι : ℝ} (e : EmbeddedTorus R Z) (a : AnalyticOnNhd ℝ (Forms.torusMap R Z) univ)
    (w' : Irrational ι) (ne : (PhaseData.core R Z).Nonempty)
    (k : Bornology.IsBounded (PhaseData.core R Z))
    (f : Set.range (Forms.torusMap (Λ • R) (Λ • Z)) ⊆ shieldInner v W w Λ)
    (q : expand Λ (closure (PhaseData.core R Z)) ⊆ shieldInner v W w Λ) :
    let C := SI.light * Λ
    Law r (Gross.region (PhaseData.core R Z) C) (C • Forms.torusMap R Z) P := by
  obtain ⟨j⟩ := chart_torus e a w' ne k.isCompact_closure
  let C := SI.light * Λ
  have u : 0 < C := mul_pos light_pos d.length
  let H : Space ≃ₜ Space := Homeomorph.smulOfNeZero C u.ne'
  refine surface_law (j.scale u) h o.regular ?_ ?_ ?_ o.inner p
  · change closure (H '' PhaseData.core R Z) ⊆ protectedSI v W w Λ
    rw [← H.image_closure]
    exact physical_region d.length q
  · rw [torusMap_dilate] at f
    rintro _ ⟨s,rfl⟩
    exact physical_point (f (mem_range_self s))
  change frontier (H '' PhaseData.core R Z) ⊆ (C • Forms.torusMap R Z) '' angularCell
  rw [← H.image_frontier]
  have t : frontier (PhaseData.core R Z) ⊆ Forms.torusMap R Z '' angularCell := by
    obtain ⟨_,_,l⟩ := Flights.torus_square e.toPeriodicC2Torus
    rw [angularCell,← l]
    exact component_frontier e.periodicTorus.isCompact_range_torusMap.isClosed _
  rintro _ ⟨s,l,rfl⟩
  obtain ⟨v,b,rfl⟩ := t l
  exact ⟨v,b,rfl⟩

/-- Marked Rice identities for an arbitrary realization of the measured
thermal dynamics on the two fixed protected tori. -/
theorem device (r : Measurement d) (h : d.Preserved y r.cells)
    (o : ObservationDomain v W w Λ A D) (p : ∀ i, Kinetic.Dynamics D r.system i (P i)) :
    let C := SI.light * Λ
    Law r (Gross.region (PhaseData.core v.pair.R v.pair.z) C)
        (C • Forms.torusMap v.pair.R v.pair.z) P ∧
      Law r (Gross.region (PhaseData.core v.pair.S v.pair.w) C)
        (C • Forms.torusMap v.pair.S v.pair.w) P := by
  have b : Bornology.IsBounded (PhaseData.core v.pair.S v.pair.w) :=
    v.v.dom.ci.isBounded.subset (subset_closure.trans (v.markers.inside.trans subset_closure))
  have n : (PhaseData.core v.pair.R v.pair.z).Nonempty := by
    obtain ⟨k,_⟩ := v.markers.growth (regular_core v.v.dom.inner v.v.dom.ci)
    by_contra! h
    simp [h] at k
  exact ⟨torus r h o p v.pair.one.emb v.pair.one.analytic v.pair.one.irr n
      (b.subset v.pair.strict.subset) h.clear.first
      (fun _ k => h.clear.inner (subset_closure (v.pair.nest k))),
    torus r h o p v.pair.two.emb v.pair.two.analytic v.pair.two.irr
      (n.mono v.pair.strict.subset) b h.clear.second h.clear.inner⟩

end Tally

end Rice
end Orbit.Magnetic.Passage
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
