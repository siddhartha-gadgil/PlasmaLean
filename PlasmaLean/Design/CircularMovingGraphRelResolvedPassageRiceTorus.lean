/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedPassageRiceEquality
public import PlasmaLean.Design.CircularMovingGraphRelResolvedPassageRiceEulerTori

/-! # The oriented passage identity on a protected physical torus -/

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

variable {A : Set Space} {X : Gross.Angle → Space} {U : Space} {R Z : ℝ → ℝ → ℝ}
    {δ ρ l frac joules : ℝ}

open Gross.Clock Gross.Cone
variable {D : Set Space}

namespace Orbit.Magnetic.Passage.Rice
open Gross.Tree Gross.Tree.Kinetic

variable {i : Fin 4} {P : Measure Book} {r : Measurement d}

theorem torus_exact (h : d.Preserved y r.cells)
    (o : ObservationDomain v W w Λ A D) {ι : ℝ}
    (e : EmbeddedTorus R Z) (a : AnalyticOnNhd ℝ (torusMap R Z) univ)
    (w' : Irrational ι) (ne : (core R Z).Nonempty)
    (k : Bornology.IsBounded (core R Z))
    (f : range (torusMap (Λ • R) (Λ • Z)) ⊆ shieldInner v W w Λ)
    (q : expand Λ (closure (core R Z)) ⊆ shieldInner v W w Λ)
    (g : Dynamics D r.system i P) {σ : ℝ} (s : |σ| = 1) :
    let C := SI.light * Λ
    Exact P (Gross.region (core R Z) C) σ
      (r.transfer (C • torusMap R Z) i (fun _ => 1) σ I) := by
  obtain ⟨j⟩ := chart_torus e a w' ne k.isCompact_closure
  let C := SI.light * Λ
  have u : 0 < C := mul_pos light_pos d.length
  let H : Space ≃ₜ Space := Homeomorph.smulOfNeZero C u.ne'
  refine (j.scale u).exact h o.regular (k.smul₀ C) ?_ ?_ o.inner ?_ g s
  · change closure (H '' core R Z) ⊆ protectedSI v W w Λ
    rw [← H.image_closure]
    exact physical_region d.length q
  · rw [torusMap_dilate] at f
    rintro _ ⟨w,rfl⟩
    exact physical_point (f (mem_range_self w))
  have t : frontier (core R Z) ⊆ torusMap R Z '' angularCell := by
    obtain ⟨_,_,b⟩ := Flights.torus_square e.toPeriodicC2Torus
    rw [angularCell,← b]
    exact component_frontier e.periodicTorus.isCompact_range_torusMap.isClosed _
  change frontier (H '' core R Z) ⊆ (C • torusMap R Z) '' angularCell
  rw [← H.image_frontier]
  rintro _ ⟨w,l,rfl⟩
  obtain ⟨v,hv,rfl⟩ := t l
  exact ⟨v,hv,rfl⟩

theorem marked_exact (h : d.Preserved y r.cells)
    (o : ObservationDomain v W w Λ A D) (g : Dynamics D r.system i P)
    {σ : ℝ} (s : |σ| = 1) :
    let C := SI.light * Λ
    Exact P (Gross.region (core v.pair.R v.pair.z) C) σ
        (r.transfer (C • torusMap v.pair.R v.pair.z) i (fun _ => 1) σ I) ∧
      Exact P (Gross.region (core v.pair.S v.pair.w) C) σ
        (r.transfer (C • torusMap v.pair.S v.pair.w) i (fun _ => 1) σ I) := by
  have b : Bornology.IsBounded (core v.pair.S v.pair.w) :=
    v.v.dom.ci.isBounded.subset (subset_closure.trans (v.markers.inside.trans subset_closure))
  have n : (core v.pair.R v.pair.z).Nonempty := by
    obtain ⟨k,_⟩ := v.markers.growth (regular_core v.v.dom.inner v.v.dom.ci)
    by_contra! h
    simp [h] at k
  exact ⟨torus_exact h o v.pair.one.emb v.pair.one.analytic v.pair.one.irr n
      (b.subset v.pair.strict.subset) h.clear.first
      (fun _ k => h.clear.inner (subset_closure (v.pair.nest k))) g s,
    torus_exact h o v.pair.two.emb v.pair.two.analytic v.pair.two.irr
      (n.mono v.pair.strict.subset) b h.clear.second h.clear.inner g s⟩

end Orbit.Magnetic.Passage.Rice
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
