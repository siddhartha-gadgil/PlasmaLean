/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedHeatCharge

/-! # The two marked cells and the minimum preparation budget -/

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

open CrossingSize
namespace Measurement
variable (r : Measurement d)


variable (h : d.Preserved y r.cells)
include h

theorem scaled_bill (c : ContDiff ℝ 2 X) (ma : MeasurableSet A)
    (j : expand Λ A ⊆ shieldInner v W w Λ) (k : Bornology.IsBounded A)
    (m : frontier A ⊆ X '' angularCell) (t : r.Crossings X A 0.01 joules) :
    r.Bill (Gross.region A (SI.light*Λ)) := by
  let D := SI.light*Λ
  have g : 0 < D := mul_pos light_pos d.length
  have s : ContDiff ℝ 2 (D • X) := contDiff_const.smul c
  have a : MeasurableSet (Gross.region A D) :=
    (Homeomorph.smulOfNeZero D g.ne').measurableEmbedding.measurableSet_image' ma
  have i := physical_region d.length j
  have b := t.limited.stock .electron
  rw [r.stock h a i,launchShare,mul_one] at b
  have l : 0 < volume.real (Gross.region A D) := pos_of_mul_pos_left b (by positivity)
  refine r.bill h t.face s a i (r.cap_of_limited h t.face s t.limited) l (k.smul₀ D) ?_
  change frontier ((Homeomorph.smulOfNeZero D g.ne') '' A) ⊆ (D • X) '' angularCell
  rw [← Homeomorph.image_frontier]
  rintro _ ⟨q,hq,rfl⟩
  obtain ⟨z,hz,rfl⟩ := m hq
  exact ⟨z,hz,rfl⟩

theorem torus_bill (e : EmbeddedTorus R Z)
    (k : Bornology.IsBounded (core R Z))
    (j : expand Λ (core R Z) ⊆ shieldInner v W w Λ)
    (t : r.Crossings (torusMap R Z) (core R Z) 0.01 joules) :
    r.Bill (Gross.region (core R Z) (SI.light*Λ)) := by
  have o : IsOpen (core R Z) :=
    e.periodicTorus.isCompact_range_torusMap.isClosed.isOpen_compl.pathComponentIn _
  refine r.scaled_bill h e.toPeriodicC2Torus.contDiff_torusMap o.measurableSet j k ?_ t
  obtain ⟨_,_,a⟩ := Flights.torus_square e.toPeriodicC2Torus
  rw [angularCell,← a]
  exact component_frontier e.periodicTorus.isCompact_range_torusMap.isClosed _

theorem marked_bill (s : r.Survey l 0.01 joules) :
    r.Bill (Gross.region (core v.pair.R v.pair.z) (SI.light*Λ)) ∧
    r.Bill (Gross.region (core v.pair.S v.pair.w) (SI.light*Λ)) := by
  have k : Bornology.IsBounded (core v.pair.S v.pair.w) :=
    v.v.dom.ci.isBounded.subset (subset_closure.trans (v.markers.inside.trans subset_closure))
  exact ⟨r.torus_bill h v.pair.one.emb (k.subset v.pair.strict.subset)
      (fun _ i => h.clear.inner (subset_closure (v.pair.nest (subset_closure i)))) s.first,
    r.torus_bill h v.pair.two.emb k (fun _ i => h.clear.inner (subset_closure i)) s.second⟩

end Measurement

end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
