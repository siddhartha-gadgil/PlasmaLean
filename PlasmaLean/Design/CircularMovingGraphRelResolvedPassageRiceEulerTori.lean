/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedPassageRiceEulerMeasured

/-! # Two marked tori on the same physical pulse -/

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

theorem torus_approx (r : Measurement d) (h : d.Preserved y r.cells)
    (o : ObservationDomain v W w Λ A D) {ι : ℝ}
    (e : EmbeddedTorus R Z) (a : AnalyticOnNhd ℝ (Forms.torusMap R Z) univ)
    (w' : Irrational ι) (ne : (PhaseData.core R Z).Nonempty)
    (k : Bornology.IsBounded (PhaseData.core R Z))
    (f : Set.range (Forms.torusMap (Λ • R) (Λ • Z)) ⊆ shieldInner v W w Λ)
    (q : expand Λ (closure (PhaseData.core R Z)) ⊆ shieldInner v W w Λ)
    (i : Fin 4) {σ : ℝ} (p : |σ| = 1) :
    let C := SI.light * Λ
    Approx D (Gross.region (PhaseData.core R Z) C) r.system i σ
      (r.transfer (C • Forms.torusMap R Z) i (fun _ => 1) 1 I) := by
  obtain ⟨j⟩ := chart_torus e a w' ne k.isCompact_closure
  let C := SI.light * Λ
  have u : 0 < C := mul_pos light_pos d.length
  refine (j.scale u).transfer_approx r h o.regular ?_ ?_ o.inner i p abs_one
  · let H : Space ≃ₜ Space := Homeomorph.smulOfNeZero C u.ne'
    change closure (H '' PhaseData.core R Z) ⊆ protectedSI v W w Λ
    rw [← H.image_closure]
    exact physical_region d.length q
  · rw [torusMap_dilate] at f
    rintro _ ⟨s,rfl⟩
    exact physical_point (f (mem_range_self s))

/-- Both cores of the prescribed pulse, all four thermal species including
helium born during the experiment, and both signs of travel. The same
physical measurement appears for either sign by isotropy. -/
theorem marked_approx (r : Measurement d) (h : d.Preserved y r.cells)
    (o : ObservationDomain v W w Λ A D) (i : Fin 4) {σ : ℝ} (p : |σ| = 1) :
    let C := SI.light * Λ
    Approx D (Gross.region (PhaseData.core v.pair.R v.pair.z) C) r.system i σ
        (r.transfer (C • Forms.torusMap v.pair.R v.pair.z) i (fun _ => 1) 1 I) ∧
      Approx D (Gross.region (PhaseData.core v.pair.S v.pair.w) C) r.system i σ
        (r.transfer (C • Forms.torusMap v.pair.S v.pair.w) i (fun _ => 1) 1 I) := by
  have b : Bornology.IsBounded (PhaseData.core v.pair.S v.pair.w) :=
    v.v.dom.ci.isBounded.subset (subset_closure.trans (v.markers.inside.trans subset_closure))
  have n : (PhaseData.core v.pair.R v.pair.z).Nonempty := by
    obtain ⟨k,_⟩ := v.markers.growth (regular_core v.v.dom.inner v.v.dom.ci)
    by_contra! h
    simp [h] at k
  exact ⟨torus_approx r h o v.pair.one.emb v.pair.one.analytic v.pair.one.irr n
      (b.subset v.pair.strict.subset) h.clear.first
      (fun _ k => h.clear.inner (subset_closure (v.pair.nest k))) i p,
    torus_approx r h o v.pair.two.emb v.pair.two.analytic v.pair.two.irr
      (n.mono v.pair.strict.subset) b h.clear.second h.clear.inner i p⟩

end Rice
end Orbit.Magnetic.Passage
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
