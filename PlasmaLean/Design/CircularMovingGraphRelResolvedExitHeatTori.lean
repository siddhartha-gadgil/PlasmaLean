/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedExitHeatTotal

/-! # Thermal energy carried through the marked tori and fitted spheres -/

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

namespace Measurement
variable (r : Measurement d)

variable (h : d.Preserved y r.cells)
variable (k : ObservationDomain v W w Λ A D)
include h k

open Crossing
variable {P : Fin 4 → Measure Gross.Tree.Kinetic.Book} {B : Set Space}
variable {K : ℝ} (j : ExactFields r K)
  (g : ∀ i, Gross.Tree.Kinetic.Dynamics D r.system i (P i))
include j g

theorem scaled_heat_budget (o : IsOpen B) (l : Bornology.IsBounded B)
    (q : expand Λ (closure B) ⊆ shieldInner v W w Λ)
    (c : ContDiff ℝ 2 X) (a : frontier B ⊆ X '' angularCell)
    (z : r.Crossings X B frac joules) :
    HeatBudget P (Gross.region B (SI.light*Λ)) joules := by
  let C := SI.light*Λ
  have p : 0 < C := mul_pos light_pos d.length
  let H : Space ≃ₜ Space := Homeomorph.smulOfNeZero C p.ne'
  have b : closure (H '' B) ⊆ protectedSI v W w Λ := by
    rw [← H.image_closure]
    exact physical_region d.length q
  refine r.cut_heat_budget h k j g (H.isOpenMap _ o) (l.smul₀ C) b z.face
    (contDiff_const.smul c) ?_ z.limited
  change frontier (H '' B) ⊆ (C • X) '' angularCell
  rw [← H.image_frontier]
  rintro _ ⟨q,hq,rfl⟩
  obtain ⟨v,hv,rfl⟩ := a hq
  exact ⟨v,hv,rfl⟩


theorem torus_heat_budget (e : EmbeddedTorus R Z)
    (l : Bornology.IsBounded (core R Z))
    (q : expand Λ (closure (core R Z)) ⊆ shieldInner v W w Λ)
    (s : r.Crossings (torusMap R Z) (core R Z) frac joules) :
    HeatBudget P (Gross.region (core R Z) (SI.light*Λ)) joules := by
  have o : IsOpen (core R Z) :=
    e.periodicTorus.isCompact_range_torusMap.isClosed.isOpen_compl.pathComponentIn _
  refine r.scaled_heat_budget h k j g o l q e.toPeriodicC2Torus.contDiff_torusMap ?_ s
  obtain ⟨_,_,a⟩ := Flights.torus_square e.toPeriodicC2Torus
  rw [angularCell,← a]
  exact component_frontier e.periodicTorus.isCompact_range_torusMap.isClosed _

theorem marked_heat_budget (s : r.Survey l frac joules) :
    let C := SI.light*Λ
    HeatBudget P (Gross.region (core v.pair.R v.pair.z) C) joules ∧
    HeatBudget P (Gross.region (core v.pair.S v.pair.w) C) joules := by
  have b : Bornology.IsBounded (core v.pair.S v.pair.w) :=
    v.v.dom.ci.isBounded.subset (subset_closure.trans (v.markers.inside.trans subset_closure))
  exact ⟨r.torus_heat_budget h k j g v.pair.one.emb (b.subset v.pair.strict.subset)
      (fun _ i => h.clear.inner (subset_closure (v.pair.nest i))) s.first,
    r.torus_heat_budget h k j g v.pair.two.emb b h.clear.inner s.second⟩


theorem sphere_heat_budget (s : r.Survey l frac joules) (pl : 0 < l)
    (fit : v.Fits U δ) (m : ρ ∈ Icc l δ) :
    let C := SI.light*Λ
    HeatBudget P (ball (C • U) (C*ρ)) joules := by
  have p := pl.trans_le m.1
  have f := (Gross.ball_chart U p le_rfl).smooth
  have n : closure (ball U ρ) ⊆ core v.pair.R v.pair.z :=
    (closure_minimal ((ball_subset_ball m.2).trans ball_subset_closedBall)
      isClosed_closedBall).trans fit.closed
  have a := r.scaled_heat_budget h k j g isOpen_ball isBounded_ball
    (fun _ i => h.clear.inner (subset_closure (v.pair.nest
      (subset_closure (n i))))) f
    (Gross.sphere_boundary U p).subset (s.spheres U δ fit ρ m)
  have e := mul_pos light_pos d.length
  rwa [Gross.region,Dilation.scaled_region e,Gross.scale_ball e] at a

end Measurement

end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
