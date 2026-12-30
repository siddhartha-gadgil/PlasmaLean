/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedContactBudget

/-! # Contact-inclusive first-exit estimates on every marked and round surface -/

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
open Crossing
variable (r : Measurement d)
variable {P : Fin 4 → Measure Gross.Tree.Kinetic.Book}
variable {K : ℝ} (h : d.Preserved y r.cells) (j : ExactFields r K)
  (g : ∀ i, Gross.Tree.Kinetic.Dynamics D r.system i (P i))

/-- All cuts use the same thermal laws. The null event for grazing
contacts is allowed to depend on the selected surface. -/
structure ContactSurvey (D : Set Space) (l frac joules : ℝ)
    (P : Fin 4 → Measure Gross.Tree.Kinetic.Book) : Prop
    extends r.ThermalSurvey D l frac joules P where
  inner : BoundaryBudget P (Gross.region (core v.pair.R v.pair.z) (SI.light*Λ)) frac joules
  outer : BoundaryBudget P (Gross.region (core v.pair.S v.pair.w) (SI.light*Λ)) frac joules
  balls : ∀ U δ, v.Fits U δ → ∀ ρ ∈ Icc l δ,
    let C := SI.light*Λ
    BoundaryBudget P (ball (C • U) (C*ρ)) frac joules

include h j

theorem contact_survey (s : r.ThermalSurvey D l frac joules P) (pl : 0 < l) :
    r.ContactSurvey D l frac joules P := by
  have f (i : Fin 4) : Gross.Tree.Kinetic.Dynamics D r.system i (P i) :=
    (s.laws i).elim fun _ k => k.toDynamics
  have b : Bornology.IsBounded (core v.pair.S v.pair.w) :=
    v.v.dom.ci.isBounded.subset (subset_closure.trans (v.markers.inside.trans subset_closure))
  refine ⟨s,r.contact_marked h j f v.pair.one.emb (b.subset v.pair.strict.subset) v.inhabited
      (fun _ i => h.clear.inner (subset_closure (v.pair.nest i))) s.first,
    r.contact_marked h j f v.pair.two.emb b (v.inhabited.mono v.pair.strict.subset)
      h.clear.inner s.second,?_⟩
  intro U δ a ρ z
  have p := mul_pos light_pos d.length
  have t : (SI.light*Λ)*ρ ∈ Ioc (0:ℝ) ((SI.light*Λ)*δ) :=
    ⟨mul_pos p (pl.trans_le z.1),mul_le_mul_of_nonneg_left z.2 p.le⟩
  have q := r.physical_ball h a t
  have w := s.spheres U δ a ρ z
  have k := r.contact_complete h j f (regular_ball _ t.1.le) (Grazing.round _ t.1) q
  refine ⟨k,w.2,?_⟩
  exact (Finset.sum_congr rfl (fun i _ => (k i).joules)).trans_le w.1

end Measurement

end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
