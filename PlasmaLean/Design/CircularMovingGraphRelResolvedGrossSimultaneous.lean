/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedGrossBoth

/-! # Simultaneous absolute and one-way transport on two tori and a band of spheres -/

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

namespace Measurement
variable (r : Measurement d)

/-- The lower radius is fixed in reference coordinates. The center and
upper radius can be selected after the scale threshold is imposed. -/
structure Survey (l frac joules : ℝ) : Prop where
  tori : Gross.Torus x v.pair.R v.pair.z r.system r.input.state.signals (SI.light*Λ) ∧
    Gross.Torus x v.pair.S v.pair.w r.system r.input.state.signals (SI.light*Λ)
  first : r.Crossings (torusMap v.pair.R v.pair.z) (core v.pair.R v.pair.z) frac joules
  second : r.Crossings (torusMap v.pair.S v.pair.w) (core v.pair.S v.pair.w) frac joules
  spheres : ∀ U δ, v.Fits U δ → ∀ ρ ∈ Icc l δ,
    r.Crossings (Gross.sphereChart U ρ) (ball U ρ) frac joules

theorem survey (h : d.Preserved y r.cells) (p : 0 < l) (size : v.GrossSize x frac joules Λ)
    (test : Gross.Uniform x (Gross.roundBound l) (SI.light*Λ) frac joules) :
    r.Survey l frac joules := by
  obtain ⟨px,xy,_⟩ := v.markers.growth (regular_core v.v.dom.inner v.v.dom.ci)
  refine ⟨r.gross h,r.torus_crossings h v.pair.one.emb px h.clear.first
      (fun _ i => h.clear.inner (subset_closure (v.pair.nest (subset_closure i)))) size.1,
    r.torus_crossings h v.pair.two.emb (px.trans xy) h.clear.second
      (fun _ i => h.clear.inner (subset_closure i)) size.2,?_⟩
  intro U δ k ρ j
  have pr := p.trans_le j.1
  obtain ⟨_,e,a⟩ := r.gross_band h k p test ρ j
  refine r.crossings h (Gross.ball_chart U p j.1).smooth ?_ (round_positive x U pr) e a
  rintro _ ⟨q,rfl⟩
  refine physical_point (h.clear.inner ((expand_mem d.length).mpr ?_))
  have i : closure (ball U ρ) ⊆ core v.pair.R v.pair.z :=
    (closure_minimal ((ball_subset_ball j.2).trans ball_subset_closedBall)
      isClosed_closedBall).trans k.closed
  exact subset_closure (v.pair.nest (subset_closure (i
    (frontier_subset_closure (Gross.sphere_range U pr (mem_range_self q))))))

end Measurement

theorem survey_scale (x : Zone v.a c 1) (l : ℝ) (a : 0 < frac) (j : 0 < joules) :
    ∀ᶠ Λ in atTop, v.GrossSize x frac joules Λ ∧
      Gross.Uniform x (Gross.roundBound l) (SI.light*Λ) frac joules :=
  (v.gross_size x a j).and (Gross.uniform x (Gross.roundBound l) a j)

end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
