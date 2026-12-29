/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedGrossTori

/-! # Uniform bounds on families of quiet charts and bands of concentric spheres -/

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
variable (h : d.Preserved y r.cells)
include h

theorem gross_chart {K : ℝ} (chart : Gross.Chart X A K) (face : range X ⊆ closure A)
    (sub : expand Λ (closure A) ⊆ shieldInner v W w Λ) :
    let D := SI.light*Λ
    Gross.Flat r.system (D • X) (Gross.phase x) ∧
    Gross.Exact x X A r.input.state.signals D := by
  have n := r.launch_population h chart.regular.op.measurableSet
    (fun _ m => sub (subset_closure m))
  refine ⟨r.phase_flat h ?_,Gross.exact_totals _ _ _ _ _
    (mul_pos light_pos d.length) chart.positive n⟩
  rintro _ ⟨q,rfl⟩
  exact physical_point (sub ((expand_mem d.length).mpr (face (mem_range_self q))))

theorem gross_sphere (k : v.Fits U δ) (j : ρ ∈ Ioc (0:ℝ) δ) :
    let D := SI.light*Λ
    Gross.Flat r.system (D • Gross.sphereChart U ρ) (Gross.phase x) ∧
    Gross.Exact x (Gross.sphereChart U ρ) (ball U ρ) r.input.state.signals D := by
  have i : closure (ball U ρ) ⊆ core v.pair.R v.pair.z :=
    (closure_minimal ((ball_subset_ball j.2).trans ball_subset_closedBall)
      isClosed_closedBall).trans k.closed
  exact r.gross_chart h (Gross.ball_chart U j.1 le_rfl)
    ((Gross.sphere_range U j.1).trans frontier_subset_closure)
    (fun _ m => h.clear.inner (subset_closure (v.pair.nest (subset_closure (i m)))))

theorem gross_band (k : v.Fits U δ) (p : 0 < l)
    (test : Gross.Uniform x (Gross.roundBound l) (SI.light*Λ) frac joules) :
    ∀ ρ ∈ Icc l δ,
    let D := SI.light*Λ
    Gross.Flat r.system (D • Gross.sphereChart U ρ) (Gross.phase x) ∧
    Gross.Exact x (Gross.sphereChart U ρ) (ball U ρ) r.input.state.signals D ∧
    Gross.Limited x (D • Gross.sphereChart U ρ) (Gross.region (ball U ρ) D)
      r.input.state.signals frac joules := by
  intro ρ j
  obtain ⟨m,e⟩ := r.gross_sphere h k (ρ:=ρ) ⟨p.trans_le j.1,j.2⟩
  exact ⟨m,e,test _ _ (Gross.ball_chart U p j.1) _ e⟩

end Measurement

end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
