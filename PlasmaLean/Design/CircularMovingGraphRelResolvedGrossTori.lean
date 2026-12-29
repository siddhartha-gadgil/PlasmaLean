/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedGrossPhase

/-! # Exact two-way thermal transport through both marked magnetic tori -/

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

theorem gross_torus (emb : EmbeddedTorus R Z) (pa : 0 < volume.real (core R Z))
    (face : range (torusMap (Λ • R) (Λ • Z)) ⊆ shieldInner v W w Λ)
    (sub : expand Λ (core R Z) ⊆ shieldInner v W w Λ) :
    Gross.Torus x R Z r.system r.input.state.signals (SI.light*Λ) := by
  have pd := mul_pos light_pos d.length
  refine ⟨embedded_dilate emb pd,r.phase_flat h ?_,Gross.exact_totals _ _ _ _ _ pd pa
    (r.launch_population h (emb.periodicTorus.isCompact_range_torusMap.isClosed.isOpen_compl.pathComponentIn
      _).measurableSet sub)⟩
  rw [torusMap_dilate] at face ⊢
  rintro _ ⟨q,rfl⟩
  exact physical_point (face (mem_range_self q))

theorem gross :
    Gross.Torus x v.pair.R v.pair.z r.system r.input.state.signals (SI.light*Λ) ∧
    Gross.Torus x v.pair.S v.pair.w r.system r.input.state.signals (SI.light*Λ) := by
  obtain ⟨px,xy,_⟩ := v.markers.growth (regular_core v.v.dom.inner v.v.dom.ci)
  exact ⟨r.gross_torus h v.pair.one.emb px h.clear.first
      (fun _ i => h.clear.inner (subset_closure (v.pair.nest (subset_closure i)))),
    r.gross_torus h v.pair.two.emb (px.trans xy) h.clear.second
      (fun _ i => h.clear.inner (subset_closure i))⟩

theorem gross_limited (g : v.GrossSize x frac joules Λ) :
    let D := SI.light*Λ
    Gross.Limited x (torusMap (D • v.pair.R) (D • v.pair.z))
      (Gross.region (core v.pair.R v.pair.z) D) r.input.state.signals frac joules ∧
    Gross.Limited x (torusMap (D • v.pair.S) (D • v.pair.w))
      (Gross.region (core v.pair.S v.pair.w) D) r.input.state.signals frac joules :=
  ⟨(r.gross h).1.limited v.pair.one.emb g.1,(r.gross h).2.limited v.pair.two.emb g.2⟩

end Measurement

end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
