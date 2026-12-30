/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedGrossPositive

/-! # Exact positive oriented thermal fluxes and uniform bounds on all subwindows -/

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

/-- All absolute fluxes sum the two directions before momentum integration.
Each orientation separately contributes exactly half, even on subwindows.
The amounts are phase-space flux integrals, not first-exit probabilities. -/
structure Crossings (X : Gross.Angle → Space) (A : Set Space) (frac joules : ℝ) : Prop where
  face : range ((SI.light*Λ) • X) ⊆ protectedSI v W w Λ
  trace : Gross.Flat r.system ((SI.light*Λ) • X) (Gross.phase x)
  exact_totals : Gross.Exact x X A r.input.state.signals (SI.light*Λ)
  limited : Gross.Limited x ((SI.light*Λ) • X) (Gross.region A (SI.light*Λ))
    r.input.state.signals frac joules
  positive : ∀ σ : ℝ, |σ| = 1 →
    (∀ i, 0 < r.count ((SI.light*Λ) • X) i σ I) ∧ 0 < r.joulesAt ((SI.light*Λ) • X) σ I
  directions : ∀ σ : ℝ, |σ| = 1 → ∀ T ⊆ I, MeasurableSet T →
    let D := SI.light*Λ
    (∀ i, r.count (D • X) i σ T = D^2 * Gross.amount x X (position i) (fun _ => 1) T / 2) ∧
    r.joulesAt (D • X) σ T = D^2 * Gross.energy x X T / 2

variable (h : d.Preserved y r.cells)
include h

theorem crossings (c : ContDiff ℝ 2 X)
    (f : range ((SI.light*Λ) • X) ⊆ protectedSI v W w Λ)
    (n : ∀ i : PulseSpecies, 0 < Gross.amount x X (position i) (fun _ => 1) I)
    (e : Gross.Exact x X A r.input.state.signals (SI.light*Λ))
    (g : Gross.Limited x ((SI.light*Λ) • X) (Gross.region A (SI.light*Λ))
      r.input.state.signals frac joules) : r.Crossings X A frac joules := by
  have j : ContDiff ℝ 2 ((SI.light*Λ) • X) := contDiff_const.smul c
  have p := sq_pos_of_pos (mul_pos light_pos d.length)
  refine ⟨f,r.phase_flat h f,e,g,fun σ s => ⟨fun i => ?_,?_⟩,fun σ s T k m => ⟨fun i => ?_,?_⟩⟩
  · rw [r.count_half h f j s measurableSet_Icc Subset.rfl,Gross.amount_scale]
    exact half_pos (mul_pos p (n i))
  · rw [r.joules_half h f j s measurableSet_Icc Subset.rfl,Gross.energy_scale]
    exact half_pos (mul_pos p (positive_heat c (n .electron)))
  · rw [r.count_half h f j s m k,Gross.amount_scale]
  · rw [r.joules_half h f j s m k,Gross.energy_scale]

theorem torus_crossings (emb : EmbeddedTorus R Z) (pa : 0 < volume.real (core R Z))
    (face : range (torusMap (Λ • R) (Λ • Z)) ⊆ shieldInner v W w Λ)
    (sub : expand Λ (core R Z) ⊆ shieldInner v W w Λ)
    (p : Gross.Small x R Z (SI.light*Λ) frac joules) :
    r.Crossings (torusMap R Z) (core R Z) frac joules := by
  have t := r.gross_torus h emb pa face sub
  have k := t.limited emb p
  rw [torusMap_dilate] at k face
  refine r.crossings h emb.toPeriodicC2Torus.contDiff_torusMap ?_ (Gross.positive_amount x emb)
    t.exact_totals k
  rintro _ ⟨q,rfl⟩
  exact physical_point (face (mem_range_self q))

end Measurement

end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
