/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelAxialMesh

/-! # A weighted covering for one dilated boundary layer -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Bath.Burn Bath.Burn.Rel Rel.Mild CoilControl
open Rel.Kernel.Local.Reaction (Parameters)
open Rel.Transfer (Sensors)
open Fields MeasureTheory Set Filter Topology Metric Flight Flight.Species
open Pulse Cuts PhaseData
open Burn.Operating hiding I Layer SpatialLedger SpatialErrors

variable {tol : ℝ}

variable {K : Set Space} {l : ℝ} {j : Jet K 0} {A₀ B₀ D₀ E₀ : AnglePoint → Space}
    {a : Rel.Kernel.Preparation} {c ε : ℝ} {H : Space → Space}
    {v : TraceVacuum l j A₀ B₀ D₀ E₀} {x : Rel.Kernel.Zone a c 1} {y : Rel.Kernel.Zone a c 0.9}

open Bath.Burn.Retain PlasmaLean.Contract

open Spatial Stress Forms
open scoped RealInnerProductSpace

open Vacuum CoilControl.SmoothBoundary Real
open scoped ContDiff Interval
open MeteredRun
open Fields.QSRank MaxwellGroup Discrepancy.Rays.Maxwell.Actual
namespace Conduction
open Rel.Transfer Rel.Kernel.Local.Reaction Planar.Kinetic


open Design.RationalStellarator

open scoped NNReal
open Flights GraphMetric.Dilation


variable {κ : ℝ≥0} {ρ d φ h : ℝ} {R Z : ℝ → ℝ → ℝ}

/-- Only the meridional coordinate is meshed at small scales.
Distance to the nearest center may grow linearly away from the plane. -/
theorem PolarCover.meridian (u : PolarCover κ (range (torusMap R Z)))
    (j : EmbeddedTorus R Z) (p : 0 < ρ)
    (floor : ∀ x ∈ frontier (core R Z), ρ ≤ √(r2 x))
    (pd : 1 ≤ d) (ph : 0 ≤ h) (f : φ ∈ Icc 0 π) :
    ∃ (n : ℕ) (z : Fin n × Fin 4 → Space), (n:ℝ) ≤ (2*π+1)*d ∧
      ∀ x ∈ cthickening h (frontier (Dilation.back d ⁻¹' core R Z)), ∃ i,
        dist x (z i) ≤ spanCost κ ρ (h+1) * (1 + |transverse φ x|) := by
  obtain ⟨F,l,r,a⟩ := u
  have e : 0 < d := zero_lt_one.trans_le pd
  obtain ⟨n,v,b,t⟩ := meridian_mesh pd
  refine ⟨n,(fun i => d • F (v i.1,meridians φ i.2)),b,?_⟩
  intro x hx
  have g : 0 < h+1 := by positivity
  obtain ⟨y,hy,lt⟩ := mem_thickening_iff.mp
    (cthickening_subset_thickening' g (by linarith : h < h+1) _ hx)
  rw [frontier_scale e,mem_preimage] at hy
  have m := component_frontier j.periodicTorus.isCompact_range_torusMap.isClosed _ hy
  rw [r] at m
  obtain ⟨q,hq,eq⟩ := m
  obtain ⟨i,hi,ui⟩ := t q.1 hq.1
  have s : d • F q = y := by rw [eq,Dilation.back,smul_inv_smul₀ e.ne']
  have j₀ := floor _ hy
  rw [← eq] at j₀
  obtain ⟨k,hk⟩ := meridian_dist p e g f l hq (a q hq φ) j₀
    (show dist x (d • F q) ≤ h+1 by rw [s]; exact lt.le) hi ui
  exact ⟨(i,k),hk⟩

end Conduction
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
