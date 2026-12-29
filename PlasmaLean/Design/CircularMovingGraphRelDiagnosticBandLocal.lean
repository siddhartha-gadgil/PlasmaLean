/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelDiagnosticBandLeakage

/-! # The measured leakage relative to neutron production -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Bath.Burn Bath.Burn.Rel Rel.Mild CoilControl
open Rel.Kernel.Local.Reaction (Parameters)
open Rel.Transfer (Sensors)
open Fields MeasureTheory Set Filter Topology Metric Flight Flight.Species
open Pulse Cuts PhaseData
open Burn.Operating hiding I Layer SpatialLedger SpatialErrors
open Spatial Stress Forms Contract Design.RationalStellarator PolynomialField
open Rel.Kernel Vacuum Bath.Burn.Retain MeteredRun
open scoped NNReal RealInnerProductSpace
open MaxwellGroup Column

open scoped ContDiff ENNReal
namespace Dilute

open Rel.Transfer Rel.Kernel.Local Rel.Kernel.Local.Reaction
open PlasmaLean.Circular.Construction.Flow.Persist.Burn
open Real

namespace Diagnostic

open ReactionLaw PlasmaLean.Contract

namespace BandPass


theorem local_bound {k t c N b : ℝ} {a : Preparation} {z : Zone a c N} {P : Parameters}
    {q : Space → ℝ} (r : Leakage b q) (j : 0 ≤ b) (v : Inventory z)
    (pk : 0 < k) (hc : P.c = c) (hq : P.q = 0.01) (h : t ∈ Icc 0 (k*10)) :
    let f := ReactionLaw.population k (v.cell (t/k))
    detected q f ∈ Icc 0 (12.5*b*k * production k a.p P f) := by
  have ht := clock_time pk h
  have dn : 0 < N := (by norm_num : (0:ℝ) < 0.9).trans_le z.density.1
  have e := r.population (v.test ht) ht pk
  intro f
  refine ⟨e.1,e.2.trans ?_⟩
  unfold f
  rw [production,gate_eq _ _ pk,ReactionLaw.pair,mul_left_comm (rawGate _ _) (k⁻¹^2),
    ← Operation.events,Operation.reference_events v hc hq ht]
  have u := mul_le_mul_of_nonneg_left (inventory_bound z ht).le
    (show 0 ≤ 10^20 * k⁻¹ * N * b by positivity)
  convert! u using 1
  · ring
  field_simp

variable {τ b c ε tol k t : ℝ} {d : Device τ b}
    {x : Zone d.a c 1} {y : Zone d.a c 0.9} {P : Parameters}
    {P₀ R N Q L C Λ : ℝ} {s : Sensors} {α : Fin 6 → ℝ → ℝ}
    (r : MeteredRun d.v d.H x y ε P P₀ R N Q L s α d.W C Λ tol)

variable {D : Set Space}

theorem sample_integrable (pk : 0 < k) (ht : t ∈ Icc 0 (k*10))
    (m : MeasurableSet D) (sub : D ⊆ shielded d Λ k) (v : 0 < volume.real D)
    (q : ReactionLaw.Phase → ℝ) :
    IntegrableOn (fun z => q (ReactionLaw.distribution k r.cells t z)) D := by
  classical
  refine (Drag.piece_finite (d:=d) (k:=k) (Λ:=Λ)
    (u:=q (ReactionLaw.population k ((inventory x).cell (t/k))))
    (v:=q (ReactionLaw.population k ((inventory y).cell (t/k)))) v).congr ?_
  filter_upwards [local_cells r pk ht m sub] with z j
  unfold Drag.piece
  split
  · next p => rw [j.1 p]
  next p => rw [j.2 p]

end BandPass

end Diagnostic

end Dilute
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
