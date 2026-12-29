/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelDiagnosticSpectra
public import PlasmaLean.Design.CircularMovingGraphRelDiagnosticSample

/-! # A protected diagnostic from the total helium spectrum and neutron births -/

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

variable {τ b c ε tol k t : ℝ} {d : Device τ b}
    {x : Zone d.a c 1} {y : Zone d.a c 0.9} {P : Parameters}
    {P₀ R N Q L C Λ : ℝ} {s : Sensors} {α : Fin 6 → ℝ → ℝ}
    (r : MeteredRun d.v d.H x y ε P P₀ R N Q L s α d.W C Λ tol)

variable {D : Set Space}

theorem calibrated (p : 0 < k) (ht : t ∈ Icc 0 (k*10))
    (m : MeasurableSet D) (sub : D ⊆ shielded d Λ k) :
    let f := ReactionLaw.distribution k r.cells t
    ∀ᵐ z ∂volume.restrict D, ∀ q, Response q → detected q (f z) = helium (f z) := by
  intro f
  filter_upwards [local_cells r p ht m sub] with z e q h
  unfold f
  by_cases i : z ∈ central d Λ k
  · rw [e.1 i]
    exact h.exact ((inventory x).test (clock_time p ht))
  rw [e.2 i]
  exact h.exact ((inventory y).test (clock_time p ht))

/-- Detectors may vary with the position, as long as each response
separates the two occupied bands. -/
theorem detected_eq (p : 0 < k) (ht : t ∈ Icc 0 (k*10))
    (m : MeasurableSet D) (sub : D ⊆ shielded d Λ k)
    {q : Space → Space → ℝ} (h : ∀ z, Response (q z)) :
    let f := ReactionLaw.distribution k r.cells t
    (∫ z in D, detected (q z) (f z)) = ∫ z in D, helium (f z) := by
  intro f
  exact integral_congr_ae ((calibrated r p ht m sub).mono fun z hz => hz _ (h z))

theorem detected_band (p : 0 < k) (hc : P.c = c) (hq : P.q = 0.01)
    (ht : t ∈ Icc 0 (k*10)) (m : MeasurableSet D) (sub : D ⊆ shielded d Λ k)
    (pos : 0 < volume.real D) {q : Space → Space → ℝ} (h : ∀ z, Response (q z)) :
    let f := ReactionLaw.distribution k r.cells t
    Band k t (∫ z in D, detected (q z) (f z)) (∫ z in D, production k d.a.p P (f z)) := by
  dsimp only
  rw [detected_eq r p ht m sub h]
  exact (observe r p hc hq ht m sub pos).2

/-- Two different thresholds give identical counts even when the
reconstructed energies have errors of up to 200 keV. -/
theorem threshold_pair (p : 0 < k) (ht : t ∈ Icc 0 (k*10))
    (m : MeasurableSet D) (sub : D ⊆ shielded d Λ k)
    {E : Space → Space → ℝ} (me : ∀ z, Measurable (E z))
    (e : ∀ z x, |E z x - shellK Collision.A x| ≤ 200) :
    let f := ReactionLaw.distribution k r.cells t
    let read := fun H => ∫ z in D, detected (threshold H (E z)) (f z)
    read 350 = read 1500 ∧ read 1500 = ∫ z in D, helium (f z) := by
  have v (H : ℝ) (l : 100 + (200:ℝ) ≤ H) (u : H ≤ 1700 - 200) :=
    detected_eq r p ht m sub (q:=fun z => threshold H (E z))
      (fun z => threshold_response (me z) (e z) l u)
  have j := v 1500 (by norm_num) (by norm_num)
  exact ⟨(v 350 (by norm_num) (by norm_num)).trans j.symm,j⟩

end Diagnostic

end Dilute
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
