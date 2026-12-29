/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelDiagnosticBandLocal

/-! # A bound on false counts in the intermediate band -/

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

variable {τ b c ε tol k t : ℝ} {d : Device τ b}
    {x : Zone d.a c 1} {y : Zone d.a c 0.9} {P : Parameters}
    {P₀ R N Q L C Λ : ℝ} {s : Sensors} {α : Fin 6 → ℝ → ℝ}
    (r : MeteredRun d.v d.H x y ε P P₀ R N Q L s α d.W C Λ tol)

variable {D : Set Space}


/-- At a fixed clock time the same exceptional set works for all
nonnegative leakage tolerances and all measurable responses. -/
theorem conversion_point (pk : 0 < k) (hc : P.c = c) (hq : P.q = 0.01)
    (ht : t ∈ Icc 0 (k*10)) (m : MeasurableSet D) (sub : D ⊆ shielded d Λ k) :
    let f := ReactionLaw.distribution k r.cells t
    ∀ᵐ z ∂volume.restrict D, ∀ q l, 0 ≤ l → Leakage l q →
      detected q (f z) ∈ Icc 0 (12.5*l*k * production k d.a.p P (f z)) := by
  intro f
  filter_upwards [local_cells r pk ht m sub] with z h q l p u
  unfold f
  by_cases i : z ∈ central d Λ k
  · rw [h.1 i]
    exact local_bound u p (inventory x) pk hc hq ht
  rw [h.2 i]
  exact local_bound u p (inventory y) pk hc hq ht

theorem conversion (pk : 0 < k) (hc : P.c = c) (hq : P.q = 0.01)
    (ht : t ∈ Icc 0 (k*10)) (m : MeasurableSet D) (sub : D ⊆ shielded d Λ k)
    (v : 0 < volume.real D) {q : Space → ℝ} {l : ℝ} (j : 0 ≤ l) (u : Leakage l q) :
    let f := ReactionLaw.distribution k r.cells t
    (∫ z in D, detected q (f z)) ∈
      Icc 0 (12.5*l*k * ∫ z in D, production k d.a.p P (f z)) := by
  intro f
  have g := conversion_point r pk hc hq ht m sub
  have nn : 0 ≤ᵐ[volume.restrict D] (fun z => detected q (f z)) :=
    g.mono fun _ a => (a q l j u).1
  refine ⟨integral_nonneg_of_ae nn,?_⟩
  rw [← integral_const_mul]
  exact integral_mono_of_nonneg nn
    ((sample_integrable r pk ht m sub v (production k d.a.p P)).const_mul _)
      (g.mono fun _ a => (a q l j u).2)

/-- A strict 500 keV lower edge and a closed 1500 keV upper edge
with a hard 200 keV energy reconstruction error. -/
def middle (E : Space → ℝ) (p : Space) : ℝ :=
  if E p ∈ Ioc (500:ℝ) 1500 then 1 else 0

theorem exact_leakage {E : Space → ℝ} (g : Measurable E)
    (j : ∀ p, |E p-shellK Collision.A p| ≤ 200) : Leakage 0 (middle E) := by
  refine ⟨Measurable.ite (g measurableSet_Ioc) measurable_const measurable_const,?_,?_,?_⟩
  · intro p
    unfold middle
    split <;> simp
  · intro p h
    have k : E p ∉ Ioc (500:ℝ) 1500 := fun b =>
      by linarith only [b.1,h.2,(abs_le.mp (j p)).2]
    simp [middle,k]
  intro p h
  have k : E p ∉ Ioc (500:ℝ) 1500 := fun b =>
    by linarith only [b.2,h.1,(abs_le.mp (j p)).1]
  simp [middle,k]

end BandPass

end Diagnostic

end Dilute
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
