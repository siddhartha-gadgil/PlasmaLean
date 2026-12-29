/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialRelaxSupport

/-! # Uniform cancellation for each species on every smooth spatial probe -/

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
namespace Relaxation

open Rel.Kernel.Local.Reaction Rel.Transfer Rel.Average Sample Transport
open Conduction.Transit.Heat

variable {a h : Space → ℝ} {B M t : ℝ} {i : Fin 6}

variable {τ b c ε : ℝ} (d : Device τ b)
    (x : Zone d.a c 1) (y : Zone d.a c 0.9) (P : Parameters)
    (P₀ R N Q : ℝ) {V₀ E₀ δ : ℝ}

/-- All momenta and all spatial positions enter the measured current.
The rate threshold is uniform over the full bounded family of probes. -/
theorem species (i : Fin 6) (E : Space) (ε : ℝ)
    (pm : 0 ≤ P.A+10*N) (pb : 0 ≤ B) (pv : 0 ≤ V₀) (pe : 0 ≤ E₀) (ps : 0 < δ) :
    ∃ F, 0 < F ∧ ∀ {Λ L C : ℝ} {s : Sensors} {α : Fin 6 → ℝ},
      F ≤ α i →
      ∀ (r : MeteredRun d.v d.H x y ε P P₀ R N Q L s (fun j z => α j/z^3) d.W C Λ),
      Budget r V₀ E₀ →
      ∀ {a}, Probe a B →
      ∀ t ∈ Icc (0:ℝ) 10,
        |moment i a (velocity (masses i) E) r.cells t| ≤ δ * Λ^2 := by
  obtain ⟨D,pd,k⟩ := localize d pb
  obtain ⟨F,pf,a⟩ := local_current d x y P P₀ R N Q i E ε pm pd pv pe ps
  refine ⟨F,pf,?_⟩
  intro Λ L C s α f r j b q t ht
  obtain ⟨u,hu,_,l,sub⟩ := k j.size q
  rw [← unchanged r ht i E l]
  exact a f r j hu sub t ht

end Relaxation
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
