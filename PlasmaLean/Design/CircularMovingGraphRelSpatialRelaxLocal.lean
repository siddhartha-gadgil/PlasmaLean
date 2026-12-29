/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialRelaxLoss

/-! # Finite angular strength controls all momenta on the same set -/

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

theorem local_current (i : Fin 6) (E : Space) (ε : ℝ)
    (pm : 0 ≤ P.A+10*N) (pb : 0 ≤ B) (pv : 0 ≤ V₀) (pe : 0 ≤ E₀) (ps : 0 < δ) :
    ∃ F, 0 < F ∧ ∀ {Λ L C : ℝ} {s : Sensors} {α : Fin 6 → ℝ},
      F ≤ α i →
      ∀ (r : MeteredRun d.v d.H x y ε P P₀ R N Q L s (fun j z => α j/z^3) d.W C Λ),
      Budget r V₀ E₀ →
      ∀ {a}, Probe a B → tsupport a ⊆ collar d.v Λ 23 →
      ∀ t ∈ Icc (0:ℝ) 10,
        |moment i a (velocity (masses i) E) r.cells t| ≤ δ * Λ^2 := by
  let Z := B * ‖E‖ * E₀
  have pz : 0 ≤ Z := by unfold Z; positivity
  let η := (δ/2)/(Z+1)
  have p : 0 < η := by unfold η; positivity
  have h : η * Z ≤ δ/2 := by
    refine (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) p.le).trans ?_
    exact (div_mul_cancel₀ _ (by positivity : Z+1 ≠ 0)).le
  obtain ⟨w,c⟩ := choose_window (masses_pos i) p
  obtain ⟨F,pf,a⟩ := annular d x y P P₀ R N Q w i E ε pm pb pv pe (half_pos ps)
  refine ⟨F,pf,?_⟩
  intro Λ L C s α f r j b q sub t ht
  have k := j.loss c p q pb sub ht E
  have u := k.trans (mul_le_mul_of_nonneg_right h (sq_nonneg Λ))
  have l := a f r j q sub t ht
  have i := (abs_sub_abs_le_abs_sub _ _).trans u
  linarith only [i,l]

end Relaxation
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
