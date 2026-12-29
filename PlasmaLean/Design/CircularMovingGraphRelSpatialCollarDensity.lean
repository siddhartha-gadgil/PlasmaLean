/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialCollarCompare
public import PlasmaLean.Design.CircularMovingGraphRelSpatialTenSeconds

/-! # The particle and electromagnetic contributions in normalized units -/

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

namespace CollarEnergy

/-- Particle energy per unit normalized volume, including rest energy. -/
def energy (u : Cell) : ℝ :=
  ∫ y, u y * Collision.H (masses y.1) y.2 ∂Species.μ

/-- The electromagnetic part excludes the static coil field. -/
def density (U : MaxwellGroup.State) (u : Space → Cell) (z : Space) : ℝ :=
  ‖U z‖^2/2 + energy (u z)

theorem field_integrable (U : MaxwellGroup.State) :
    Integrable (fun z => ‖U z‖^2/2) := by
  have m := Lp.memLp U
  exact ((memLp_two_iff_integrable_sq_norm m.aestronglyMeasurable).mp m).div_const 2

theorem density_integral (U : MaxwellGroup.State) (u : Space → Cell)
    (i : Integrable (fun z => energy (u z))) :
    (∫ z, density U u z) = ‖U‖^2/2 + ∫ z, energy (u z) := by
  have n : ‖U‖^2 = ∫ z, ‖U z‖^2 := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    simp only [real_inner_self_eq_norm_sq]
  unfold density
  rw [integral_add (field_integrable U) i,integral_div,n]

variable {τ b c ε tol : ℝ} {d : Device τ b}
    {x : Zone d.a c 1} {y : Zone d.a c 0.9} {P : Parameters}
    {P₀ R N Q L C Λ : ℝ} {s : Sensors} {α : Fin 6 → ℝ}
    (r : MeteredRun d.v d.H x y ε P P₀ R N Q L s (fun i z => α i/z^3) d.W C Λ tol)

def wave (t : ℝ) : MaxwellGroup.State :=
  forced (r.run.run 0).u₀ (fun s => -r.run.J s) t

def cost (t : ℝ) := density (wave r t) (r.cells t)

def losses (t : ℝ) (z : Space) := Transfer.rawLoss d.a.p P (r.cells t z)

theorem ledger (pos : ∀ i, 0 ≤ α i) : Ledger (cost r) (losses r) := by
  have h := r.energy_balance d.field_continuous pos
  refine ⟨fun t => (field_integrable (wave r t)).add (h.finite t).2,
    fun t => (h.loss_finite t).1, h.loss_integrable, ?_⟩
  intro t ht
  unfold cost
  rw [density_integral _ _ (h.finite t).2,density_integral _ _ (h.finite 0).2]
  have w : wave r 0 = (r.run.run 0).u₀ := by simp [wave,MaxwellGroup.initial]
  rw [w]
  exact h.balance t ht

end CollarEnergy
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
