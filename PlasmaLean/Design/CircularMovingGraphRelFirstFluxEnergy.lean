/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelFirstFluxPower

/-! # Flight-weighted kinetic energies of the three launch populations -/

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

namespace FirstFlux

open ReactionLaw PlasmaLean.Contract

variable {a : Preparation} {c N m : ℝ} {u : ℝ → Space → ℝ}

theorem ion_energy (a : Preparation) (p : 0 < m) (q : 1875000 < restEnergy m)
    (j : ∀ x, u 0 x = 1) (me : Measurable (u 0)) :
    (∫ x, shellK (restEnergy m) x ∂survivorLaw a.ht m u 0) ≤ 22.5/2 := by
  have r : ∀ x, u 0 x ∈ Icc 0.42 1 := fun x => by rw [j x]; norm_num
  have h := survivor_energy_test a.ht p q me r measurable_id
  simp only [id_eq,fuelEnergy,j,mul_one] at h
  linarith only [h,(one_launch a.ht a.fuel p q).2.2]

variable (z : Zone a c N)

theorem fuel_power :
    power (z.deuterons 0) Collision.D + power (z.tritons 0) Collision.T ≤ 0.015 * 22.5 := by
  have k : (0:ℝ) ∈ Icc 0 10 := by norm_num
  have r : 0 < Bosch.D := by norm_num [Bosch.D]
  have s : 0 < Bosch.Tm := by norm_num [Bosch.Tm]
  obtain ⟨g,h⟩ := fuel_laws a.ht z.d k
  have i := (z.d.du _ k).1
  have j := (z.d.dv _ k).1
  have d := ion_power g Collision.masses.1 (ion_energy a r Collision.masses.1 z.d.init₁ i)
    (survivorLaw_support a.ht r Collision.masses.1 i)
  have t := ion_power h Collision.masses.2.1 (ion_energy a s Collision.masses.2.1 z.d.init₂ j)
    (survivorLaw_support a.ht s Collision.masses.2.1 j)
  unfold Zone.deuterons Zone.tritons
  linarith only [d,t]

def matter :=
  power (z.electronFlow 0) (restEnergy Bosch.electron) +
    (power (z.deuterons 0) Collision.D + power (z.tritons 0) Collision.T)

theorem matter_bounds (q : a.Sharp) : matter z / 4 ∈ Ioo 0 2.44 := by
  have k : (0:ℝ) ∈ Icc 0 10 := by norm_num
  have j : MomentumLaw (z.electronFlow 0) (restEnergy Bosch.electron) (z.control.u 0) := by
    rw [z.electronFlow_eq k,← (z.control.values k).1]
    exact (z.profile_laws k).2
  obtain ⟨e,f⟩ := electron_power j mass_bounds.1 (initial_pressure z) (sharp_support z q)
  unfold matter
  exact ⟨div_pos (add_pos_of_pos_of_nonneg e
    (add_nonneg (power_nn _ _) (power_nn _ _))) (by norm_num),
    by linarith only [f,fuel_power z]⟩

end FirstFlux

end Dilute
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
