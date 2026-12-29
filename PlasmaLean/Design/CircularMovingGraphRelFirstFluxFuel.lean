/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelFirstFluxElectron

/-! # Mean launch speed of each depleting fuel population -/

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

theorem ion_budget (a : Preparation) (p : 0 < m) (q : 1875000 < restEnergy m)
    (j : ∀ x, u 0 x = 1) :
    fuelEnergy (Kernel.law a.ht) (fuelU m a.θ) u 0 ≤ 22.5/2 := by
  simp only [fuelEnergy,j,mul_one]
  have h := (one_launch a.ht a.fuel p q).2
  linarith only [h.1,h.2]

variable (z : Zone a c N)

theorem fuels :
    number (z.deuterons 0) Collision.D < 0.005/2 ∧
    number (z.tritons 0) Collision.T < 0.005/2 := by
  have k : (0:ℝ) ∈ Icc 0 10 := by norm_num
  obtain ⟨d,t,_⟩ := z.particle_counts k
  rw [z.s.zb,sub_zero] at d t
  have r : 0 < Bosch.D := by norm_num [Bosch.D]
  have s : 0 < Bosch.Tm := by norm_num [Bosch.Tm]
  obtain ⟨g,h⟩ := fuel_laws a.ht z.d k
  exact ⟨fuel_upper g Collision.masses.1 d (ion_budget a r Collision.masses.1 z.d.init₁)
      (survivorLaw_support a.ht r Collision.masses.1 (z.d.du _ k).1),
    fuel_upper h Collision.masses.2.1 t (ion_budget a s Collision.masses.2.1 z.d.init₂)
      (survivorLaw_support a.ht s Collision.masses.2.1 (z.d.dv _ k).1)⟩

/-- Each speed is integrated against the actual abundance. The two
half-abundance factors are therefore already included. -/
def excess :=
  number (z.electronFlow 0) (restEnergy Bosch.electron) -
    (number (z.deuterons 0) Collision.D + number (z.tritons 0) Collision.T)

theorem excess_lower (j : a.Sharp) : 0.263 < excess z := by
  unfold excess
  linarith only [electrons z j,(fuels z).1,(fuels z).2]

end FirstFlux

end Dilute
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
