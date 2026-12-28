/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialTenSeconds

/-! # The physical energy and number fluxes in the undisturbed core -/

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
namespace Cuts.SI
open PhaseMoment

variable {W : Set Space} {a : Preparation} {c N t : ℝ} {x : Space}

theorem pop_spherical (z : Zone a c N) (h : t ∈ I) (i : Fin 4) :
    Spherical (population z h i) := by
  obtain ⟨f,g⟩ := fuel_laws a.ht z.d h
  obtain ⟨s,e⟩ := z.profile_laws h
  fin_cases i
  · exact f.spherical
  · exact g.spherical
  · exact e.spherical
  · exact s.spherical

/-- Full signed laboratory energy transport. No bulk subtraction is used. -/
theorem pop_energy_flux (z : Zone a c N) (h : t ∈ I) (i : Fin 4) :
    (∫ p, kinetic i p • speed i p ∂population z h i) = 0 := by
  let e : Space ≃ₗᵢ[ℝ] Space := LinearIsometryEquiv.neg ℝ
  let F := fun p => kinetic i p • speed i p
  have q := (pop_spherical z h i e).integral_comp e.toHomeomorph.measurableEmbedding F
  have odd (p : Space) : F (e p) = -F p := by
    change F (-p) = _
    simp [F,kinetic,speed,Capped.labWeight,Capped.speedField,Capped.shellEnergy]
  simp_rw [odd,integral_neg] at q
  ext j
  have b := congrArg (fun p : Space => p j) q
  simp only [PiLp.neg_apply] at b
  exact neg_eq_self.mp b

namespace System

theorem phase_energyFlux (s : System W) (i : Fin 4) (t : ℝ) (x : Space) :
    s.energyFlux i t x = ∫ p, kinetic i p • speed i p ∂phase (s.u i) t x := by
  simp [phase_test,energyFlux,PhaseMoment.mean,transport,s.velocity,smul_smul,mul_comm]

theorem Fixed.energy_flux {s : System W} {z : Zone a c N} {h : t ∈ I}
    (e : s.Fixed z h x) (i : Fin 4) : s.energyFlux i t x = 0 := by
  rw [phase_energyFlux,e,integral_smul_measure,pop_energy_flux,smul_zero]

end System
end Cuts.SI

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
