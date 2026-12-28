/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialPhotonCostRecord

/-! # Six-species accounting at the perturbed launch -/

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
open scoped ContDiff ENNReal

namespace PhotonCost
open Rel.Transfer Rel.Kernel.Local.Reaction Planar.Kinetic Column MaxwellGroup

/-- Full kinetic stock of the six populations, in the same units as cellHeat. -/
def cellKinetic (u : Cell) : ℝ :=
  ∑ i : Fin 6, ∫ p, u (i,p) * shellK (masses i) p

theorem cellKinetic_zero : cellKinetic 0 = 0 := by
  apply Finset.sum_eq_zero
  intro i _
  apply integral_eq_zero_of_ae
  filter_upwards [species_ae (Lp.coeFn_zero ℝ 1 Species.μ) i] with p hp
  rw [hp,Pi.zero_apply,zero_mul]
  rfl

/-- A collar perturbation cannot conceal additional kinetic energy in
the fast ions or neutrons. Both zero moments are preserved. -/
theorem cellKinetic_launch {a : Preparation} {c N : ℝ} (z : Zone a c N)
    {u : Cell} (same : Perturb.Same u ((inventory z).cell 0)) :
    cellKinetic u = cellHeat u := by
  have zero (i : Fin 6) (h : (initialLaw z i).real univ = 0)
      (j : speciesLaw z i 0 = initialLaw z i) :
      (∫ p, u (i,p) * shellK (masses i) p) = 0 := by
    have := initial_finite z i
    rw [same.kinetic i,(inventory z).test
      (by norm_num : (0:ℝ) ∈ Icc 0 10) i (shellK (masses i)) (kinetic_meas _),
      j,Measure.measure_univ_eq_zero.mp ((measureReal_eq_zero_iff).mp h),integral_zero_measure,
      mul_zero]
  have h := zero 4 (congrFun (initial_counts z) 4) rfl
  have j := zero 5 (congrFun (initial_counts z) 5) rfl
  unfold cellKinetic cellHeat
  rw [Fin.sum_univ_castSucc,Fin.sum_univ_castSucc]
  change _ + (∫ p, u (4,p) * shellK (masses 4) p) +
    (∫ p, u (5,p) * shellK (masses 5) p) = _
  rw [h,j,add_zero,add_zero]

variable {τ b c ε Λ tol : ℝ} {d : Device τ b}
    {x : Zone d.a c 1} {y : Zone d.a c 0.9}
    {P : Parameters} {P₀ R N Q L C : ℝ} {s : Sensors} {rate : Fin 6 → ℝ → ℝ}
    (r : MeteredRun d.v d.H x y ε P P₀ R N Q L s rate d.W C Λ tol)

/-- The lab launch reading counts all six kinetic populations, including
the two fast product slots that are absent in the thermal observations. -/
theorem launch_six :
    r.input.state.signals.lab 0 =ᵐ[volume] fun z =>
      10^20 * Fusion.keV * cellKinetic (Operation.restore r.cells 0 z) := by
  have e := r.clear.si.initial
  rw [CompleteRun.scale_preimage,CompleteRun.scale_preimage] at e
  filter_upwards [e] with z h
  change r.system.lab 0 z = _
  rw [measured_lab r.certified.thermal]
  by_cases hi : z ∈ inner d Λ
  · rw [cellKinetic_launch x (h.first hi)]
  by_cases ho : z ∈ occupiedZone d Λ
  · rw [cellKinetic_launch y (h.second ho hi)]
  rw [h.outside ho,cellHeat_zero,cellKinetic_zero]

/-- Hence the particle term of the split is a full kinetic integral. -/
theorem mass_six (D : Set Space) :
    Cuts.mass D r.input.state.signals.lab 0 =
      10^20 * Fusion.keV * ∫ z in D, cellKinetic (Operation.restore r.cells 0 z) := by
  rw [Cuts.mass,← integral_const_mul]
  exact integral_congr_ae (ae_restrict_of_ae (launch_six r))

end PhotonCost
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
