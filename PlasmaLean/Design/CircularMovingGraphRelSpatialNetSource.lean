/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialNetDensity

/-! # Common bounds for particle consumption and laboratory energy sources -/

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

namespace Net

/-- An electric current density bound in amperes per square metre. -/
def chargeCap (C : ℝ) := ∑ i : Fin 4, ‖SI.charge i‖ * (C * SI.light)

/-- A power density bound in watts per cubic metre. The terms account for
deposition, radiative and controller losses, fuel energy and electric work. -/
def powerCap (P : Parameters) (C E : ℝ) :=
  C + Distributed.ceiling P + (10^20 * Fusion.keV) * (400*P.rate) + E * chargeCap C

variable {tol : ℝ}

variable {K : Set Space} {l : ℝ} {j : Jet K 0} {A₀ B₀ D₀ E₀ : AnglePoint → Space}
    {a : Rel.Kernel.Preparation} {c ε : ℝ} {H : Space → Space}
    {v : TraceVacuum l j A₀ B₀ D₀ E₀} {x : Rel.Kernel.Zone a c 1} {y : Rel.Kernel.Zone a c 0.9}

open Spatial

variable {P : Parameters} {P₀ R N Q L C Λ : ℝ} {s : Sensors}
  {rate : Fin 6 → ℝ → ℝ} {W : Set Space}

variable (r : MeteredRun v H x y ε P P₀ R N Q L s rate W C Λ tol)

theorem consumption (i : PulseSpecies) {t : ℝ} (ht : t ∈ I) (z : Space) :
    ‖r.input.state.signals.consumption i t z‖ ≤ C / ‖Fusion.fusionEnergy‖ := by
  have c : 0 ≤ C := le_trans (by norm_num) r.valid.uniform.base
  have b : ‖r.input.state.signals.fusion t z‖ ≤ C := r.valid.uniform.nuclear t ht z
  have d := div_le_div_of_nonneg_right b (norm_nonneg Fusion.fusionEnergy)
  rw [Signals.consumption,norm_neg]
  cases i
  · rwa [PulseSpecies.burned,norm_div]
  · rwa [PulseSpecies.burned,norm_div]
  rw [PulseSpecies.burned,norm_zero]
  exact div_nonneg c (norm_nonneg _)

theorem charge (t : ℝ) (z : Space) : ‖r.system.current t z‖ ≤ chargeCap C := by
  unfold SI.System.current chargeCap
  apply (norm_sum_le _ _).trans
  apply Finset.sum_le_sum
  intro i _
  rw [norm_smul]
  exact mul_le_mul_of_nonneg_left (flow r i t z) (norm_nonneg _)

theorem fuel_loss (t : ℝ) (z : Space) :
    ‖Operation.power (Operation.lossK a.p P) r.cells t z‖ ≤ (10^20 * Fusion.keV) * (400*P.rate) := by
  have k := Distributed.cells r
  obtain ⟨p,h⟩ := (Operation.loss_meter a.p k.nonneg).bound _ (k.si.packed t z)
  have q : (0:ℝ) ≤ 10^20 * Fusion.keV := by norm_num [Fusion.keV]
  rw [Operation.power,norm_mul,Real.norm_of_nonneg p,Real.norm_of_nonneg q]
  exact mul_le_mul_of_nonneg_left h q

theorem sink (pl : 0 < Λ) (t : ℝ) (z : Space) :
    ‖r.input.state.signals.radiation t z + r.input.state.signals.sink t z‖ ≤
      Distributed.ceiling P + (10^20 * Fusion.keV) * (400*P.rate) := by
  have eq : r.input.state.signals.radiation t z + r.input.state.signals.sink t z =
      Distributed.cooling a.p P r.cells t z + Operation.power (Operation.lossK a.p P) r.cells t z := by
    rw [Distributed.cooling_split]
    change (Operation.powers a.p P r.cells).rad t z +
      (Operation.powers a.p P r.cells).sink t z = _
    simp only [Operation.powers,Pi.add_apply]
    ring
  obtain ⟨n,h⟩ := (Distributed.source r pl).bound t z
  rw [eq]
  refine (norm_add_le _ _).trans (add_le_add ?_ (fuel_loss r t z))
  rwa [Real.norm_of_nonneg n]

theorem heating (pl : 0 < Λ) {E : ℝ} {t : ℝ} (ht : t ∈ I) (z : Space)
    (e : ‖r.system.E t z‖ ≤ E) :
    ‖r.input.state.signals.heating t z‖ ≤ powerCap P C E := by
  have b : ‖r.input.state.signals.alpha t z‖ ≤ C := r.valid.uniform.heat t ht z
  have w : ‖r.input.state.signals.work t z‖ ≤ E * chargeCap C := by
    change ‖(∑ i, r.system.work i) t z‖ ≤ _
    rw [r.system.total_work,Real.norm_eq_abs]
    exact (abs_real_inner_le_norm _ _).trans
      (mul_le_mul e (charge r t z) (norm_nonneg _) ((norm_nonneg _).trans e))
  rw [Signals.heating,sub_sub,powerCap,add_assoc C]
  exact (norm_add_le _ _).trans (add_le_add ((norm_sub_le _ _).trans
    (add_le_add b (sink r pl t z))) w)

end Net

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
