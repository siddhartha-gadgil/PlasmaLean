/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelFirstFluxWeights

/-! # SI charge and kinetic power coefficients for both pressure faces -/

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

variable {a : Preparation} {c N : ℝ} (z : Zone a c N)

/-- Signed charge coefficient per physical square metre, for density
scale k and dimensionless density jump δ. -/
def charge (k δ : ℝ) :=
  Conduction.carrierSI * δ / k * (∑ i, charges 1 i * moment z i (fun _ => 1)) / 4

def kinetic (k δ : ℝ) :=
  Fusion.keV * 10^20 * SI.light * δ / k * (∑ i, moment z i (shellK (masses i))) / 4

theorem charge_eq (k δ : ℝ) : charge z k δ =
    -(10^20 * 1.602176634e-19 * SI.light * δ / k * excess z / 4) := by
  rw [charge,charge_sum,Conduction.carrierSI]
  ring

/-- The physical coefficients decrease as 1/k when the pulse is dilated. -/
theorem inward (j : a.Sharp) {k : ℝ} (p : 0 < k) :
    charge z k 0.1 < -(3.1 * 10^7)/k ∧ charge z k 0.9 < -(2.8 * 10^8)/k := by
  have e := excess_lower z j
  rw [charge_eq,charge_eq,SI.light]
  constructor <;> field_simp <;> linarith only [e]

theorem kinetic_bounds (j : a.Sharp) {k δ : ℝ} (p : 0 < k) (r : 0 < δ) :
    0 < kinetic z k δ ∧
    6.5 * kinetic z k δ < 16 * (Fusion.keV * 10^20 * SI.light * δ / k) := by
  let s := Fusion.keV * 10^20 * SI.light * δ / k
  have ps : 0 < s := by
    unfold s Fusion.keV SI.light
    positivity
  obtain ⟨u,v⟩ := matter_bounds z j
  rw [kinetic,kinetic_sum, mul_div_assoc]
  exact ⟨mul_pos ps u,by
    change 6.5 * (s * (matter z / 4)) < 16 * s
    linarith only [mul_lt_mul_of_pos_left v ps,ps]⟩

end FirstFlux

end Dilute
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
