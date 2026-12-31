/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastColdMoments
public import PlasmaLean.Design.CircularMovingGraphRelFirstFluxElectron

/-! # Single-species support and initial pressures for the calibrated data -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace

open Layer
namespace Matched
open PhaseData CoilControl CoilControl.SmoothBoundary CurvedFace Dilute.FirstFlux
open Fields.QSRank Vacuum RelBackground
open scoped Classical

namespace Resolved
open Kernel Flight Flight.Species Rel.Mild MaxwellGroup
open Pulse Pulse.Exterior Column Mollifier
open scoped Pointwise

namespace WallPhysical
namespace Width
variable {τ β c w Λ L M e : ℝ} {v : Device τ β}
    {x : Zone v.a c 1} {y : Zone v.a c 0.9}
    {u : Traces v} {J : Gaps u} {W : Set Space}
    {r R Rₘ C K P q l η : ℝ} {j : Space} {S : Ray.MatrixField}
    {D : ℝ → Ray.MatrixField}
    {a : Preparation} {N : ℝ} {z : Zone a c N}

open InnerProductSpace Mollifier.Residual

variable (z : Zone a c N)

theorem cold_deuterium :
    ∀ᵐ p ∂(calibrated z).D.law, shellK (calibrated z).D.mass p ≤ 200 := by
  have t : (0:ℝ) ∈ Icc 0 10 := by norm_num
  exact Measure.ae_smul_measure
    (survivorLaw_support a.ht (by norm_num [Bosch.D] : 0 < Bosch.D) Collision.masses.1
      (z.d.du _ t).1) _

theorem cold_tritium :
    ∀ᵐ p ∂(calibrated z).T.law, shellK (calibrated z).T.mass p ≤ 200 := by
  have t : (0:ℝ) ∈ Icc 0 10 := by norm_num
  exact Measure.ae_smul_measure
    (survivorLaw_support a.ht (by norm_num [Bosch.Tm] : 0 < Bosch.Tm) Collision.masses.2.1
      (z.d.dv _ t).1) _

theorem cold_electron :
    ∀ᵐ p ∂(calibrated z).E.law, shellK (calibrated z).E.mass p ≤ 55 := by
  have k : (0:ℝ) ∈ Icc 0 10 := by norm_num
  change ∀ᵐ p ∂ENNReal.ofReal 1 • z.electronFlow 0, _
  rw [z.electronFlow_eq k]
  exact Measure.ae_smul_measure ((z.control.profile k).support.mono fun _ h => h.2) _

theorem cold_sharp (j : a.Sharp) :
    ∀ᵐ p ∂(calibrated z).E.law, shellK (calibrated z).E.mass p ≤ 34 :=
  Measure.ae_smul_measure (sharp_support z j) _

theorem initial_ion_moments :
    ((calibrated z).moments 1).RD ∈ Icc (14:ℝ) 15 ∧
    ((calibrated z).moments 1).RT ∈ Icc (14:ℝ) 15 := by
  have h : (0:ℝ) ∈ Icc 0 10 := by norm_num
  obtain ⟨d,t⟩ := fuel_laws a.ht z.d h
  obtain ⟨u,i,v⟩ := one_launch a.ht a.fuel (by norm_num [Bosch.D] : 0 < Bosch.D) Collision.masses.1
  obtain ⟨y,b,w⟩ := one_launch a.ht a.fuel (by norm_num [Bosch.Tm] : 0 < Bosch.Tm)
    Collision.masses.2.1
  change Layer.R (ENNReal.ofReal 2 • survivorLaw a.ht Bosch.D z.u 0) Collision.D 1 ∈
    Icc (14:ℝ) 15 ∧ Layer.R (ENNReal.ofReal 2 • survivorLaw a.ht Bosch.Tm z.v 0) Collision.T 1 ∈
    Icc (14:ℝ) 15
  rw [scale_R _ _ _ zero_le_two,scale_R _ _ _ zero_le_two,pressure_R,pressure_R,d.moment,t.moment]
  simp only [Burn.fuelEnergy,z.d.init₁,z.d.init₂,mul_one,mem_Icc]
  refine ⟨⟨?_,?_⟩,?_,?_⟩ <;> linarith only [u,i,v,y,b,w]

end Width

end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
