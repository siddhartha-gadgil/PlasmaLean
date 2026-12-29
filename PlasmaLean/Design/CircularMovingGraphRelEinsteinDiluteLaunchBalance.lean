/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelEinsteinDiluteLaunchData

/-! # Pressure, Maxwell stress and volume beta under dilution -/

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


namespace Device

open Bath.Burn.Rel.Einstein Grey

variable {τ b c a Λ : ℝ} {d : Device τ b}
open LaunchSI

namespace LaunchSI

variable {U : Set Space} {μ k : ℝ} {P : Space → ℝ} {B : Space → Space}

theorem equilibrium (e : Equilibrium U μ P B) (k : ℝ) :
    Equilibrium U μ (k^2 • P) (k • B) := by
  have f {F : Space → Space} (h : WeakSolenoidal U F) (c : ℝ) :
      WeakSolenoidal U (c • F) := by
    intro ψ a b s
    obtain ⟨i,j⟩ := h ψ a b s
    simp only [Pi.smul_apply,map_smul,integral_smul,j,smul_zero,and_true]
    exact i.smul c
  refine ⟨f e.1 k, fun X => ?_⟩
  have eq : (fun z => row μ ((k^2 • P) z) X ((k • B) z)) =
      k^2 • (fun z => row μ (P z) X (B z)) := by
    funext z
    simp only [row,Pi.smul_apply,smul_eq_mul,real_inner_smul_right,norm_smul,mul_pow,
      Real.norm_eq_abs,sq_abs,smul_sub,smul_smul]
    congr 2 <;> ring
  rw [eq]
  exact f (e.2 X) _

theorem beta (h : PositiveVolumeBeta μ U P B) (p : 0 < k) :
    PositiveVolumeBeta μ U (k^2 • P) (k • B) ∧
      volumeBeta μ U (k^2 • P) (k • B) = volumeBeta μ U P B := by
  have f : (fun z => ‖(k • B) z‖^2) = (fun z => k^2 * ‖B z‖^2) := by
    simp only [Pi.smul_apply,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs]
  have q : (∫ z in U, ‖(k • B) z‖^2) = k^2 * (∫ z in U, ‖B z‖^2) := by
    rw [f,integral_const_mul]
  have r : (∫ z in U, (k^2 • P) z) = k^2 * (∫ z in U, P z) := by
    simp only [Pi.smul_apply,smul_eq_mul,integral_const_mul]
  refine ⟨⟨h.permeability,h.measurable,h.pressure_integrable.const_mul _,?_,
    r.symm ▸ mul_pos (pow_pos p 2) h.pressure_pos,
    q.symm ▸ mul_pos (pow_pos p 2) h.magnetic_pos⟩,?_⟩
  · rw [f]
    exact h.magnetic_integrable.const_mul _
  unfold volumeBeta
  rw [r,q]
  field_simp

end LaunchSI

theorem launch_balance (d : Device τ b) (ha : 0 < a) (pl : 0 < Λ) :
    let h := size a Λ
    let Ω := Dilation.back h ⁻¹' core d.v.S d.v.w
    let P := d.v.pressure 512696.52288 461426.870592
    let B := d.v.field d.H
    let μ := permeability Gyro.epsVac
    let X := d.launchField a Λ
    let Q := d.launchPressure a Λ
    Equilibrium (DiluteMaxwell.vessel a Λ d.W) μ Q X ∧ PositiveVolumeBeta μ Ω Q X ∧
      0 < volumeBeta μ Ω Q X ∧ volumeBeta μ Ω Q X = volumeBeta pulsePermeability
        (core d.v.S d.v.w) P B := by
  obtain ⟨v,q⟩ := PositiveVolumeBeta.physical d.beta Gyro.eps_pos (size_pos ha pl)
  obtain ⟨v',q'⟩ := LaunchSI.beta v (inv_pos.mpr ha)
  have p := initial_balance d.wall (mul_pos (pow_pos ha 2) pl) Gyro.eps_pos
  rw [mul_left_comm SI.light (a^2) Λ] at p
  have e := LaunchSI.equilibrium p a⁻¹
  simp only [smul_smul,inv_pow,← div_eq_inv_mul] at v' q' e
  rw [vessel_eq]
  exact ⟨e,v',v'.pos,q'.trans q⟩

end Device
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
