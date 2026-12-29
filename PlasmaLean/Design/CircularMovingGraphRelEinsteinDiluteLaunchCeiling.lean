/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelEinsteinDiluteLaunchWinding

/-! # An all-space field ceiling and the price in coil current -/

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

/-- Comparison to the auxiliary metered apparatus at effective permittivity
ε₀/a². Every wire current gains a factor a² while the Cartesian current
density loses that same factor. The second identity on amperage instead
compares to the apparatus at ε₀ before dilution. -/
theorem coil_scaling (d : Device τ b) (ha : 0 < a) (pl : 0 < Λ) :
    let h := SI.light * Λ
    let I := fun i => h / magneticUnit (Gyro.epsVac/a^2) * d.amps i
    let M := fun i => (d.mount i).dilate (mul_pos light_pos pl)
    let J := totalCurrent M (h*d.ρ) I
    d.physicalAmps a Λ = a^2 • I ∧
    d.physicalAmps a Λ = a • (fun i => h / magneticUnit Gyro.epsVac * d.amps i) ∧
    ∀ z, d.physicalCurrent (size_pos ha pl) z = (a^2)⁻¹ • J ((a^2)⁻¹ • z) := by
  intro h I M J
  refine ⟨?_,?_,?_⟩
  · funext i
    rw [physicalAmps,(factor_eq ha Λ).1,mul_assoc]
    rfl
  · funext i
    rw [physicalAmps,(factor_eq ha Λ).2,mul_assoc]
    rfl
  have q := mul_pos light_pos pl
  obtain ⟨_,_,_,_,_,_,_,_,_,e,_⟩ := d.family _ q
  obtain ⟨_,_,_,_,_,f,_⟩ := Amplitude.family d.family (effective_pos ha) pl
  have g : J = (magneticUnit (Gyro.epsVac/a^2))⁻¹ •
      (fun x => h⁻¹ • totalCurrent d.mount d.ρ d.amps (h⁻¹ • x)) :=
    f.trans (congrArg ((magneticUnit (Gyro.epsVac/a^2))⁻¹ • ·) e)
  intro z
  rw [density_formula,g,Pi.smul_apply]
  unfold Dilation.back size h
  simp only [smul_smul,mul_inv_rev]
  congr 1
  ring

/-- Uniform in all physical dimensions Λ. This pointwise bound includes
the winding interiors and the canonical values on the current sheets.
No estimate of the later field at arbitrary space points is intended. -/
theorem launch_ceiling (d : Device τ b) {M : ℝ} (p : 0 < M) :
    ∀ᶠ a : ℝ in atTop, ∀ Λ : ℝ, ∀ z,
      ‖d.launchField a Λ z‖ < M ∧ ‖d.incidentField a Λ z‖ < M ∧
        ‖d.launchField a Λ z - d.incidentField a Λ z‖ < M := by
  obtain ⟨C,h⟩ := d.cap
  let K := ‖readB‖*C+C+C
  have np := h.pos
  have u := magnetic_positive Gyro.eps_pos
  filter_upwards [eventually_gt_atTop (magneticUnit Gyro.epsVac * K / M),
    eventually_gt_atTop 0] with a ha pa Λ z
  have g : LaunchSI.strength a * K < M := by
    rw [LaunchSI.strength,div_mul_eq_mul_div,div_lt_iff₀ pa,mul_comm M]
    exact (div_lt_iff₀ p).mp ha
  have b (v : Space) (hv : ‖v‖ ≤ K) : ‖LaunchSI.strength a • v‖ < M := by
    rw [norm_smul,Real.norm_of_nonneg (strength_pos pa).le]
    exact (mul_le_mul_of_nonneg_left hv (strength_pos pa).le).trans_lt g
  let x := Dilation.back (size a Λ) z
  have i := h.incident x
  have f := h.field x
  change ‖LaunchSI.strength a • d.v.field d.H x‖ < M ∧ ‖LaunchSI.strength a • d.H x‖ < M ∧
    ‖LaunchSI.strength a • d.v.field d.H x - LaunchSI.strength a • d.H x‖ < M
  rw [← smul_sub]
  exact ⟨b _ (f.trans (le_add_of_nonneg_right np)),
    b _ (i.trans (le_add_of_nonneg_left (by positivity))),
    b _ ((norm_sub_le _ _).trans (add_le_add f i))⟩

end Device
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
