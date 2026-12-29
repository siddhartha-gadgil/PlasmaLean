/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelEinsteinDiluteDebit

/-! # The same physical tube in a reduced-density pulse -/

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

variable {tol : ℝ}

variable {τ b c a : ℝ} {d : Device τ b}

variable {x : Zone d.a c 1} {y : Zone d.a c 0.9} {P : Parameters}
    {P₀ R N Q L C Λ : ℝ} {s : Sensors} {α : Fin 6 → ℝ}
    {r : MeteredRun d.v d.H x y (Gyro.epsVac/a^2) P P₀ R N Q L s (fun i z => α i/z^3) d.W C Λ tol}

variable {B : Set Space} {lo hi E₀ B₀ Z F : ℝ}
    {p : PulsePlan x y (core d.v.R d.v.z) (core d.v.S d.v.w) d.W B lo hi C Λ}
    {o : Observation p.U (Dilation.back (SI.light*Λ) ⁻¹' d.W) 10 (Gyro.epsVac/a^2)
      (MeteredRun d.v d.H x y (Gyro.epsVac/a^2) P P₀ R N Q L s (fun i z => α i/z^3) d.W C Λ tol)}
    {draw : ℝ≥0}

open Conduction

open Bath
variable {ρ M t χ : ℝ} {G : Space → ℝ}

private theorem scaled_unit (ha : 0 < a) :
    magneticUnit (Gyro.epsVac / a^2) = a * magneticUnit Gyro.epsVac := by
  unfold magneticUnit electricUnit
  rw [show 10^20 * Fusion.keV / (Gyro.epsVac / a^2) = a^2*(10^20 * Fusion.keV / Gyro.epsVac)
    by rw [div_div_eq_mul_div]; ring,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq ha.le]
  ring

theorem dilute_field (ha : 0 < a) (env : MagneticEnvelope d Gyro.epsVac ρ Λ M G)
    (r : MeteredRun d.v d.H x y (Gyro.epsVac/a^2) P P₀ R N Q L s (fun i z => α i/z^3)
      d.W C Λ tol)
    (u : r.Undisturbed) (ht : t ∈ Icc (0:ℝ) 10) {z : Space} (hz : z ∈ axisTube ρ Λ) :
    G z = ‖a⁻¹ • r.system.B t z‖^2 := by
  rw [env.onTube _ hz,(u.2 _ ht _ (env.cone.outer.quiet hz).2).2,scaled_unit ha,
    smul_smul,inv_mul_cancel_left₀ ha.ne']

theorem dilute_root (ha : 0 < a) (env : MagneticEnvelope d Gyro.epsVac ρ Λ M G)
    (u : r.Undisturbed) (ht : t ∈ Icc (0:ℝ) 10) {z : Space} (hz : z ∈ axisTube ρ Λ) :
    Real.sqrt (G z) = ‖a⁻¹ • r.system.B t z‖ := by
  rw [dilute_field ha env r u ht hz,Real.sqrt_sq (norm_nonneg _)]

theorem physical_norm (ha : 0 < a) (v : Space) :
    ‖(a^2)⁻¹ • v‖ = ‖a⁻¹ • v‖/a := by
  rw [norm_smul,norm_smul,Real.norm_of_nonneg (by positivity),Real.norm_of_nonneg (by positivity)]
  ring

theorem dilute_detected (ha : 0 < a) (env : MagneticEnvelope d Gyro.epsVac ρ Λ M G)
    (u : r.Undisturbed) (ht : t ∈ Icc (0:ℝ) 10) :
    (fun z => ‖(a^2)⁻¹ • r.system.B t z‖^2) '' axisTube ρ Λ =
      (fun w => w/a^2) '' levels d Gyro.epsVac ρ := by
  rw [← env.image,image_image]
  refine Set.EqOn.image_eq ?_
  intro z hz
  dsimp only
  rw [dilute_field ha env r u ht hz,physical_norm ha,div_pow]

end Device
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
