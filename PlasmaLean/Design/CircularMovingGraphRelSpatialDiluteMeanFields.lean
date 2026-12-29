/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialDiluteDifference

/-! # Whole-vessel root-mean-square ceilings at every physical time -/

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
open Brightness PhotonCost Device


def MeanFields (a e b' : ℝ)
    (r : MeteredRun d.v d.H x y (Gyro.epsVac/a^2) P P₀ R N Q L s (fun i z => α i/z^3)
      d.W C Λ tol) :=
  let W := DiluteMaxwell.vessel a Λ d.W
  ∀ t ∈ Icc (0:ℝ) (a^2*10),
    AverageSquare W (volume.real W) (e^2) (DiluteMaxwell.electric a r t) ∧
    AverageSquare W (volume.real W) (b'^2) (DiluteMaxwell.magnetic a r t)

theorem mean_fields {e b' : ℝ} (rec : d.Record p o draw E₀ B₀ Z F r) (ha : 1 ≤ a)
    (cap : ∀ z, ‖d.launchField a Λ z‖ < b'/2)
    (ec : E₀ / (SI.light*Λ) < volume.real d.W * e^2)
    (bc : B₀ / (SI.light*Λ) < volume.real d.W * (b'/2)^2) :
    MeanFields a e b' r := by
  unfold MeanFields
  intro W t ht
  have pa := zero_lt_one.trans_le ha
  have pk := sq_pos_of_pos pa
  have u := one_le_pow₀ ha (n:=2)
  have pd := mul_pos light_pos rec.protected_core.positive
  have m : MeasurableSet (Dilation.back (SI.light*Λ) ⁻¹' d.W) :=
    d.wall.wall.op.measurableSet.preimage (back_meas _)
  have x := rec.electromagnetic _ (clock_time pk ht)
  have v : volume.real W = _ := vessel_size d pa pd
  have y := square_reduced pk u pd m x.1 ec (by positivity)
  have z := square_reduced pk u pd m x.2 bc (by positivity)
  rw [← v] at y z
  refine ⟨y,from_difference (X:=d.launchField a Λ) ?_ cap ?_ ?_⟩
  · have h := LaunchCap.field_measurable d.v d.field_continuous.measurable
    exact (h.comp (back_meas _)).const_smul _
  · unfold W
    rw [LaunchSI.vessel_eq]
    exact ((Dilation.scale_compact (LaunchSI.size_pos pa rec.protected_core.positive)
      d.wall.wall.cp).isBounded.subset subset_closure).measure_lt_top
  rw [← (canonical_release pa rec.protected_core.undisturbed.1).2]
  have eq : DiluteMaxwell.magnetic a r t - DiluteMaxwell.magnetic a r 0 =
      reduced (a^2) (r.system.B (t/a^2)-r.system.B 0) := by
    funext x
    simp [DiluteMaxwell.magnetic,DiluteMaxwell.rescale,reduced,back,smul_sub]
  rw [eq]
  exact z

end Dilute
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
