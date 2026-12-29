/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedSizeSpeed

/-! # Physical electron speed integrated over the pulse -/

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
open Rel.Kernel.Local.Reaction (Parameters Activation)
open Rel.Transfer (Sensors)
open Rel.Transfer.Sensors (shift)
open scoped Interval

open Pulse SheetRun Column
open Pulse.Discrepancy Pulse.Discrepancy.Exterior Pulse.Discrepancy.Comparison
open Pulse.Exterior Mollifier
variable {τ β c ε M w Λ L F : ℝ} {v : Device τ β}
    {x : Zone v.a c 1} {y : Zone v.a c 0.9} {rate : Fin 6 → ℝ → ℝ}
    {S : ℝ → Ray.MatrixField} {u : Traces v} {J : Gaps u}
    {W : Set Space} {hi : Rel.Collision.A+7000 ≤ F}
    {b : Family J x (Spatial.chargeUnit ε) M 10} {a : Space} {z : ℝ → Space → Cell}

open Forms Contract

open Mild.Pulse.Spatial Cuts Bath.Burn.Retain
open Burn.Operating hiding I Layer SpatialLedger SpatialErrors
variable {α : Fin 6 → ℝ} {d : BalancedPulse b W S w Λ L F hi (fun i t => α i/t^3)}

variable {A : Set Space} {X : Gross.Angle → Space} {U : Space} {R Z : ℝ → ℝ → ℝ}
    {δ ρ l frac joules : ℝ}

open Dilute.FirstFlux
open Rel.Kernel Rel.Kernel.Local Rel.Transfer
open PlasmaLean.Circular.Construction.Flow.Persist.Burn
namespace CrossingSize
variable {t : ℝ} {a₀ : Preparation} {n : ℝ}

local notation "mₑ" => restEnergy Bosch.electron
open IsotropicFlux

theorem velocity (p : Space) :
    ‖SI.speed (position .electron) p‖ = SI.light * Dilute.FirstFlux.speed mₑ p := by
  change ‖SI.light • Cuts.Capped.speedField mₑ p‖ = _
  rw [norm_smul,Real.norm_of_nonneg light_pos.le]
  simp [Dilute.FirstFlux.speed,Rel.Profile.speedVector,shellK,Capped.speedField,Capped.shellEnergy]

theorem instantaneous (x : Zone v.a c 1) (ht : t ∈ I) :
    IsotropicFlux.moment (position .electron) (fun _ => 1) (Gross.phase x (position .electron) t) =
      (10:ℝ)^20*(SI.light * number (x.electrons ht) mₑ) := by
  rw [IsotropicFlux.moment,Gross.phase_eq _ _ ht,integral_smul_measure,mul_one,
    ENNReal.toReal_ofReal (by positivity),smul_eq_mul]
  simp_rw [abs_one,one_mul,velocity]
  rw [integral_const_mul]
  rfl

theorem moment_integrable (x : Zone v.a c 1) (i : Fin 4) :
    IntegrableOn (fun t => IsotropicFlux.moment i (fun _ => 1) (Gross.phase x i t)) I := by
  let f := fun z : ℝ × Space => Gross.density x i z * ‖SI.speed i z.2‖
  have k : Integrable f volume := ((Gross.density_cont x i).mul
    (((SI.speed_smooth i).continuous.comp continuous_snd).norm)).integrable_of_hasCompactSupport
      (Gross.density_support x i).mul_right
  rw [Measure.volume_eq_prod] at k
  apply Integrable.congr k.integral_prod_left.integrableOn
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  have h : Continuous (fun p : Space => Gross.density x i (t,p)) :=
    (Gross.density_cont x i).comp (continuous_const.prodMk continuous_id)
  rw [IsotropicFlux.moment,Gross.phase,integral_withDensity_eq_integral_toReal_smul
    h.measurable.ennreal_ofReal (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  apply integral_congr_ae
  filter_upwards with p
  simp only [f,ENNReal.toReal_ofReal (Gross.density_nonneg x i ht p),smul_eq_mul,abs_one,one_mul]

/-- Integrated population mean speed in metres, with time in seconds.
The mean is taken separately at each instant. -/
def distance (x : Zone v.a c 1) :=
  IsotropicFlux.pulse x (position .electron) (fun _ => 1) I / 10^20

theorem distance_lower (x : Zone v.a c 1) : 713506050.04 ≤ distance x := by
  have k := setIntegral_mono_on (f := fun _ => (10:ℝ)^20 * (SI.light * 0.238))
    (integrableOn_const (ne_of_lt isCompact_Icc.measure_lt_top)) (moment_integrable x (position .electron))
      measurableSet_Icc fun t ht => by
    rw [instantaneous x ht]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (electron_speed x ht).le light_pos.le) (by positivity)
  rw [setIntegral_const,smul_eq_mul,show volume.real I = 10 by norm_num [I,Real.volume_real_Icc] ] at k
  unfold distance IsotropicFlux.pulse
  rw [SI.light] at k
  linarith only [k]

end CrossingSize

end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
