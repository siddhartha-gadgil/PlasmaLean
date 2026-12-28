/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialConductionUniform

/-! # Linked winding current on the actual dilated torus in SI units -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Bath.Burn Bath.Burn.Rel Rel.Mild CoilControl
open Rel.Kernel.Local.Reaction (Parameters)
open Rel.Transfer (Sensors)
open Fields MeasureTheory Set Filter Topology Metric Flight Flight.Species
open Pulse Cuts PhaseData
open Burn.Operating hiding I Layer SpatialLedger SpatialErrors

variable {K : Set Space} {l : ℝ} {j : Jet K 0} {A₀ B₀ D₀ E₀ : AnglePoint → Space}
    {a : Rel.Kernel.Preparation} {c ε : ℝ} {H : Space → Space}
    {v : TraceVacuum l j A₀ B₀ D₀ E₀} {x : Rel.Kernel.Zone a c 1} {y : Rel.Kernel.Zone a c 0.9}

open Bath.Burn.Retain PlasmaLean.Contract

open Spatial Stress Forms
open scoped RealInnerProductSpace

open Vacuum CoilControl.SmoothBoundary Real
open scoped ContDiff Interval
open MeteredRun
open Fields.QSRank MaxwellGroup Discrepancy.Rays.Maxwell.Actual
namespace Conduction
open Rel.Transfer Rel.Kernel.Local.Reaction Planar.Kinetic

open scoped NNReal

variable {τ b h ρ Λ M δ : ℝ}

/-- Signed reference current converted to physical amperes. -/
def linkedSI (d : Device τ b) (ε Λ : ℝ) :=
  (SI.light*Λ) / magneticUnit ε * linked d.v d.H pulsePermeability

/-- The positive-thickness windings from the realized family, dilated
and supplied with their individual SI currents. -/
def mountedCurrent (d : Device τ b) (ε : ℝ) (pl : 0 < Λ) :=
  totalCurrent (fun i => (d.mount i).dilate (mul_pos light_pos pl))
    ((SI.light*Λ)*d.ρ) (d.windingAmp ε Λ)

private theorem torus_scale (L : ℝ) (R z : ℝ → ℝ → ℝ) :
    torusMap (fun u v => L*R u v) (fun u v => L*z u v) = L • torusMap R z := by
  funext q
  ext i
  fin_cases i <;> simp [Forms.torusMap,cylPoint,mul_assoc]

private theorem longitude_scale {L : ℝ} (he : 0 < ε) (pl : 0 < L)
    (R z : ℝ → ℝ → ℝ) (H : Space → Space) :
    toroidalPeriod (magneticUnit ε • (H ∘ Dilation.back L))
      (fun u v => L*R u v) (fun u v => L*z u v) 0 / permeability ε =
      L/magneticUnit ε * (toroidalPeriod H R z 0 / pulsePermeability) := by
  have ap (A : AnglePoint →L[ℝ] Space) (y : AnglePoint) : (L • A) y = L • A y := rfl
  have h : toroidalPeriod (magneticUnit ε • (H ∘ Dilation.back L))
      (fun u v => L*R u v) (fun u v => L*z u v) 0 =
      magneticUnit ε * (L * toroidalPeriod H R z 0) := by
    simp only [toroidalPeriod,torusForm,torus_scale,fderiv_const_smul_field,
      ContinuousLinearMap.comp_apply,innerSL_apply_apply,Pi.smul_apply,Dilation.back,
      Function.comp_apply,inv_smul_smul₀ pl.ne',ap,real_inner_smul_left,
      real_inner_smul_right,intervalIntegral.integral_const_mul]
    exact mul_left_comm _ _ _
  rw [h,← magnetic_match he]
  have hd := magnetic_positive he
  have hp := pulsePermeability_pos
  field_simp

/-- The denominator is measured by the winding field alone. The two
pressure sheets are excluded. This is independent of how the linked
current is apportioned among conductors. -/
theorem linkedSI_eq (d : Device τ b) (he : 0 < ε) (pl : 0 < Λ) :
    linkedSI d ε Λ =
      toroidalPeriod (volumeField (permeability ε) (mountedCurrent d ε pl))
        (fun u v => SI.light*Λ*d.v.S u v)
        (fun u v => SI.light*Λ*d.v.w u v) 0 / permeability ε := by
  have eq := (Amplitude.family d.family he pl).2.2.2.2.2.2.2.1
  change volumeField (permeability ε) (mountedCurrent d ε pl) =
    magneticUnit ε • (volumeField pulsePermeability (totalCurrent d.mount d.ρ d.amps)
      ∘ Dilation.back (SI.light*Λ)) at eq
  rw [eq,← d.winding,longitude_scale he (mul_pos light_pos pl)]
  rfl

theorem abs_linkedSI_pos (d : Device τ b) (he : 0 < ε) (pl : 0 < Λ)
    (a : linked d.v d.H pulsePermeability ≠ 0) : 0 < |linkedSI d ε Λ| :=
  abs_pos.mpr (mul_ne_zero (div_pos (mul_pos light_pos pl) (magnetic_positive he)).ne' a)

end Conduction
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
