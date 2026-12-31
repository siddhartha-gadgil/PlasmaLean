/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastWaveJetFloor
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularMeterSI
public import PlasmaLean.Design.CircularMovingGraphRelResolvedBoundaryLayerRelative
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltTritiumWidth

/-! # Physical field energies in any measurable observation window -/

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
open Forms Contract
open Mild.Pulse.Spatial Cuts Bath.Burn.Retain
open Burn.Operating hiding I Layer SpatialLedger SpatialErrors
open Gross.Tree.Kinetic Gross.Tree.Kinetic.Joint
open Rel.Kernel.Local.Reaction Rel.Transfer RelJump
open MeteredRun Conduction Planar.Kinetic

namespace WallPhysical
open Occupation.Variable Orbit

variable {τ β c ε M w Λ L F : ℝ} {v : Device τ β}
    {x : Zone v.a c 1} {y : Zone v.a c 0.9} {rate : Fin 6 → ℝ → ℝ}
    {S : ℝ → Ray.MatrixField} {u : Traces v} {J : Gaps u}
    {W : Set Space} {hi : Rel.Collision.A+7000 ≤ F}
    {b : Family J x (Spatial.chargeUnit ε) M 10}
variable {α : Fin 6 → ℝ}

namespace Fast
open Angular
variable {d : Loaded b W S w Λ} {η ρ s : ℝ} {χ ψ : Weight} {Y : ℝ → RelJump.Square}

namespace Wave
open Onset
variable {K t : ℝ} {Z : Species.Phase → ℝ}


open WaveZone MaxwellGroup.Kirchhoff Discrepancy.Exterior
open Average
namespace Release
variable {a : Fin 6 → ℝ} {K₀ C : ℝ} {H : Species.Phase → ℝ}

open LaunchStress Mollifier.Residual

open Onset.Sensor Onset.Skew
variable {δ σ κ : ℝ} {h g : ℝ → ℝ} (D : Set Space) (e : Space)

theorem permittivity (d : Loaded b W S w Λ) : 0 < ε := by
  obtain ⟨z,m⟩ := exists_current d
  have q := (current_active d.profile.data z m).1
  by_contra! i
  have p : 0 < 10^20 * Fusion.keV := by norm_num [Fusion.keV]
  have k := Real.sqrt_eq_zero_of_nonpos (div_nonpos_of_nonneg_of_nonpos p.le i)
  exact q (by simp [chargeUnit,electricUnit,k])

/-- The observation window D is in the spatial units of the Maxwell equation. -/
def polarized (r : Physical d L hi α K) (D : Set Space) (e : Space) (t : ℝ) :=
  ε / 2 * ∫ z in Spatial.back ⁻¹' D, ⟪e,r.system.E t z⟫^2

def totalJoules (r : Physical d L hi α K) (t : ℝ) :=
  ε / 2 * ∫ z, ‖r.system.E t z‖^2

theorem calibrated_integral (r : Physical d L hi α K) (m : MeasurableSet D)
    (p : t ∈ Icc (0:ℝ) 10) (q : Space → ℝ)
    (hq : ∀ z : Space, q (electricUnit ε • z) = (electricUnit ε)^2 * q z) :
    ε / 2 * (∫ z in Spatial.back ⁻¹' D, q (r.system.E t z)) =
      pressureUnit * SI.light^3 / 2 * (∫ z in D, q (readE (actual r t z))) := by
  have a := permittivity d
  have j : (electricUnit ε)^2 = pressureUnit/ε :=
    Real.sq_sqrt (div_nonneg (by norm_num [pressureUnit,Fusion.keV]) a.le)
  let f := fun z => q (readE (actual r t z))
  have k : (∫ z in Spatial.back ⁻¹' D, q (r.system.E t z)) =
      ∫ z in Spatial.back ⁻¹' D, (electricUnit ε)^2 * f (Spatial.back z) := by
    apply integral_congr_ae
    filter_upwards [ae_restrict_of_ae (r.fields t p)] with z g
    rw [g.1,hq]
    rfl
  rw [k,integral_const_mul,scale_integral D m f,j]
  change _ = pressureUnit * SI.light^3 / 2 * ∫ z in D, f z
  field_simp

theorem polarized_eq (r : Physical d L hi α K) (m : MeasurableSet D)
    (p : t ∈ Icc (0:ℝ) 10) :
    polarized r D e t = pressureUnit * SI.light^3 / 2 *
      ‖Sensor.probe D e (actual r t)‖^2 := by
  rw [polarized,probe_integral]
  exact calibrated_integral D r m p (fun z => ⟪e,z⟫^2)
    (fun z => by rw [real_inner_smul_right,mul_pow])

theorem totalJoules_eq (r : Physical d L hi α K) (p : t ∈ Icc (0:ℝ) 10) :
    totalJoules r t = pressureUnit * SI.light^3 / 2 * ‖Onset.project (actual r t)‖^2 := by
  have g := calibrated_integral univ r MeasurableSet.univ p (fun z => ‖z‖^2)
    (fun z => by rw [norm_smul,mul_pow,Real.norm_eq_abs,sq_abs])
  rw [totalJoules,projection_integral]
  simpa only [preimage_univ,setIntegral_univ] using g

def signature (r : Physical d L hi α K) (t : ℝ) :=
  Onset.project (normalizedChange r t)

theorem signature_eq (r : Physical d L hi α K) (t : ℝ) :
    signature r t = (-2:ℝ) • ((t^2)⁻¹ • Onset.project (actual r t)) := by
  have k : Onset.project (field v d.width d.length) = 0 := by
    apply Lp.ext
    filter_upwards [Onset.select.coeFn_compLpL (field v d.width d.length),
      field_ae v d.width d.length,Lp.coeFn_zero Fiber 2 volume] with x i j l
    rw [Onset.project,i,j,l,Onset.select,ContinuousLinearMap.comp_apply,read_electric,map_zero,Pi.zero_apply]
  simp only [signature,normalizedChange,map_smul,map_sub,k,sub_zero,actual]

def totalPrice (A : MaxwellGroup.State) :=
  pressureUnit * SI.light^3 * ‖A‖^2 / 8

theorem normalized_energy (r : Physical d L hi α K) (m : MeasurableSet D)
    (p : t ∈ Icc (0:ℝ) 10) :
    polarized r D e t / t^4 = Sensor.price D e (signature r t) ∧
    totalJoules r t / t^4 = totalPrice (signature r t) := by
  rw [polarized_eq _ _ _ m p,totalJoules_eq r p,Sensor.price,totalPrice,
    signature_eq,map_smul,map_smul,probe_project]
  simp only [norm_smul,Real.norm_of_nonneg (by positivity : 0 ≤ (t^2)⁻¹),
    show ‖(-2:ℝ)‖ = 2 by norm_num]
  constructor <;> ring

theorem active (r : Physical d L hi α K) (s t : ℝ) :
    Onset.project (coefficient r s t) = coefficient r s t := by
  rw [coefficient,map_add,map_add,map_smul,map_smul,electric_scatter,electric_scatter,
    baseline,project_current _ _ (driver_mem _)]

theorem oriented_cheaper (r : Physical d L hi α K) (n : ‖e‖ = 1) (s t : ℝ) :
    Sensor.price D e (coefficient r s t) ≤ totalPrice (coefficient r s t) := by
  have h := Onset.probe_bound D e n (coefficient r s t)
  rw [active] at h
  have z : 0 < pressureUnit * SI.light^3 := by norm_num [pressureUnit,Fusion.keV,SI.light]
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) h 2) z.le) (by norm_num)

end Release

end Wave
end Fast

end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
