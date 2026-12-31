/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalWidthInstalled

/-! # Charge scaling and the field times size at the endpoint -/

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
open Rel.Kernel.Local.Reaction Rel.Transfer RelJump
open MeteredRun Conduction Planar.Kinetic

namespace WallPhysical
open Angular Pulse.Every
open Discrepancy.Rays
open Average (Spacetime)

variable {τ β c ε M w Λ L F : ℝ} {v : Device τ β}
    {x : Zone v.a c 1} {y : Zone v.a c 0.9} {rate : Fin 6 → ℝ → ℝ}
    {S : ℝ → Ray.MatrixField} {u : Traces v} {J : Gaps u}
    {W : Set Space} {hi : Rel.Collision.A + 7000 ≤ F}
    {b : Family J x (Spatial.chargeUnit ε) M 10}
variable {α : Fin 6 → ℝ}

variable {K : ℝ} {d : Loaded b W S w Λ}
    {η τ₀ : ℝ} {χ : Weight}

open Gross.Tree.Kinetic Gross.Tree.Kinetic.Joint Occupation.Variable Orbit
open WallDiffusion Fast Fast.Charged

namespace Width
variable {r s t δ l A C : ℝ}

variable {q : ℝ}

theorem charge_current (m : Mixture) (q l P : ℝ) (j : Space) (D : Space →ₗ[ℝ] Space) :
    m.profile q l P j D = m.profile 1 l P (q⁻¹ • j) D := by
  simp only [Mixture.profile,Moments.deuteron,Moments.electron,smul_smul]
  congr 2 <;> ring

theorem center_charge (m : Mixture) (q : ℝ) (D : Data) (p : Species.Phase) :
    center m q D p = center m 1 D p := by
  unfold center
  rw [charge_current m q,smul_zero]

theorem dipole_charge (m : Mixture) (q : ℝ) (D : Data) (p : Species.Phase) :
    dipole m q D p = q⁻¹ * dipole m 1 D p := by
  unfold dipole
  rw [charge_current m q,affine,center_charge m q,center]
  ring

theorem critical_charge (m : Mixture) (P : 0 < q) (D : Data) (r : ℝ) :
    q * critical m q D r = critical m 1 D r := by
  unfold critical
  rw [Real.mul_iSup_of_nonneg P.le]
  congr 1
  funext p
  rw [center_charge m q,dipole_charge m q,abs_mul,abs_of_pos (inv_pos.mpr P)]
  rw [← mul_div_assoc]
  congr 1
  field_simp

theorem threshold_charge (J : Gaps u) (x : Zone v.a c 1) (P : 0 < q) (r : ℝ)
    (D : Ray.MatrixField) :
    q * threshold J x q r D = threshold J x 1 r D :=
  critical_charge _ P _ _

open Spatial

/-- The minimum length multiplier in metres. It scales every reference
length, including the unit radius. -/
def metres (J : Gaps u) (x : Zone v.a c 1) (ε r : ℝ) (D : Ray.MatrixField) :=
  SI.light * (threshold J x (chargeUnit ε) r D / r)

theorem size_product (J : Gaps u) (x : Zone v.a c 1) (e : 0 < ε) (r : ℝ)
    (D : Ray.MatrixField) :
    magneticUnit ε * metres J x ε r D =
      Fusion.keV / (SI.light * 1.602176634e-19) * (threshold J x 1 r D / r) := by
  rw [metres,← threshold_charge J x (charge_pos e) r D,magneticUnit]
  have h : 0 < Fusion.keV := by norm_num [Fusion.keV]
  have k := light_pos
  generalize threshold J x (chargeUnit ε) r D = a
  rw [chargeUnit]
  simp only [div_eq_mul_inv]
  field_simp

theorem size_scaling (J : Gaps u) (x : Zone v.a c 1) (e : 0 < ε) (r : ℝ)
    (D : Ray.MatrixField) :
    metres J x ε r D = Real.sqrt ε * metres J x 1 r D := by
  have m : 0 < magneticUnit ε := div_pos (electric_pos e) light_pos
  have h : magneticUnit ε * Real.sqrt ε = magneticUnit 1 := by
    rw [magneticUnit,magneticUnit,electricUnit,electricUnit,div_mul_eq_mul_div,
      ← Real.sqrt_mul (by unfold Fusion.keV; positivity),div_mul_cancel₀ _ e.ne',div_one]
  apply mul_left_cancel₀ m.ne'
  rw [size_product J x e,← mul_assoc,h,size_product J x zero_lt_one]

end Width

end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
