/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastWaveJetInductionNet

/-! # Measurement of the normalized magnetic cross term -/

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


theorem launch_pair (d : Loaded b W S w Λ) (X : MaxwellGroup.State) :
    ⟪field v d.width d.length,X⟫ =
      ∫ z, ⟪readB (X z),Traces.physical v w Λ z⟫ := by
  rw [real_inner_comm,L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [field_ae v d.width d.length] with z h
  rw [h,← pair_readB]
  simp [PiLp.inner_apply]

theorem launch_orthogonal (d : Loaded b W S w Λ) (X : MaxwellGroup.State) :
    ⟪field v d.width d.length,Onset.project X⟫ = 0 := by
  rw [launch_pair d]
  apply integral_eq_zero_of_ae
  filter_upwards [Onset.select.coeFn_compLpL X] with z g
  rw [Onset.project,g,Onset.select,ContinuousLinearMap.comp_apply]
  have j : readB (injection (readE (X z))) = 0 := by
    ext i
    fin_cases i <;> simp [readB,injection]
  rw [j,inner_zero_left,Pi.zero_apply]

/-- Subtract the known static coil field from the launch reading only.
The time difference already removes that field from the first factor. -/
def magneticCross (r : Physical d L hi α K) (t : ℝ) :=
  -(∫ z, ⟪r.system.B t z - r.system.B 0 z, r.system.B 0 z - background d z⟫) /
    ((magneticUnit ε)^2 * SI.light^3 * t^2)

theorem magneticCross_eq (r : Physical d L hi α K) (i : t ∈ Icc (0:ℝ) 10) :
    magneticCross r t = -⟪field v d.width d.length,inducedRead r t⟫ := by
  let A := field v d.width d.length
  let f := fun z => ⟪readB ((actual r t - A) z), Traces.physical v w Λ z⟫
  have h : QuasiMeasurePreserving Spatial.back volume volume :=
    Measure.quasiMeasurePreserving_smul volume (inv_ne_zero light_pos.ne')
  have y := h.ae (Lp.coeFn_sub (actual r t) A)
  have m := h.ae (field_ae v d.width d.length)
  have e : actual r 0 = A := by simp [actual,forced,interaction,free_zero,A]
  have c : (∫ z, ⟪r.system.B t z - r.system.B 0 z, r.system.B 0 z - background d z⟫) =
      ∫ z, (magneticUnit ε)^2 * f (Spatial.back z) := by
    apply integral_congr_ae
    filter_upwards [r.fields t i,r.fields 0 (by norm_num),y,m] with z a k b l
    have j := k.2
    change r.system.B 0 z = magneticUnit ε • (readB (actual r 0 (Spatial.back z)) + _) at j
    rw [e] at j
    unfold background f
    rw [a.2,j,b,Pi.sub_apply,map_sub,smul_add,smul_add,add_sub_add_right_eq_sub,
      add_sub_cancel_right,← smul_sub,real_inner_smul_left,real_inner_smul_right,
      show A (Spatial.back z) = _ from l,read_magnetic,sq,mul_assoc]
    rfl
  have u := Sensor.scale_integral univ MeasurableSet.univ f
  simp only [preimage_univ,setIntegral_univ] at u
  have j : magneticUnit ε ≠ 0 := by
    have pe := permittivity d
    have y : 0 < pressureUnit := by norm_num [pressureUnit,Fusion.keV]
    exact div_ne_zero (Real.sqrt_pos_of_pos (div_pos y pe)).ne' light_pos.ne'
  rw [magneticCross,c,integral_const_mul,u,inducedRead,inner_sub_right,
    launch_orthogonal d,sub_zero,divided,real_inner_smul_right,launch_pair d]
  change _ = -((t^2)⁻¹ * ∫ z, f z)
  rw [← mul_assoc,div_mul_eq_div_div,neg_div,mul_div_cancel_left₀ _
    (mul_ne_zero (pow_ne_zero 2 j) (pow_ne_zero 3 light_pos.ne'))]
  ring

end Release

end Wave
end Fast

end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
