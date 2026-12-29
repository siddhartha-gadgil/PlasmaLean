/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelEinsteinDiluteLaunchStress

/-! # Physical one-sided pressure and magnetic jumps -/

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

/-- Each one-sided extension in physical coordinates. -/
def side (a Λ : ℝ) (F : Space → Space) : Space → Space :=
  strength a • (F ∘ Dilation.back (size a Λ))

theorem side_eq (p : 0 < size a Λ) (F : Space → Space) (z : Space) :
    side a Λ F (size a Λ • z) = strength a • F z := by
  simp only [side,Pi.smul_apply,Function.comp_apply,Dilation.back,inv_smul_smul₀ p.ne']

variable {pr : Preparation} {n : ℝ}

/-- Pressure calculated from the actual initial density of this region. -/
def tensor (a : ℝ) (u : Zone pr c n) (X Y : Space) : ℝ :=
  n * (10^20/a^2) * Fusion.keV * u.totalStress (t := 0) (by constructor <;> norm_num) X Y

theorem tensor_eq (a : ℝ) (u : Zone pr c n) (X Y : Space) :
    tensor a u X Y = (a^2)⁻¹ * u.pascalTensor (t := 0) (by constructor <;> norm_num) X Y := by
  unfold tensor Zone.pascalTensor
  ring

theorem tensor_value (a : ℝ) (u : Zone pr c n) (X Y : Space) :
    tensor a u X Y = (512696.52288*n/a^2)*⟪X,Y⟫ := by
  rw [tensor_eq,u.pascal_tensor,u.pressure_constant (t := 0) (by constructor <;> norm_num)]
  ring

private theorem scale (a : ℝ) (F G : Space) :
    ‖strength a • G‖^2 - ‖strength a • F‖^2 =
      (a^2)⁻¹ * (‖magneticUnit Gyro.epsVac • G‖^2 - ‖magneticUnit Gyro.epsVac • F‖^2) := by
  simp only [strength,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs]
  ring

end LaunchSI

variable (x : Zone d.a c 1) (y : Zone d.a c 0.9)

/-- The tensor jump relations use the actual physical permeability.
The side extensions need agree only at their respective boundary. -/
def DiluteJumps (a Λ : ℝ) : Prop :=
  ∀ q : AnglePoint, ∀ X Y : Space,
    let u := size a Λ • torusMap d.v.R d.v.z q
    let v := size a Λ • torusMap d.v.S d.v.w q
    (‖side a Λ d.v.G u‖^2 - ‖side a Λ d.v.F u‖^2)*⟪X,Y⟫ =
      2*permeability Gyro.epsVac*(tensor a x X Y - tensor a y X Y) ∧
    (‖side a Λ (d.H + d.v.correction.Y) v‖^2 - ‖side a Λ d.v.G v‖^2)*⟪X,Y⟫ =
      2*permeability Gyro.epsVac*tensor a y X Y

theorem dilute_jumps (ha : 0 < a) (pl : 0 < Λ) : DiluteJumps x y a Λ := by
  intro q X Y u v
  obtain ⟨f,g⟩ := ((d.trials x y).2.2 Gyro.epsVac Gyro.eps_pos).1 q X Y
  simp only [u,v,side_eq (size_pos ha pl),Pi.add_apply,LaunchSI.scale,tensor_eq,
    mul_assoc (a^2)⁻¹,f,g]
  constructor <;> ring

theorem launch_traces (d : Device τ b) (ha : 0 < a) (pl : 0 < Λ)
    (q : AnglePoint) :
    let u := size a Λ • torusMap d.v.R d.v.z q
    let v := size a Λ • torusMap d.v.S d.v.w q
    d.launchField a Λ u = side a Λ d.v.G u ∧
    d.launchField a Λ v = side a Λ (d.H + d.v.correction.Y) v := by
  obtain ⟨i,o⟩ := Amplitude.traces d.wall
  change side a Λ (d.v.field d.H) _ = _ ∧ side a Λ (d.v.field d.H) _ = _
  simp only [side_eq (size_pos ha pl),i,o,and_self]

end Device
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
