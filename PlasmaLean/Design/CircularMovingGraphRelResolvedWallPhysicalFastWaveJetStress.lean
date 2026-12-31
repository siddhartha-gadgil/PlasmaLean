/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastWaveJetVirial

/-! # Uniform stress margin on the physical near-vacuum layer -/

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

open Velocity Mollifier.Residual
variable (d : Loaded b W S w Λ)

include d in
theorem pRow_eq (e : Space) :
    pRow (J.state w Λ (S (w/Λ))) e =
      stressRow (x:=x) (ε:=ε) (J:=J) (w:=w) (Λ:=Λ) (S:=S) e :=
  funext fun z => by
    rw [pRow,pressure_identification _ _ d.length]
    exact ((physical_moments d.profile.data d.width d.length d.stress z).2.2.2 e).symm

include d in
theorem launch_trace_lower (z : Space) :
    let Y := J.state w Λ (S (w/Λ))
    14.4 * gasFraction v w Λ z ≤ Y.pressure z + thirdTrace (Y.stress z) := by
  intro Y
  have k := d.initial.lower z
  have r : ∀ e, particleRow (fun p => launch x (chargeUnit ε) Y (z,p)) e =
      Y.pressure z • e + Y.stress z e :=
    fun e => (congrFun (pRow_eq (d:=d) e) z).symm
  rw [trace_identity r] at k
  unfold gasFraction
  linarith only [k]

include d in
theorem row_data_bound {e : Space} (h : ‖e‖ = 1) :
    let Y := J.state w Λ (S (w/Λ))
    ∃ C > (0:ℝ), ∀ z, let θ := gasFraction v w Λ z
      |Y.pressure z| ≤ C*θ ∧ |thirdTrace (Y.stress z)| ≤ C*θ ∧ ‖Y.stress z e‖ ≤ C*θ := by
  intro Y
  obtain ⟨B,p,k⟩ := pressure_bounds J
  let m := |M * (w/Λ)|
  have g : 0 ≤ m := abs_nonneg _
  refine ⟨(1+m)*B,by positivity,?_⟩
  intro z θ
  have a : Y.pressure z ∈ Icc 0 (B*θ) := k d.width Λ z
  have y : ∀ x : Space, |⟪Y.stress z x,x⟫| ≤ m * Y.pressure z * ‖x‖^2 :=
    fun x => by
      refine le_trans ?_ (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_abs_self (M*(w/Λ))) a.1) (sq_nonneg _))
      dsimp only [Y]
      rw [pressure_identification _ _ d.length]
      exact d.stress.bound (Λ⁻¹ • z) x
  have t : (1+m)*Y.pressure z ≤ (1+m)*B*θ := by
    rw [mul_assoc _ B]
    exact mul_le_mul_of_nonneg_left a.2 (by positivity)
  have n := norm_of_diag (initial_symm d z) y e
  rw [h,mul_one] at n
  rw [abs_of_nonneg a.1]
  exact ⟨by linarith [a.1,mul_nonneg g a.1],(trace_bound y).trans (by linarith [a.1]),
    n.trans (by linarith [a.1])⟩

include d in
theorem row_norm_bound {e : Space} (h : ‖e‖ = 1) :
    let Y := J.state w Λ (S (w/Λ))
    ∃ C > (0:ℝ), ∀ z, let θ := gasFraction v w Λ z
      ‖pRow Y e z‖ ≤ C*θ ∧ ‖Velocity.stress (calibrated x) Y e z‖ ≤ C*θ := by
  intro Y
  let m := calibrated x
  obtain ⟨A,j,t⟩ := row_data_bound (d:=d) h
  obtain ⟨B,u⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s:=Icc (0:ℝ) 1) (smooth_Z m).continuous.continuousOn
  obtain ⟨D,r⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s:=Icc (0:ℝ) 1) (smooth_Z₂ m).continuous.continuousOn
  have i : 0 ≤ B := (norm_nonneg _).trans (u 0 (left_mem_Icc.mpr zero_le_one))
  have k : 0 ≤ D := (norm_nonneg _).trans (r 0 (left_mem_Icc.mpr zero_le_one))
  refine ⟨2 * (1 + B + D) * A,by positivity,?_⟩
  intro z θ
  have p : 0 ≤ θ := (Mollifier.range d.width (expand Λ (outsideRegion v)) z).1
  have n := mul_nonneg j.le p
  have l : Y.scale z ∈ Icc (0:ℝ) 1 := Ioc_subset_Icc_self (initial_scale d z)
  obtain ⟨a,b,c⟩ := t z
  constructor
  · refine (norm_add_le _ _).trans ?_
    rw [norm_smul,h,mul_one,Real.norm_eq_abs]
    have g := add_le_add a c
    apply le_trans g
    dsimp only [θ]
    nlinarith only [mul_nonneg (add_nonneg i k) n]
  have y : |Y.pressure z + thirdTrace (Y.stress z)| ≤ 2*(A*θ) :=
    (abs_add_le _ _).trans ((add_le_add a b).trans_eq (two_mul _).symm)
  unfold Velocity.stress Velocity.row Velocity.isotropic
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul,norm_smul,h,mul_one,Real.norm_eq_abs]
  apply (add_le_add_left (abs_sub _ _) _).trans
  rw [abs_mul,abs_mul]
  have g := mul_le_mul y (show |Velocity.Z m _| ≤ B from u _ l) (abs_nonneg _)
    (by positivity)
  have f := mul_le_mul b (show |Z₂ m _| ≤ D from r _ l) (abs_nonneg _) n
  have j := mul_le_mul (r _ l) c (norm_nonneg _) k
  apply le_trans (add_le_add (add_le_add g f) j)
  dsimp only [θ]
  linarith only [n]

include d in
/-- No scale separation is used. The small parameter is the fractional
occupation of the smoothing kernel, independent of the size of the device. -/
theorem vacuum_stress {e : Space} (n : ‖e‖ = 1) :
    let Y := J.state w Λ (S (w/Λ))
    ∃ C > (0:ℝ), ∃ a > (0:ℝ), ∃ δ > (0:ℝ), ∀ z,
      fraction w (expand Λ (outsideRegion v)) z ≤ δ →
      ‖pRow Y e z‖ ≤ C * gasFraction v w Λ z ∧
      ‖Velocity.stress (calibrated x) Y e z‖ ≤ C * gasFraction v w Λ z ∧
      a * gasFraction v w Λ z ≤ ⟪Velocity.stress (calibrated x) Y e z -
        ZB (calibrated x) (Y.scale z) • pRow Y e z,e⟫ := by
  intro Y
  obtain ⟨C,p,h⟩ := row_norm_bound (d:=d) n
  obtain ⟨δ,w₀,k⟩ := ShapeBound.margins x v.sharp
  refine ⟨C,p,0.000432,by norm_num,δ,w₀,?_⟩
  intro z t
  obtain ⟨a,b⟩ := h z
  refine ⟨a,b,?_⟩
  have r : 0 ≤ gasFraction v w Λ z :=
    (Mollifier.range d.width (expand Λ (outsideRegion v)) z).1
  rcases r.eq_or_lt with h | h
  · rw [← h,mul_zero] at a b ⊢
    rw [norm_le_zero_iff.mp a,norm_le_zero_iff.mp b,smul_zero,sub_self,inner_zero_left]
  rw [response_projection _ _ n]
  have u := launch_trace_lower (d:=d) z
  have j := (d.profile.data.prepared z).physical
  have i := (initial_scale d z).1
  obtain ⟨m,g⟩ := k _ ⟨h,t⟩
  apply le_trans _ (ShapeBound.margin ((by positivity : 0 ≤ 14.4 * gasFraction v w Λ z).trans u)
    (ShapeBound.lower j i n) (ShapeBound.upper j i n) m g)
  linarith only [u]

include d

theorem stress_as_moment (e : Space) :
    let Y := J.state w Λ (S (w/Λ))
    Velocity.stress (calibrated x) Y e =
      (chargeUnit ε)⁻¹ • Velocity.moment (launch x (chargeUnit ε) Y) (streamRow (chargeUnit ε) e) := by
  intro Y
  obtain ⟨z,g⟩ := exists_current d
  have p := (current_active d.profile.data z g).1
  rw [Velocity.moment_eq d.profile.data (fun y => (initial_scale d y).1) (initial_symm d) e]
  funext y
  rw [Pi.smul_apply,inv_smul_smul₀ p]

theorem stress_smooth (e : Space) :
    ContDiff ℝ 1 (Velocity.stress (calibrated x) (J.state w Λ (S (w/Λ))) e) := by
  rw [stress_as_moment (d:=d) e]
  exact contDiff_const.smul (Velocity.moment_smooth (launch_test d.profile.data) (streamRow_cont ..))

end Release

end Wave
end Fast

end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
