/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastWaveJetRimCorrect

/-! # Uniform exposed-face sign after the tritium correction -/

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

open Onset.Exposure
namespace Spectral
open Discrepancy.Comparison
variable {X Y : ℝ → Species.Phase → ℝ} {T γ δ R : ℝ}
  {Z : ℝ → PhaseHilbert} {a : Spectrum}

namespace Strip
open Velocity LaunchStress Mollifier.Residual
open Spectrum (speedSq speedSq_nonneg speed_integrable quarter_speed trace_nonneg speed_trace
  base label label_formula multiplier finite)
variable {e : Space}
variable (d : Loaded b W S w Λ)
def corrected (a : Spectrum) (d : Loaded b W S w Λ)
    (s t : ℝ) (e : Space) : Space → Space :=
  Velocity.stress (calibrated x) (J.state w Λ (S (w/Λ))) e + correction a d s t e

theorem corrected_smooth (a : Spectrum) (h : 0 ≤ s) (t : ℝ) (e : Space) :
    ContDiff ℝ 1 (corrected a d s t e) :=
  (Release.stress_smooth (d:=d) e).add (correction_smooth a d h t e)

theorem correction_upper (n : ‖e‖ = 1) :
    ∃ C > (0:ℝ), ∀ a : Spectrum, ∀ s ≥ (0:ℝ), ∀ t z,
      ‖correction a d s t e z‖ ≤ C * gasFraction v w Λ z := by
  obtain ⟨C,p,k⟩ := Release.row_data_bound (d:=d) n
  refine ⟨0.000024*C,by positivity,fun a s j t z => ?_⟩
  refine (correction_bound a d j t n z).trans ?_
  unfold total
  obtain ⟨i,j,_⟩ := k z
  linarith only [(abs_le.mp i).2,(abs_le.mp j).2]

theorem normal_margin (n : ‖e‖ = 1) :
    let Y := J.state w Λ (S (w/Λ))
    ∃ C > (0:ℝ), ∃ δ > (0:ℝ), ∀ a : Spectrum, ∀ s ≥ (0:ℝ), ∀ t z,
      gasFraction v w Λ z ≤ δ →
      ‖pRow Y e z‖ ≤ C * gasFraction v w Λ z ∧
      ‖corrected a d s t e z‖ ≤ C * gasFraction v w Λ z ∧
      0.00025 * gasFraction v w Λ z ≤ ⟪corrected a d s t e z -
        ZB (calibrated x) (Y.scale z) • pRow Y e z,e⟫ := by
  intro Y
  obtain ⟨C,p,h⟩ := Release.row_norm_bound (d:=d) n
  obtain ⟨B,q,k⟩ := correction_upper d n
  obtain ⟨δ,w₀,l⟩ := ShapeBound.margins x v.sharp
  refine ⟨C+B,by positivity,δ,w₀,fun a s i t z m => ?_⟩
  obtain ⟨u,r⟩ := h z
  have y : 0 ≤ gasFraction v w Λ z :=
    (Mollifier.range d.width (expand Λ (outsideRegion v)) z).1
  have b := k a s i t z
  rw [corrected,Pi.add_apply,add_mul]
  refine ⟨u.trans (le_add_of_nonneg_right (mul_nonneg q.le y)),
    (norm_add_le ..).trans (add_le_add r b),?_⟩
  rcases y.eq_or_lt with y|y
  · rw [← y,mul_zero] at u r b ⊢
    rw [norm_le_zero_iff.mp u,norm_le_zero_iff.mp r,norm_le_zero_iff.mp b,smul_zero,
      add_zero,sub_self,inner_zero_left]
  rw [add_sub_right_comm,inner_add_left,response_projection _ _ n]
  have cmp := (abs_le.mp (abs_real_inner_le_norm (correction a d s t e z) e)).1
  rw [n,mul_one] at cmp
  have j := (d.profile.data.prepared z).physical
  have j' := (initial_scale d z).1
  obtain ⟨m₁,m₂⟩ := l _ ⟨y,m⟩
  have low := Release.launch_trace_lower (d:=d) z
  have p₁ := ShapeBound.margin ((by positivity : 0 ≤ 14.4 * gasFraction v w Λ z).trans low)
    (ShapeBound.lower j j' n) (ShapeBound.upper j j' n) m₁ m₂
  have c := correction_bound a d i t n z
  refine le_trans ?_ (add_le_add p₁ cmp)
  unfold total at c
  dsimp only at low c
  linarith only [low,y,c]

end Strip
end Spectral

end Release

end Wave
end Fast

end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
