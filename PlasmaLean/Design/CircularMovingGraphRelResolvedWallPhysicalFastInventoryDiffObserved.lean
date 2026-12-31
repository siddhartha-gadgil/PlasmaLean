/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastInventoryDiffData

/-! # Physical occupation as a time integral of spatial readings -/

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


namespace Inventory
open scoped Pointwise
open WallDiffusion

variable {A D : Set Space} {i : Fin 4} {t K : ℝ}

def measured (r : Physical d L hi α K) (D : Set Space) (i : Fin 4) (t : ℝ) :=
  ((10:ℝ)^20 * SI.light^3) *
    ∫ z in window D, read i.castSucc.castSucc (diffusivity i) (r.cells t z)

theorem phase_eq (r : Physical d L hi α K) (D : Set Space) (i : Fin 4) (t : ℝ)
    (m : Integrable (fun u => Gross.Tree.Kinetic.plasma r.system i (t,u) *
      diffusivity i u.2) (Gross.Tree.phaseBox D r.system i)) :
    (∫ u, Gross.Tree.Kinetic.plasma r.system i (t,u) * diffusivity i u.2
      ∂Gross.Tree.phaseBox D r.system i) = measured r D i t := by
  have j : IsFiniteMeasure (PhaseMoment.cap (r.system.u i).R) :=
    isFiniteMeasure_restrict.mpr isBounded_ball.measure_lt_top.ne
  rw [Gross.Tree.phaseBox,integral_prod _ m]
  let F := fun z : Space => read i.castSucc.castSucc (diffusivity i) (r.cells t z)
  have a := Measure.setIntegral_comp_smul (volume : Measure Space) F D
    (inv_ne_zero light_pos.ne')
  rw [show Module.finrank ℝ Space = 3 by simp [Space],inv_pow,inv_inv,
    abs_of_pos (pow_pos light_pos 3), smul_eq_mul] at a
  rw [measured,mul_assoc]
  change _ = (10:ℝ)^20 * (SI.light^3 * ∫ z in window D, F z)
  rw [window,← a,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with z
  rw [PhaseMoment.cap,← integral_indicator measurableSet_ball]
  unfold F read
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [r.thermal.density i t z] with p h
  simp only [Gross.Tree.Kinetic.plasma,Gross.Tree.density,Cuts.part,Pi.one_apply,one_mul]
  rw [← mul_assoc, h]
  simp [Set.indicator]

theorem observed_integrable (r : Physical d L hi α K) (z : Cuts.Regular D) (i : Fin 4) :
    Integrable (fun u => diffusivity i u.2.2) (occupied D r.system i 0 10) := by
  have := occupied_finite z r.system i 0 10
  refine (integrable_const (L^3 * SI.light^2)).mono'
    ((diff_cont i).measurable.comp measurable_snd.snd).aestronglyMeasurable ?_
  filter_upwards [r.occupied_support z i] with u hu
  rw [Real.norm_of_nonneg (diffusivity_nonneg _ _)]
  exact (diffusivity_bound i _).trans
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hu 3) (sq_nonneg _))

/-- Fubini for the thermal occupation, with the SI density and spatial Jacobian. -/
theorem observed (r : Physical d L hi α K) (z : Cuts.Regular D) (i : Fin 4) :
    IntegrableOn (measured r D i) (Ioc (0:ℝ) 10) ∧
    (∫ u, diffusivity i u.2.2 ∂occupied D r.system i 0 10) =
      ∫ t in Ioc (0:ℝ) 10, measured r D i t := by
  have := phase_finite z r.system i
  obtain ⟨a,e⟩ := occupied_identity z r.system i 0 10 (fun u => diffusivity i u.2.2)
  have b := a.mp (observed_integrable r z i)
  unfold Gross.Tree.Kinetic.box at b
  have k := b.integral_prod_left
  have l := b.prod_right_ae
  refine ⟨k.congr ?_,e.trans ((integral_prod _ b).trans ?_)⟩
  · filter_upwards [l] with t h
    exact phase_eq r D i t h
  apply integral_congr_ae
  filter_upwards [l] with t h
  exact phase_eq r D i t h

end Inventory

end Fast
end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
