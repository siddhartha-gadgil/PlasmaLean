/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastOccupyKinetic
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastInventoryDiffObserved

/-! # Physical phase-space mass in measurable cells at a fixed time -/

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

namespace Occupy
open scoped Pointwise
open WallDiffusion

variable {A B D U : Set Space} {i : Fin 4} {t K : ℝ} {n : Space}

theorem window_meas (u : MeasurableSet A) : MeasurableSet (Inventory.window A) := by
  have w : Inventory.window A = (fun z : Space => SI.light • z) ⁻¹' A := by
    ext z
    constructor
    · rintro ⟨p,hp,rfl⟩
      exact show SI.light • SI.light⁻¹ • p ∈ A from by rw [smul_inv_smul₀ light_pos.ne']; exact hp
    intro e
    exact ⟨SI.light • z,e,inv_smul_smul₀ light_pos.ne' _⟩
  rw [w]
  exact u.preimage (by fun_prop)

theorem window_volume (A : Set Space) :
    volume.real A = SI.light^3 * volume.real (Inventory.window A) := by
  have a := Measure.setIntegral_comp_smul (volume : Measure Space) (fun _ => (1:ℝ)) A
    (inv_ne_zero light_pos.ne')
  rw [show Module.finrank ℝ Space = 3 by simp [Space],inv_pow,inv_inv,
    abs_of_pos (pow_pos light_pos 3),smul_eq_mul,
    setIntegral_const,setIntegral_const,smul_eq_mul,smul_eq_mul,mul_one,mul_one] at a
  exact a

def normalized (r : Physical d L hi α K) (i : Fin 4) (A B : Set Space) (t : ℝ) : ℝ :=
  ((10:ℝ)^20 * SI.light^3) *
    ∫ z in Inventory.window A, ∫ p in B, r.cells t z (i.castSucc.castSucc,p)

/-- The thermal trace identity removes the momentum cap from the reading, including
when the chosen momentum band extends beyond that cap. -/
theorem phase (r : Physical d L hi α K) (i : Fin 4) (t : ℝ)
    (ha : MeasurableSet A) (hb : MeasurableSet B) (ad : A ⊆ D)
    (m : IntegrableOn (fun u => Gross.Tree.Kinetic.plasma r.system i (t,u))
        (A ×ˢ B) (Gross.Tree.phaseBox D r.system i)) :
    (∫ u in A ×ˢ B, Gross.Tree.Kinetic.plasma r.system i (t,u)
      ∂Gross.Tree.phaseBox D r.system i) = normalized r i A B t := by
  have : IsFiniteMeasure (PhaseMoment.cap (r.system.u i).R) :=
    isFiniteMeasure_restrict.mpr isBounded_ball.measure_lt_top.ne
  unfold IntegrableOn at m
  rw [Gross.Tree.phaseBox,← Measure.prod_restrict,Measure.restrict_restrict ha,
    inter_eq_left.mpr ad] at m ⊢
  rw [integral_prod _ m]
  let G := fun z : Space => ∫ p in B, r.cells t z (i.castSucc.castSucc,p)
  have j := Measure.setIntegral_comp_smul (volume : Measure Space) G A
    (inv_ne_zero light_pos.ne')
  rw [show Module.finrank ℝ Space = 3 by simp [Space],inv_pow,inv_inv,
    abs_of_pos (pow_pos light_pos 3),smul_eq_mul] at j
  rw [normalized,mul_assoc]
  change _ = (10:ℝ)^20 * (SI.light^3 * ∫ z in Inventory.window A, G z)
  rw [Inventory.window,← j,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with z
  rw [PhaseMoment.cap,Measure.restrict_comm hb,← integral_indicator measurableSet_ball]
  unfold G
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [ae_restrict_of_ae (r.thermal.density i t z)] with p h
  simp only [Gross.Tree.Kinetic.plasma,Gross.Tree.density,Cuts.part,Pi.one_apply,one_mul]
  exact h.symm

end Occupy

end Fast

end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
