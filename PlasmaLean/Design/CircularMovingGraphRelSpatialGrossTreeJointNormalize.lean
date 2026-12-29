/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeJointZeroField

/-! # Normalized neutron observer for arbitrary nonnegative angular rate -/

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
open Rel.Kernel hiding left right
open Vacuum Bath.Burn.Retain MeteredRun
open scoped NNReal RealInnerProductSpace
open scoped ContDiff ENNReal

namespace Gross.Tree
open scoped Interval
open Gross.Clock Gross.Cone Gross.Current Gross.Action Gross.Marks Gross.Windows Gross.Join Gross.Splice
open Cuts.PhaseMoment

namespace Kinetic.Joint
open ProbabilityTheory
open scoped ProbabilityTheory
open Rel.Kernel.Local Rel.Transfer
open Rel.Kernel.Local.Reaction (Outlet takeD takeT outlet_D outlet_T draws)
open PlasmaLean.Circular.Construction.Flow.Persist.Burn
open Planar.Kinetic

open MaxwellGroup (forced)
open Rel.Average (V Spacetime)

variable {a R : ℝ} {W : Set Space} {i : Fin 4}


variable {u : Cuts.Capped W} {κ : ℝ} {b : Calibrated} {P : Parameters}
    {w : ℝ → Space → Mild.Cell}


theorem neutronRate_nonneg (p : 0 ≤ κ) : 0 ≤ neutronRate κ :=
  mul_nonneg p (pow_nonneg ratio_pos.le _)

def neutronSlot (e : Daughter u b P w 5 0 κ) (p : 0 ≤ κ) : Cuts.Capped W where
  R := ratio*u.R
  pos := mul_pos ratio_pos u.pos
  M := (ratio^3)⁻¹ * u.M
  nonneg := mul_nonneg (inv_nonneg.mpr (pow_nonneg ratio_pos.le _)) u.nonneg
  f := dilated ratio u.f
  S := dilated ratio u.S
  A := 0
  V := SI.speed 3
  Ω := spin (neutronRate κ)
  velocity := SI.speed_smooth 3
  density := (u.density.comp (measurable_fst.prodMk
    (measurable_snd.const_smul ratio⁻¹))).const_smul ((ratio^3)⁻¹)
  source := (u.source.comp (measurable_fst.prodMk
    (measurable_snd.const_smul ratio⁻¹))).const_smul ((ratio^3)⁻¹)
  acceleration := measurable_const
  bd := by
    intro t x
    filter_upwards [scale_bd ratio_pos u t x] with v h
    refine ⟨h.1,h.2,?_⟩
    simp only [Pi.zero_apply,norm_zero]
    exact mul_nonneg (inv_nonneg.mpr (pow_nonneg ratio_pos.le _)) u.nonneg
  angular := angular_bound (SheetRun.cube_rates (α := fun _ => neutronRate κ)
    (fun _ => neutronRate_nonneg p) rfl (ratio*u.R)).2.2 5
  law := neutron_law e

/-- Raw, unnormalized phase densities are retained in u. The SI
observer z carries the same measure in coordinates q = ratio • p. -/
structure NeutronObserver (z : SI.System W) (u : Cuts.Capped W) (κ : ℝ) : Prop where
  electric : z.E = 0
  magnetic : z.B = 0
  rate : z.ν 3 = fun r => neutronRate κ / r^3
  radius : (z.u 3).R = ratio*u.R
  phase : (z.u 3).f = dilated ratio u.f
  source : (z.u 3).S = dilated ratio u.S

theorem neutron_observer (e : Daughter u b P w 5 0 κ) (p : 0 ≤ κ) :
    ∃ z : SI.System W, NeutronObserver z u κ ∧ Clear (z.u 3) w := by
  obtain ⟨z,j,b,a,k⟩ := install (fieldFree W) (neutronSlot e p) 3 (neutronRate κ)
    rfl rfl (fun _ _ => rfl)
  refine ⟨z,⟨j,b,k,?_,?_,?_⟩,?_⟩
  · rw [a]; rfl
  · rw [a]; rfl
  · rw [a]; rfl
  rw [a]
  exact scale_clear ratio_pos e.clear

end Kinetic.Joint
end Gross.Tree

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
