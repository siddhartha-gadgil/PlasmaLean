/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialStabilitySupLocal

/-! # An integrating-factor barrier on each terminal observation ball -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric

open Bath.Burn Bath.Burn.Rel Rel.Mild CoilControl
open Fields MeasureTheory Set Filter Topology Metric MaxwellGroup Flight Flight.Species RelJump
open Average (Spacetime)
open Rel.Kernel.Local.Reaction (Parameters)
open Rel.Transfer (Sensors)
open scoped NNReal ENNReal RealInnerProductSpace ContDiff
open Pulse.Discrepancy.Exterior Pulse.Exterior RelBackground Column
open Pulse.Discrepancy Pulse.Transport Column.Sheet Planar
open PlanarCap Rel.Kernel.Local.Reaction
open Pulse.Discrepancy.Comparison Column.Change
open Pulse.Discrepancy.Rays

open Pulse SheetRun
namespace Stability

namespace Supremum

open Rel.Kernel Rel.Kernel.Local
variable {P : Parameters} {u v : Cell} {δ L C : ℝ}


variable {D : Set Space} {U G : ℝ → Total} {a l B T : ℝ}

private theorem weighted (t : ℝ) (h : HasDerivAt U (G t - a • U t) t) :
    HasDerivAt (fun s => Real.exp (a*s) • U s) (Real.exp (a*t) • G t) t := by
  have y := (((hasDerivAt_id' t).const_mul a).exp).smul h
  convert y using 1
  simp only [smul_sub,mul_one,mul_smul]
  abel

private theorem scalar_slope (a l B t : ℝ) :
    HasDerivAt (fun s => B*Real.exp ((a+l)*s)) (Real.exp (a*t)*((a+l)*(B*Real.exp (l*t)))) t := by
  convert (((hasDerivAt_id' t).const_mul (a+l)).exp).const_mul B using 1
  rw [add_mul a l t,Real.exp_add]
  ring

/-- A bound on the source including the linear loss shift yields
a local supremum bound at the prescribed end time. Only continuity
in cell-integrated phase norm is required. -/
theorem comparison (p : 0 ≤ T) (c : Continuous U) (m : Continuous G)
    (d : ∀ t ∈ Ioo (0:ℝ) T, HasDerivAt U (G t - a • U t) t)
    (j : LocalBound D B (U 0))
    (h : ∀ t ∈ Ioo (0:ℝ) T, LocalBound D ((a+l)*(B*Real.exp (l*t))) (G t)) :
    LocalBound D (B*Real.exp (l*T)) (U T) := by
  let Y := fun t => Real.exp (a*t) • U t
  let R := fun t => B*Real.exp ((a+l)*t)
  let S := fun t => Real.exp (a*t) • G t
  let A := fun t => Real.exp (a*t)*((a+l)*(B*Real.exp (l*t)))
  have cs : Continuous S := by unfold S; fun_prop
  have ca : Continuous A := by unfold A; fun_prop
  have a₁ : (∫ t in Ioc (0:ℝ) T, S t) = Y T-Y 0 := by
    rw [← intervalIntegral.integral_of_le p]
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le p
      (by unfold Y; fun_prop) (fun t ht => weighted t (d t ht)) (cs.intervalIntegrable _ _)
  have a₂ : (∫ t in Ioc (0:ℝ) T, A t) = R T-R 0 := by
    rw [← intervalIntegral.integral_of_le p]
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le p
      (by unfold R; fun_prop) (fun t _ => scalar_slope a l B t) (ca.intervalIntegrable _ _)
  have w : ∀ᵐ t ∂volume.restrict (Ioc (0:ℝ) T), LocalBound D (A t) (S t) := by
    rw [← restrict_Ioo_eq_restrict_Ioc]
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    exact (h _ ht).smul (Real.exp_pos _).le
  have r := integral_bound (cs.continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
    (ca.continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self) w
  rw [a₁,a₂] at r
  have k := r.add (show LocalBound D (R 0) (Y 0) by simpa [R,Y] using j)
  rw [sub_add_cancel,sub_add_cancel] at k
  filter_upwards [k,Lp.coeFn_smul (Real.exp (a*T)) (U T)] with y g i hy
  have b := g hy
  unfold Y R at b
  rw [i,Pi.smul_apply,smul_eq_mul,abs_mul,abs_of_pos (Real.exp_pos _),add_mul,Real.exp_add] at b
  apply le_of_mul_le_mul_left _ (Real.exp_pos (a*T))
  linarith only [b]

end Supremum

end Stability

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
