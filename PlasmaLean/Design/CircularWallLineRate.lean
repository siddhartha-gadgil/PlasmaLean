/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularWallPhysicalCoercivity

/-! # First variation of an integral with moving endpoint -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow

open Set Fields Real
open PolynomialField Vacuum Design.RationalStellarator Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist

open MeasureTheory

open Filter

open Topology Metric

theorem line_rate {δ : ℝ} (pd : 0 < δ) {f h : ℝ → ℝ}
    (cf : ContinuousOn f (Icc (-δ) δ)) (hz : h 0 = 0) (dh : DifferentiableAt ℝ h 0) :
    Tendsto (fun s => (∫ r in (0:ℝ)..h s, f r) / s) (𝓝[≠] 0) (𝓝 (f 0 * deriv h 0)) := by
  have c := cf.mono (Ioo_subset_Icc_self (a := -δ) (b := δ))
  have m : (0:ℝ) ∈ Ioo (-δ) δ := ⟨neg_neg_of_pos pd,pd⟩
  have ft : HasDerivAt (fun t => ∫ r in (0:ℝ)..t, f r) (f 0) (h 0) := by
    rw [hz]
    exact intervalIntegral.integral_hasDerivAt_right
      (cf.mono (uIcc_subset_Icc (Ioo_subset_Icc_self m) (Ioo_subset_Icc_self m))).intervalIntegrable
      (c.stronglyMeasurableAtFilter isOpen_Ioo 0 m) (c.continuousAt (isOpen_Ioo.mem_nhds m))
  simpa only [Function.comp_apply,zero_add,hz,intervalIntegral.integral_same,sub_zero,
    smul_eq_mul,div_eq_mul_inv,mul_comm] using (ft.comp 0 dh.hasDerivAt).tendsto_slope_zero

end Persist

end PlasmaLean.Circular.Construction.Flow
