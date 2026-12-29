/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelDiagnosticBandGaussian

/-! # Explicit standard normal probabilities for a helium detector -/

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
open MaxwellGroup Column

open scoped ContDiff ENNReal
namespace Dilute

open Rel.Transfer Rel.Kernel.Local Rel.Kernel.Local.Reaction
open PlasmaLean.Circular.Construction.Flow.Persist.Burn
open Real

namespace Diagnostic

open ReactionLaw PlasmaLean.Contract

namespace BandPass


open ProbabilityTheory

theorem normal_two_four :
    normal 2 / 2 < 0.05 ∧ normal 4 / 4 < 0.00004 := by
  have s : 2.4 < Real.sqrt (2*Real.pi) :=
    (Real.lt_sqrt (by norm_num)).mpr (by linarith [Real.pi_gt_three])
  have g := Real.sum_le_exp_of_nonneg (by norm_num : (0:ℝ) ≤ 2) 8
  norm_num [Finset.sum_range_succ,Nat.factorial] at g
  have j : 7.3 < Real.exp 2 := by linarith only [g]
  have l : 7.3^4 < Real.exp 8 := by
    rw [show (8:ℝ) = (4:ℕ)*2 by norm_num,Real.exp_natCast_mul]
    exact pow_lt_pow_left₀ j (by norm_num) (by norm_num)
  rw [normal_apply,normal_apply,show (-(2:ℝ)^2/2) = -2 by norm_num,
    show (-(4:ℝ)^2/2) = -8 by norm_num,Real.exp_neg,Real.exp_neg]
  constructor
  · have h := mul_lt_mul_of_pos_left j (lt_trans (by norm_num : (0:ℝ) < 2.4) s)
    field_simp
    linarith only [h,s]
  have h := mul_lt_mul_of_pos_left l (lt_trans (by norm_num : (0:ℝ) < 2.4) s)
  field_simp
  linarith only [h,s]

theorem center_mass : 0.9 < ∫ x in Ioc (-2:ℝ) 2, normal x := by
  have a := integral_add_compl (measurableSet_Iic (a:=(2:ℝ))) normal_int
  have b := setIntegral_union (μ:=volume)
    (show Disjoint (Iic (-2:ℝ)) (Ioc (-2) 2) from
      disjoint_left.mpr fun x h j => not_lt_of_ge h j.1)
    measurableSet_Ioc normal_int.integrableOn normal_int.integrableOn
  rw [Iic_union_Ioc_eq_Iic (by norm_num : (-2:ℝ) ≤ 2)] at b
  rw [compl_Iic,b,show (∫ x, normal x) = 1 from integral_gaussianPDFReal_eq_one 0 one_ne_zero] at a
  linarith only [a,left_tail (by norm_num : (0:ℝ) < 2),
    right_tail (by norm_num : (0:ℝ) < 2),normal_two_four.1]

end BandPass

end Diagnostic

end Dilute
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
