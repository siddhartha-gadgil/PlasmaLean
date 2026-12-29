/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeJointRestartRecord

/-! # An exponential clock with its pulse-end survivor atom -/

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

open Renewal

variable {D W : Set Space} {y z : SI.System W} {i : Fin 4} {P : Parameters} {b : Calibrated}
    {w : ℝ → Space → Mild.Cell} {κ M L : ℝ} {a : State → ℝ}
    {F : Measure Book} {U : Fin 3 → I → Enlarged → ℝ}


variable {A : PhaseMoment.Field Space} {α : Fin 6 → ℝ} {u : Mild.Cell}


namespace Restart

variable {a₁ a₂ : ℝ → ℝ} {h : Space → ℝ} {c : Cuts.Capped W}


open Stochastic

variable {t : ℝ} {B : Set Enlarged} {f : State → ℝ≥0∞}


def survival (r : ℝ) := ENNReal.ofReal (Real.exp (-(3*r)))

theorem survival_meas : Measurable survival := by unfold survival; fun_prop

theorem survival_pos (r : ℝ) : 0 < survival r :=
  ENNReal.ofReal_pos.mpr (Real.exp_pos _)

theorem survival_le (h : 0 ≤ t) : survival t ≤ 1 :=
  (ENNReal.ofReal_le_ofReal (Real.exp_le_one_iff.mpr (by linarith))).trans_eq ENNReal.ofReal_one

theorem survival_discount {x : State} (v : x.1 ∈ I) :
    survival x.1 = ENNReal.ofReal (discount x) := by
  rw [survival,discount,factor_eq v,Real.exp_neg]

def tickLaw := labTime.withDensity (fun r => survival r * 3)

/-- A rate-three exponential draw truncated at the terminal time.
The atom at ten represents survival and is not a collision. -/
def clock := tickLaw + survival 10 • Measure.dirac (10:ℝ)

theorem tick_tail (h : t ∈ I) : tickLaw (Ici t) + survival 10 = survival t := by
  let g := fun r : ℝ => Real.exp (-(3*r)) * 3
  have i : IntervalIntegrable g volume t 10 := (by unfold g; fun_prop : Continuous g).intervalIntegrable ..
  have e : ∀ r, HasDerivAt (fun t : ℝ => -Real.exp (-(3*t))) (g r) r := by
    intro r
    convert (((hasDerivAt_id' r).const_mul (3:ℝ)).neg.exp).neg using 1
    simp only [g,Pi.neg_apply]
    ring
  have l := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ => e r) i
  rw [intervalIntegral.integral_of_le h.2] at l
  have m : (volume.restrict (Ioc (0:ℝ) 10)).restrict (Ici t) =
      volume.restrict (Ioc t 10) := by
    rw [Measure.restrict_restrict measurableSet_Ici]
    apply Measure.restrict_congr_set
    filter_upwards [volume.ae_ne t] with r ne
    change (t ≤ r ∧ 0 < r ∧ r ≤ 10) ↔ t < r ∧ r ≤ 10
    exact ⟨fun j => ⟨lt_of_le_of_ne j.1 ne.symm,j.2.2⟩,
      fun j => ⟨j.1.le,h.1.trans_lt j.1,j.2⟩⟩
  have j : (fun r => survival r * 3) = fun r => ENNReal.ofReal (g r) := by
    funext r
    unfold g
    rw [survival,ENNReal.ofReal_mul (Real.exp_pos _).le]
    norm_num
  have a := (intervalIntegrable_iff_integrableOn_Ioc_of_le h.2).mp i
  rw [tickLaw,withDensity_apply _ measurableSet_Ici,labTime,m,j,
    ← ofReal_integral_eq_lintegral_ofReal a
      (ae_of_all _ fun r => mul_nonneg (Real.exp_pos _).le (by norm_num))]
  rw [survival,survival,← ENNReal.ofReal_add
    (integral_nonneg (fun _ => mul_nonneg (Real.exp_pos _).le (by norm_num))) (Real.exp_pos _).le,l]
  congr 1
  ring

theorem clock_tail (h : t ∈ I) : clock (Ici t) = survival t := by
  rw [clock,add_apply,smul_apply,smul_eq_mul,
    Measure.dirac_apply_of_mem (show (10:ℝ) ∈ Ici t from h.2),mul_one,tick_tail h]


instance : IsProbabilityMeasure clock := by
  constructor
  have l := tick_tail (show (0:ℝ) ∈ I by norm_num [I])
  have j : tickLaw univ = tickLaw (Ici 0) := by
    rw [tickLaw,withDensity_apply _ MeasurableSet.univ,withDensity_apply _ measurableSet_Ici,
      Measure.restrict_univ,labTime,Measure.restrict_restrict measurableSet_Ici,
      inter_eq_right.mpr (show Ioc (0:ℝ) 10 ⊆ Ici 0 from fun _ h => h.1.le)]
  rw [clock,add_apply,smul_apply,j,measure_univ,smul_eq_mul,mul_one,l]
  simp [survival]

instance : IsFiniteMeasure tickLaw :=
  isFiniteMeasure_of_le clock (Measure.le_add_right le_rfl)

end Restart

end Kinetic.Joint
end Gross.Tree

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
