/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeJointTimelinePhysical

/-! # Removing a bounded death term by an exponential integrating factor -/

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


/-- A factor bounded on the extended laboratory domain. Only the
time interval [0,10] enters the weak equation. -/
def factor (t : ℝ) := Real.exp (3 * min t 10)

theorem factor_pos (t : ℝ) : 0 < factor t := Real.exp_pos _

theorem factor_bound (t : ℝ) : factor t ≤ Real.exp 30 := by
  apply Real.exp_le_exp.mpr
  linarith [min_le_right t 10]

theorem factor_meas : Measurable factor := by unfold factor; fun_prop

theorem factor_eq {t : ℝ} (h : t ∈ I) : factor t = Real.exp (3*t) := by
  rw [factor,min_eq_left h.2]

/-- Multiplying a weak scalar balance by the integrating factor
creates a source term three times the transformed density. -/
theorem integrate_factor (j : IntervalIntegrable a₂ volume 0 10)
    (e : ∀ t ∈ I, a₁ t - a₁ 0 = ∫ r in (0:ℝ)..t, a₂ r)
    {s t : ℝ} (p : s ∈ I) (q : t ∈ I) :
    factor t * a₁ t - factor s * a₁ s =
      ∫ r in s..t, factor r * (a₂ r + 3 * a₁ r) := by
  have o : (0:ℝ) ≤ 10 := by norm_num
  have k := work_derivative o
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le o).mp j)
    (f:=a₁) (fun r v => by rw [e r v,intervalIntegral.integral_of_le v.1])
  let f := fun r : ℝ => Real.exp (3*r)
  have d : ContDiffOn ℝ 1 f [[(0:ℝ),10]] := by unfold f; fun_prop
  have m : [[s,t]] ⊆ [[(0:ℝ),10]] := by
    rw [uIcc_of_le o]
    exact uIcc_subset_Icc p q
  have b := ((d.absolutelyContinuousOnInterval.mul k.1).mono m).integral_deriv_eq_sub
  rw [factor_eq p,factor_eq q]
  refine b.symm.trans (intervalIntegral.integral_congr_ae ?_)
  have h : Set.uIoc s t ⊆ Ioc (0:ℝ) 10 :=
    Ioc_subset_Ioc (le_min p.1 q.1) (max_le p.2 q.2)
  filter_upwards [(ae_restrict_iff' measurableSet_Ioc).mp k.2] with r g r₀
  have z := h r₀
  have l : HasDerivAt f (3 * f r) r := by
    simpa [f,mul_comm] using ((hasDerivAt_id' r).const_mul (3:ℝ)).exp
  rw [(l.mul (g z)).deriv,factor_eq (show r ∈ I from Ioc_subset_Icc_self z)]
  unfold f
  ring

end Restart

end Kinetic.Joint
end Gross.Tree

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
