/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeJointRestartDuration

/-! # The physical lifetime and the change of clock in every accumulated rate -/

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


open Gross
set_option synthInstance.maxSize 256


variable {K : Choice} {Q : Measure Run} {J : Measure State} {r : Arc}

variable {G : Kernel State Run} [IsMarkovKernel G] {μ : Measure Arc} {E : Set Visit}

variable {s v u₀ : ℝ} {T : Set Run} {h₀ : Run} {n m : ℕ}

variable {j k : I} {u₁ : Transition.Jet State} {X : ℝ → Book → ℝ}

variable {g : State → ℝ} {H : Measure Run}

namespace Dilated

variable {z₀ : Book} {μ₀ : Measure Book} {ℓ : ℝ}

def launch (κ : ℝ) (z : Book) : ℝ := κ * (z first).1
def endTime (κ : ℝ) (z : Book) : ℝ := κ * (z last).1

def exposure (κ : ℝ) (g : State → ℝ) (z : Book) (t : ℝ) :=
  ∫ u in Ioc (launch κ z) (min t (endTime κ z)), g (phaseAt κ z u)

def hazard (κ : ℝ) (a : State → ℝ) (x : State) := a (contract κ x)/κ

theorem population_ae (κ : ℝ) : ae (population κ μ₀) ≤ ae μ₀ :=
  (Measure.smul_absolutelyContinuous (c:=((κ^2).toNNReal : ℝ≥0∞))).ae_le

theorem projected_phase (d : Dynamics D y i h₀) (p : 0 < κ)
    (b : t ∈ Icc 0 (κ*10)) :
    phaseAt κ (project h₀) t = expand κ (phase h₀ (t/κ)) := by
  rw [phaseAt,d.project_travel (Dilute.clock_time p b)]

theorem projected_interval (d : Dynamics D y i h₀) (p : 0 < κ) :
    0 < launch κ (project h₀) ∧ launch κ (project h₀) < endTime κ (project h₀) ∧
      endTime κ (project h₀) ≤ κ*10 := by
  simp only [launch,endTime,d.project_first,d.project_last]
  exact ⟨mul_pos p d.interval.1,mul_lt_mul_of_pos_left d.interval.2.1 p,
    mul_le_mul_of_nonneg_left d.interval.2.2 p.le⟩

theorem clock_integral (p : 0 < κ) (f : ℝ → ℝ) (s v : ℝ) :
    (∫ t in Ioc (κ*s) (κ*v), f (t/κ)/κ) = ∫ t in Ioc s v, f t := by
  rcases le_total s v with l|l
  · rw [← intervalIntegral.integral_of_le (mul_le_mul_of_nonneg_left l p.le),
      intervalIntegral.integral_div,intervalIntegral.integral_comp_div f p.ne',
      mul_div_cancel_left₀ _ p.ne',mul_div_cancel_left₀ _ p.ne',
      intervalIntegral.integral_of_le l,smul_eq_mul,mul_div_cancel_left₀ _ p.ne']
  rw [Ioc_eq_empty_of_le l,Ioc_eq_empty_of_le (mul_le_mul_of_nonneg_left l p.le),
    setIntegral_empty,setIntegral_empty]

theorem projected_exposure (d : Dynamics D y i h₀) (p : 0 < κ)
    (g G : State → ℝ) (l : ∀ x, G (expand κ x) = g x/κ) (t : ℝ) :
    exposure κ G (project h₀) t = debit g h₀ (t/κ) := by
  rw [exposure,launch,endTime,d.project_first,d.project_last,debit,
    ← clock_integral p (fun v => g (phase h₀ v)) (birth h₀) (min (t/κ) (finish h₀)),
    mul_min_of_nonneg _ _ p.le,mul_div_cancel₀ _ p.ne']
  refine setIntegral_congr_fun measurableSet_Ioc ?_
  intro w e
  have b : w ∈ Icc 0 (κ*10) := ⟨(mul_pos p d.interval.1).le.trans e.1.le,
    e.2.trans ((min_le_right ..).trans (mul_le_mul_of_nonneg_left d.interval.2.2 p.le))⟩
  dsimp only
  rw [projected_phase d p b,l]

end Dilated
end Restart

end Kinetic.Joint
end Gross.Tree

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
