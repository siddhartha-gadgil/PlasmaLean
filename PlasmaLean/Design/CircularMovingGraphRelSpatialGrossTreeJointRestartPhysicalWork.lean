/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeJointRestartPhysicalFlight

/-! # Mechanical energy and electrical work in physical time -/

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

variable {ξ : ℝ → ℝ} {φ ψ : Space → ℝ}


theorem power_scale (d : Dynamics D y i h₀) (p : 0 < κ) (e : t ∈ life κ (project h₀)) :
    powerAt κ i (Dilute.field κ y.E) (project h₀) t = watts y i h₀ (t/κ)/κ := by
  simp only [powerAt,positionAt,speedAt,projected_phase d p (time_in_pulse d p e),
    expand,Dilute.field,Dilute.back,inv_smul_smul₀ p.ne',watts,location,velocity,
    momentum,real_inner_smul_left]
  ring

theorem power_integrable (d : Dynamics D y i h₀) (p : 0 < κ) :
    IntegrableOn (powerAt κ i (Dilute.field κ y.E) (project h₀))
      (Ioc (launch κ (project h₀)) (endTime κ (project h₀))) := by
  have v := (intervalIntegrable_iff_integrableOn_Ioc_of_le d.interval.2.1.le).mpr
    d.work.integrable
  have h : IntervalIntegrable (fun t => watts y i h₀ (t/κ)/κ) volume
      (launch κ (project h₀)) (endTime κ (project h₀)) := by
    have m := (v.comp_mul_right (c:=κ⁻¹)).div_const κ
    rw [div_inv_eq_mul,div_inv_eq_mul,mul_comm (birth h₀),mul_comm (finish h₀)] at m
    simp only [launch,endTime,d.project_first,d.project_last,div_eq_mul_inv]
    simp only [div_eq_mul_inv] at m
    exact m
  refine ((intervalIntegrable_iff_integrableOn_Ioc_of_le
    (projected_interval d p).2.1.le).mp h).congr_fun ?_ measurableSet_Ioc
  intro t e
  exact (power_scale d p ⟨e.1.le,e.2⟩).symm

theorem energy_balance (d : Dynamics D y i h₀) (p : 0 < κ) :
    Timeline.Balance (energyAt κ i (project h₀))
      (powerAt κ i (Dilute.field κ y.E) (project h₀))
      (launch κ (project h₀)) (endTime κ (project h₀)) := by
  refine ⟨power_integrable d p,?_⟩
  intro s v e b f
  have j : s ∈ life κ (project h₀) := ⟨e,b.trans f⟩
  have k : v ∈ life κ (project h₀) := ⟨e.trans b,f⟩
  have m := div_le_div_of_nonneg_right b p.le
  have l := d.work.increment _ _ (time_in_life d p j).1 m (time_in_life d p k).2
  rw [energyAt,energyAt,projected_phase d p (time_in_pulse d p k),
    projected_phase d p (time_in_pulse d p j)]
  change kinetic i h₀ (v/κ) - kinetic i h₀ (s/κ) = _
  rw [l,← clock_integral p (watts y i h₀) (s/κ) (v/κ),mul_div_cancel₀ _ p.ne',
    mul_div_cancel₀ _ p.ne']
  refine setIntegral_congr_fun measurableSet_Ioc ?_
  intro t a
  exact (power_scale d p ⟨e.trans a.1.le,a.2.trans f⟩).symm

end Dilated
end Restart

end Kinetic.Joint
end Gross.Tree

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
