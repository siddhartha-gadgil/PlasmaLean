/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeJointRestartPhysicalRegion

/-! # Physical trajectory continuity, timestamp and velocity -/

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


def life (κ : ℝ) (z : Book) := Icc (launch κ z) (endTime κ z)
def positionAt (κ : ℝ) (z : Book) (t : ℝ) := (phaseAt κ z t).2.1
def speedAt (κ : ℝ) (i : Fin 4) (z : Book) (t : ℝ) := SI.speed i (phaseAt κ z t).2.2
def energyAt (κ : ℝ) (i : Fin 4) (z : Book) (t : ℝ) := SI.kinetic i (phaseAt κ z t).2.2
def powerAt (κ : ℝ) (i : Fin 4) (E : ℝ → Space → Space) (z : Book) (t : ℝ) :=
  SI.charge i * ⟪E t (positionAt κ z t),speedAt κ i z t⟫

theorem time_in_pulse (d : Dynamics D y i h₀) (p : 0 < κ)
    (e : t ∈ life κ (project h₀)) : t ∈ Duration κ :=
  ⟨(projected_interval d p).1.le.trans e.1,e.2.trans (projected_interval d p).2.2⟩

theorem time_in_life (d : Dynamics D y i h₀) (p : 0 < κ)
    (e : t ∈ life κ (project h₀)) : t/κ ∈ Icc (birth h₀) (finish h₀) := by
  rw [life,launch,endTime,d.project_first,d.project_last] at e
  exact ⟨(le_div_iff₀' p).mpr e.1,(div_le_iff₀' p).mpr e.2⟩

theorem continuous_phase (d : Dynamics D y i h₀) (p : 0 < κ) :
    ContinuousOn (phaseAt κ (project h₀)) (Duration κ) :=
  (((expand_cont κ).comp (d.full_continuous.comp (continuous_id.div_const κ))).continuousOn).congr
    fun _ e => projected_phase d p e

theorem active_stamp (d : Dynamics D y i h₀) (p : 0 < κ)
    (e : t ∈ life κ (project h₀)) :
    (phaseAt κ (project h₀) t).1 = t := by
  rw [projected_phase d p (time_in_pulse d p e),expand]
  exact (congrArg (κ * ·) (d.support _ (time_in_life d p e)).2).trans (mul_div_cancel₀ _ p.ne')

theorem continuous_speed (d : Dynamics D y i h₀) (p : 0 < κ) :
    ContinuousOn (speedAt κ i (project h₀)) (life κ (project h₀)) := by
  have h : MapsTo (fun t => t/κ) (life κ (project h₀)) (Icc (birth h₀) (finish h₀)) :=
    fun _ e => time_in_life d p e
  have m := d.velocity_continuous.comp (continuous_id.div_const κ).continuousOn h
  refine m.congr ?_
  intro t e
  rw [speedAt,projected_phase d p (time_in_pulse d p e)]
  rfl

theorem displacement (d : Dynamics D y i h₀) (p : 0 < κ)
    (e : s ∈ life κ (project h₀)) (f : v ∈ life κ (project h₀)) (b : s ≤ v) :
    positionAt κ (project h₀) v - positionAt κ (project h₀) s =
      ∫ t in Ioc s v, speedAt κ i (project h₀) t := by
  have m := div_le_div_of_nonneg_right b p.le
  have l := d.displacement.increment _ _ (time_in_life d p e).1 m (time_in_life d p f).2
  rw [positionAt,positionAt,projected_phase d p (time_in_pulse d p f),
    projected_phase d p (time_in_pulse d p e)]
  change κ • location h₀ (v/κ) - κ • location h₀ (s/κ) = _
  rw [← smul_sub,l,← intervalIntegral.integral_of_le m,
    ← intervalIntegral.integral_comp_div (velocity i h₀) p.ne',
    intervalIntegral.integral_of_le b]
  refine setIntegral_congr_fun measurableSet_Ioc ?_
  intro t h
  have z : t ∈ life κ (project h₀) := ⟨e.1.trans h.1.le,h.2.trans f.2⟩
  rw [speedAt,projected_phase d p (time_in_pulse d p z)]
  rfl

theorem physical_velocity (d : Dynamics D y i h₀) (p : 0 < κ)
    (e : t ∈ life κ (project h₀)) :
    HasDerivWithinAt (positionAt κ (project h₀)) (speedAt κ i (project h₀) t)
      (life κ (project h₀)) t :=
  velocity_derivative (projected_interval d p).2.1.le (continuous_speed d p)
    (fun _ h => displacement d p ⟨le_rfl,(projected_interval d p).2.1.le⟩ h h.1) e

end Dilated
end Restart

end Kinetic.Joint
end Gross.Tree

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
