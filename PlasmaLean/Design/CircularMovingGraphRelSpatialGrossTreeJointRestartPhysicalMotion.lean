/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeJointRestartPhysicalWork

/-! # Almost-sure physical paths of the diluted population -/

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


structure Motion (κ : ℝ) (D : Set Space) (i : Fin 4) (R : ℝ)
    (E : ℝ → Space → Space) (z : Book) : Prop where
  clock : 0 < launch κ z ∧ launch κ z < endTime κ z ∧ endTime κ z ≤ κ*10
  continuous : ContinuousOn (phaseAt κ z) (Duration κ)
  support : ∀ t ∈ Duration κ, (phaseAt κ z t).2 ∈
    Dilute.region κ (closure D) ×ˢ closedBall 0 R
  timestamp : ∀ t ∈ life κ z, (phaseAt κ z t).1 = t
  velocity : ∀ t ∈ life κ z,
    HasDerivWithinAt (positionAt κ z) (speedAt κ i z t) (life κ z) t
  work : Timeline.Balance (energyAt κ i z) (powerAt κ i E z) (launch κ z) (endTime κ z)

theorem Motion.energy {R : ℝ} {E : ℝ → Space → Space}
    (v : Motion κ D i R E z₀) :
    AbsolutelyContinuousOnInterval (energyAt κ i z₀) (launch κ z₀) (endTime κ z₀) ∧
      ∀ᵐ t ∂volume.restrict (Ioc (launch κ z₀) (endTime κ z₀)),
        HasDerivAt (energyAt κ i z₀) (powerAt κ i E z₀ t) t :=
  work_derivative v.clock.2.1.le v.work.integrable
    (fun _ e => v.work.increment _ _ le_rfl e.1 e.2)

theorem motion (q : Complete D y i a J F U r Q) (p : 0 < κ) :
    ∀ᵐ z ∂law κ Q, Motion κ D i (y.u i).R (Dilute.field κ y.E) z := by
  filter_upwards [population_ae κ q.projected] with z v
  obtain ⟨h,rfl,d⟩ := v
  refine ⟨projected_interval d p,continuous_phase d p,?_,fun _ => active_stamp d p,
    fun _ => physical_velocity d p,energy_balance d p⟩
  intro t b
  rw [projected_phase d p b]
  have l := (d.all_phases (t/κ)).1.2
  refine ⟨?_,l.2⟩
  change κ⁻¹ • κ • (phase h (t/κ)).2.1 ∈ closure D
  rw [inv_smul_smul₀ p.ne']
  exact l.1

end Dilated
end Restart

end Kinetic.Joint
end Gross.Tree

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
