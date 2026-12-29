/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeJointRestartBalance

/-! # Relativistic displacement and signed electric work on the whole joined life -/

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

open Timeline (Balance)

def location (h : Run) (t : ℝ) := (phase h t).2.1
def momentum (h : Run) (t : ℝ) := (phase h t).2.2
def velocity (i : Fin 4) (h : Run) (t : ℝ) := SI.speed i (momentum h t)
def kinetic (i : Fin 4) (h : Run) (t : ℝ) := SI.kinetic i (momentum h t)
def watts (y : SI.System W) (i : Fin 4) (h : Run) (t : ℝ) :=
  SI.charge i * ⟪y.E t (location h t),velocity i h t⟫

theorem Dynamics.velocity_continuous (d : Dynamics D y i h₀) :
    ContinuousOn (velocity i h₀) (Icc (birth h₀) (finish h₀)) := by
  refine d.paste (fun s v => ContinuousOn (velocity i h₀) (Icc s v)) ?_ ?_
  · intro n j
    have k := d.in_lifetime j
    refine ((d.visits n j).motion.continuous.mono (Icc_subset_Icc k.1 k.2)).congr ?_
    intro t w
    exact congrArg (fun z : State => SI.speed i z.2.2) (d.read j w)
  intro x y z i j b c
  rw [← Icc_union_Icc_eq_Icc i j]
  exact b.union_of_isClosed c isClosed_Icc isClosed_Icc

theorem Dynamics.displacement (d : Dynamics D y i h₀) :
    Balance (location h₀) (velocity i h₀) (birth h₀) (finish h₀) := by
  refine d.balance (fun z => z.2.1) (fun _ z => SI.speed i z.2.2) ?_
  intro n j
  have k := d.in_lifetime j
  have b := (d.visits n j).motion
  exact ⟨(b.continuous.mono (Icc_subset_Icc k.1 k.2)).integrableOn_Icc.mono_set
    Ioc_subset_Icc_self,fun _ _ s l v => b.displacement _ _ (k.1.trans s) l (v.trans k.2)⟩

theorem Dynamics.work (d : Dynamics D y i h₀) :
    Balance (kinetic i h₀) (watts y i h₀) (birth h₀) (finish h₀) := by
  refine d.balance (fun z => SI.kinetic i z.2.2)
    (fun t z => SI.charge i * ⟪y.E t z.2.1,SI.speed i z.2.2⟫) ?_
  intro n j
  have k := d.in_lifetime j
  have b := (d.visits n j).motion
  exact ⟨b.integrable.mono_set (Ioc_subset_Ioc k.1 k.2),
    fun _ _ s l v => b.work _ _ (k.1.trans s) l (v.trans k.2)⟩

theorem Dynamics.motion (d : Dynamics D y i h₀) (j : t ∈ Icc (birth h₀) (finish h₀)) :
    HasDerivWithinAt (location h₀) (velocity i h₀ t) (Icc (birth h₀) (finish h₀)) t :=
  velocity_derivative d.interval.2.1.le d.velocity_continuous
    (fun _ v => d.displacement.increment _ _ le_rfl v.1 v.2) j

theorem Dynamics.energy (d : Dynamics D y i h₀) :
    AbsolutelyContinuousOnInterval (kinetic i h₀) (birth h₀) (finish h₀) ∧
      ∀ᵐ t ∂volume.restrict (Ioc (birth h₀) (finish h₀)),
        HasDerivAt (kinetic i h₀) (watts y i h₀ t) t :=
  work_derivative d.interval.2.1.le d.work.integrable
    (fun _ v => d.work.increment _ _ le_rfl v.1 v.2)
end Restart

end Kinetic.Joint
end Gross.Tree

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
