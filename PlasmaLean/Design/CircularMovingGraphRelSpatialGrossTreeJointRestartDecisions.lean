/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeJointNeutralFlight

/-! # Prescribed restart marks and finite strictly forward lifetimes -/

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

abbrev Run := Join.Trail State Arc
abbrev Trial := Join.Trial State Arc
abbrev Choice := Kernel State (Arc × Bool)
variable {K : Choice} {Q : Measure Run} {J : Measure State} {r : Arc}

/-- Last excursion, either a true conversion or survival up to the observation time. -/
def stops (F : Measure Book) (a : State → ℝ) := acts F a + terminal F

def decisions (F : Measure Book) (a : State → ℝ) :=
  Join.marked (stops F a) (acts F (recycle a))

def lastPhase (F : Measure Book) (a : State → ℝ) := (stops F a).map state
def returned (F : Measure Book) (a : State → ℝ) := (acts F (recycle a)).map state

theorem Uniformized.last_phase (p : Uniformized D y i a F U) :
    lastPhase F a = weight (occupied D y i 0 10) a + sample D y i 10 := by
  rw [lastPhase,stops,Measure.map_add _ _ state_meas,p.events,p.survivors]

theorem Uniformized.project (p : Uniformized D y i a F U) : (decisions F a).fst = arcs F := by
  rw [decisions,Join.marked_fst,stops,add_right_comm,p.split]

theorem Uniformized.choices_finite (p : Uniformized D y i a F U) :
    IsFiniteMeasure (decisions F a) := by
  have := p.sde.finite
  constructor
  rw [← Measure.fst_univ,p.project]
  exact measure_lt_top _ _

theorem terminal_time (F : Measure Book) [IsFiniteMeasure F] :
    ∀ᵐ x ∂terminal F, x.2 = 10 := by
  apply ae_restrict_of_ae
  have k : ∀ᵐ t ∂survival 10 • Measure.dirac (10:ℝ), t = 10 := by simp [ae_iff]
  exact Measure.quasiMeasurePreserving_snd.ae k

theorem Uniformized.strict_forward (p : Uniformized D y i a F U) :
    ∀ᵐ x ∂arcs F, (start x).1 < (state x).1 := by
  have := p.sde.finite
  have j : ∀ᵐ x ∂arcs F, (start x).1 < x.2 := by
    have k := arcs_valid p.toCohort
    rw [p.split] at k ⊢
    refine ae_add_measure_iff.mpr ⟨ae_add_measure_iff.mpr ⟨?_,?_⟩,?_⟩
    · exact (acts_time p.toCohort p.rate p.bounds).mono fun _ h => h.2.1
    · exact (acts_time p.toCohort (recycle_meas p.rate) (recycled_bounds p.bounds)).mono
        fun _ h => h.2.1
    filter_upwards [(ae_add_measure_iff.mp k).2,terminal_time F] with x h e
    exact h.1.2.trans_eq e.symm
  filter_upwards [j,arcs_valid p.toCohort] with x l u
  exact l.trans_eq u.2.2.2.symm
end Restart

end Kinetic.Joint
end Gross.Tree

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
