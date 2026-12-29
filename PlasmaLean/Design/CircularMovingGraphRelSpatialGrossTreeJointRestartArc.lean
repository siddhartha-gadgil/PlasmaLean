/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeJointRestartClock

/-! # Censoring each auxiliary path by the exponential clock -/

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


abbrev Arc := Enlarged × ℝ

def origin (z : Enlarged) := (initialPhase z).1

theorem origin_meas : Measurable origin := initialPhase_meas.fst

def startedAt (t : ℝ) := {z | origin z ≤ t}

theorem startedAt_meas (t : ℝ) : MeasurableSet (startedAt t) :=
  measurableSet_le origin_meas measurable_const

def forward := {x : Arc | origin x.1 ≤ x.2}

theorem forward_meas : MeasurableSet forward :=
  measurableSet_le (origin_meas.comp measurable_fst) measurable_snd

def running (t : ℝ) := {x : Arc | origin x.1 ≤ t ∧ t ≤ x.2}

theorem running_meas (t : ℝ) : MeasurableSet (running t) :=
  (measurableSet_le (origin_meas.comp measurable_fst) measurable_const).inter
    (measurableSet_le measurable_const measurable_snd)

def state (x : Arc) := travel x.1.1 x.2

theorem state_meas : Measurable state :=
  recovered_meas.comp (measurable_fst.fst.prodMk measurable_snd)

/-- The original exponentially tilted law is paired with a clock
whose origin is zero. Discarding clocks prior to the launch is what
gives the required discount at the time of entry. -/
def arcs (F : Measure Book) := ((enlargedLaw F).prod clock).restrict forward

instance [IsFiniteMeasure F] : IsFiniteMeasure (arcs F) := by unfold arcs; infer_instance

theorem arcs_parent (h : Cohort D y i a F U) : (arcs F).map Prod.fst = paths F := by
  ext B m
  rw [Measure.map_apply measurable_fst m,arcs,Measure.restrict_apply (measurable_fst m),
    Measure.prod_apply ((measurable_fst m).inter forward_meas),
    paths,withDensity_apply _ m,← lintegral_indicator m]
  apply lintegral_congr_ae
  filter_upwards [h.starts] with z e
  by_cases j : z ∈ B
  · have l : origin z ∈ I := ⟨e.1.le,e.2.le⟩
    have b : Prod.mk z ⁻¹' (Prod.fst ⁻¹' B ∩ forward) = Ici (origin z) := by
      ext t
      exact and_iff_right j
    rw [b,clock_tail l,indicator_of_mem j]
    exact survival_discount l
  simp [preimage,j]

theorem running_map (F : Measure Book) (h : t ∈ I) :
    ((arcs F).restrict (running t)).map Prod.fst =
      survival t • (enlargedLaw F).restrict (startedAt t) := by
  ext B m
  have r : running t ⊆ forward := fun z e => e.1.trans e.2
  rw [arcs,Measure.restrict_restrict (running_meas t),inter_eq_left.mpr r,
    Measure.map_apply measurable_fst m,Measure.restrict_apply (measurable_fst m),
    show Prod.fst ⁻¹' B ∩ running t = (B ∩ startedAt t) ×ˢ Ici t from by
      ext z; exact and_assoc.symm,
    Measure.prod_prod,clock_tail h,smul_apply,Measure.restrict_apply m,smul_eq_mul,mul_comm]

end Restart

end Kinetic.Joint
end Gross.Tree

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
