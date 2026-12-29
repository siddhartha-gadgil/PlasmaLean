/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeJointRestartFunctional

/-! # Clock rings avoid any deterministic preterminal time -/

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

theorem no_exposure_atom (F : Measure Book) [IsFiniteMeasure F] (t : ℝ) :
    ∀ᵐ x ∂exposure F, x.2 ≠ t := by
  have k : ∀ᵐ u ∂labTime, u ≠ t := ae_restrict_of_ae (volume.ae_ne t)
  have l : ∀ᵐ u ∂labTime.withDensity survival, u ≠ t :=
    (withDensity_absolutelyContinuous _ _).ae_le k
  have := discounted_time
  apply ae_restrict_of_ae
  exact Measure.quasiMeasurePreserving_snd.ae l

theorem no_stop_atom (F : Measure Book) [IsFiniteMeasure F]
    (a : State → ℝ) (j : t < 10) : ∀ᵐ x ∂stops F a, x.2 ≠ t :=
  ae_add_measure_iff.mpr ⟨(withDensity_absolutelyContinuous _ _).ae_le (no_exposure_atom F t),
    (terminal_time F).mono fun _ k => (k.trans_gt j).ne'⟩

theorem Uniformized.no_atom (p : Uniformized D y i a F U) (j : t < 10) :
    ∀ᵐ x ∂arcs F, x.2 ≠ t := by
  have := p.sde.finite
  rw [p.split,add_right_comm]
  exact ae_add_measure_iff.mpr ⟨no_stop_atom F a j,
    (withDensity_absolutelyContinuous _ _).ae_le (no_exposure_atom F t)⟩

theorem Complete.no_atom (q : Complete D y i a J F U r Q) (j : t < 10) :
    ∀ᵐ h ∂Q, finish h ≠ t := by
  have := q.excursions.sde.finite
  have k := no_stop_atom F a j
  rw [← q.final_arc] at k
  filter_upwards [q.coherent,ae_of_ae_map (measurable_snd.comp (end_meas r)).aemeasurable k]
    with h c v
  exact fun e => v ((c.last_stamp r).trans e)

def inFlight (t : ℝ) := {h | t ∈ Icc (birth h) (finish h)}
def aliveAt (t : ℝ) := {h | t ∈ Ico (birth h) (finish h)}
def underway (t : ℝ) := {x : Arc | t ∈ Ico (start x).1 x.2}

theorem inFlight_meas (t : ℝ) : MeasurableSet (inFlight t) :=
  (measurableSet_le birth_meas measurable_const).inter (measurableSet_le measurable_const finish_meas)

theorem aliveAt_meas (t : ℝ) : MeasurableSet (aliveAt t) :=
  (measurableSet_le birth_meas measurable_const).inter (measurableSet_lt measurable_const finish_meas)

theorem underway_meas (t : ℝ) : MeasurableSet (underway t) :=
  (measurableSet_le start_meas.fst measurable_const).inter
    (measurableSet_lt measurable_const measurable_snd)

theorem Complete.alive (q : Complete D y i a J F U r Q) (j : t < 10) :
    inFlight t =ᵐ[Q] aliveAt t := by
  filter_upwards [q.no_atom j] with h e
  exact and_congr Iff.rfl (le_iff_lt_or_eq.trans (or_iff_left e.symm))

theorem Uniformized.underway (p : Uniformized D y i a F U) (j : t < 10) :
    running t =ᵐ[arcs F] Restart.underway t := by
  filter_upwards [p.no_atom j] with x e
  exact and_congr Iff.rfl (le_iff_lt_or_eq.trans (or_iff_left e.symm))
end Restart

end Kinetic.Joint
end Gross.Tree

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
