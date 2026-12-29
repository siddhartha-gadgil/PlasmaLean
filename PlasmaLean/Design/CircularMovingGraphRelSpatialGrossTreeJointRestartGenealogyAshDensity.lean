/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeJointRestartGenealogyAshClock

/-! # All-time thermal marginals from the single genealogy -/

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
set_option synthInstance.maxSize 512


variable {K : Choice} {Q : Measure Run} {J : Measure State} {r : Arc}

variable {G : Kernel State Run} [IsMarkovKernel G] {μ : Measure Arc} {E : Set Visit}

variable {s v u₀ : ℝ} {T : Set Run} {h₀ : Run} {n m : ℕ}

variable {j k : I} {u₁ : Transition.Jet State} {X : ℝ → Book → ℝ}

variable {g : State → ℝ} {H : Measure Run}

namespace Genealogy

variable {Y : Type} [mY : MeasurableSpace Y] {G₀ : Kernel State Y} [IsMarkovKernel G₀]
    {μ₀ : Measure Book} {M₀ : I → Book → ℝ} {g₀ : Book × Y → ℝ}


variable {σ : FourTracks D y b P w α}


variable {s₀ : Parents σ Q}

namespace Descendants

variable (l : Descendants s₀)


open Dilated

variable {p : 0 < κ} {j₁ j₂ : Duration κ} {B₀ : Set Chain} {f₁ : Duration κ → Family → ℝ}

variable {Y₁ : I → Book → ℝ}

theorem thermal_snapshot (p : 0 < κ) (h : t ∈ Duration κ) :
    ((Dilated.population κ l.law).restrict (living κ t)).map
      (fun z => phaseAt κ z t) = liveSample κ D y 3 t := by
  have e : living κ t = {z : Book | t/κ ∈ Icc (z first).1 (z last).1} := by
    ext z
    exact and_congr (le_div_iff₀' p).symm (div_le_iff₀' p).symm
  have m : Measurable (fun z => travel z (t/κ)) := recovered_meas.comp measurable_prodMk_right
  rw [e,Dilated.population,Measure.restrict_smul,← scaled_sample p]
  exact (scaled_map κ m _).trans (congrArg _ (l.thermal.toProcess.active _ (Dilute.clock_time p h)))

theorem ash_density (q : Begun σ F U r Q) (d : Regular D) (p : 0 < κ) (h : t ∈ Duration κ) :
    ((l.physical κ).restrict (present κ t)).map (fun z => phaseAt κ (ash z) t) =
      liveSample κ D y 3 t := by
  rw [Measure.restrict_congr_set (l.ash_present q d p h),
    ← Measure.restrict_restrict ((living_meas κ t).preimage ash_meas),
    show (fun z => phaseAt κ (ash z) t) = (fun z => phaseAt κ z t) ∘ ash from rfl,
    ← Measure.map_map (Dilated.phase_meas _ _) ash_meas,← Measure.restrict_map ash_meas (living_meas _ _),
    (l.physical_ash p).map_eq,l.thermal_snapshot p h]

end Descendants

end Genealogy
end Restart

end Kinetic.Joint
end Gross.Tree

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
