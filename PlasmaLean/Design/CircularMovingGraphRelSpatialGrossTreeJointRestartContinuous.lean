/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeJointRestartCorrected

/-! # Continuity on the completed trajectory and the physical conversion integral -/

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

theorem PathIntegrable.continuous (v : PathIntegrable g h₀) :
    Continuous (debit g h₀) := by
  unfold PathIntegrable IntegrableOn at v
  have d := (v.continuous_primitive (birth h₀)).comp
    (continuous_const.max continuous_id : Continuous fun t : ℝ => max (birth h₀) t)
  convert! d using 1
  funext t
  dsimp only [debit,Function.comp_apply]
  rw [intervalIntegral.integral_of_le (le_max_left ..),
    Measure.restrict_restrict measurableSet_Ioc,Ioc_inter_Ioc,max_self]
  rcases le_total (birth h₀) t with l|l
  · rw [max_eq_right l]
  rw [max_eq_left l,Ioc_eq_empty_of_le ((min_le_left ..).trans l),
    Ioc_eq_empty_of_le (min_le_left ..)]

theorem Complete.continuous_process (q : Complete D y i a J F U r Q)
    (d : Regular D) (l : u₁ ∈ tests y i) :
    ∀ᵐ h ∂Q, Continuous (correctedPhase u₁ h) := by
  obtain ⟨m,_,b⟩ := regular_test d l
  filter_upwards [q.dynamics,q.path_integrable d b] with h v p
  exact (m.comp v.full_continuous).sub p.continuous

theorem Coherent.accumulated_eq (c : Coherent h₀)
    (m : Measurable a) (p : ∀ x, 0 ≤ a x) (j : I) :
    Restart.accumulated a j h₀ = debit a h₀ j.val := by
  rw [Restart.accumulated,c.pathRisk_eq m]
  unfold intensity
  rw [lintegral_indicator measurableSet_Ico,Measure.restrict_restrict measurableSet_Ico,
    Ico_inter_Ico,max_eq_left c.interval.1.le,min_comm]
  rw [Measure.restrict_congr_set Ico_ae_eq_Ioc]
  unfold labTime
  rw [Measure.restrict_restrict_of_subset (Ioc_subset_Ioc c.interval.1.le
    ((min_le_right ..).trans c.interval.2.2)),debit]
  exact (integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun t => p (phase h₀ t))
    (m.comp (phase_meas.comp measurable_prodMk_left)).aestronglyMeasurable).symm

theorem Complete.accrual (q : Complete D y i a J F U r Q) :
    ∀ᵐ h ∂Q, ∀ j : I, accumulated a j h = debit a h j.val :=
  q.coherent.mono fun _ c => c.accumulated_eq q.excursions.rate
    (fun x => (q.excursions.bounds x).1)
end Restart

end Kinetic.Joint
end Gross.Tree

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
