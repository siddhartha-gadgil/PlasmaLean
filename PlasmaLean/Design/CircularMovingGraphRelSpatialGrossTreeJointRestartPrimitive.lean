/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeJointRestartClamped

/-! # The accumulated generator along a single physical path -/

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

/-- The rate is integrated only between injection and removal. -/
def debit (g : State → ℝ) (h : Run) (t : ℝ) :=
  ∫ w in Ioc (birth h) (min t (finish h)), g (phase h w)

def correctedPhase (u : Transition.Jet State) (h : Run) (t : ℝ) :=
  u.1 (phase h t) - debit u.2.1 h t

def untilKnot (u : Transition.Jet State) (h : Run) (t : ℝ) (n : ℕ) :=
  u.1 (phase h (min t (knot h n))) -
    ∫ w in Ioc (birth h) (min t (knot h n)), u.2.1 (phase h w)

def PathIntegrable (g : State → ℝ) (h : Run) :=
  IntegrableOn (fun w => g (phase h w)) (Ioc (birth h) (finish h))

theorem Complete.path_integrable (q : Complete D y i a J F U r Q) (d : Regular D)
    (l : Integrable g (occupied D y i 0 10)) :
    ∀ᵐ h ∂Q, PathIntegrable g h := by
  have := q.joined.finite
  have e := ((q.occupation d).integrable_comp l.aestronglyMeasurable).mpr l
  have b : Integrable (inPulse.indicator (g ∘ Function.uncurry phase)) (Q.prod labTime) :=
    (integrable_indicator_iff inPulse_meas).mpr e
  filter_upwards [b.prod_right_ae,q.coherent] with h k c
  change Integrable ((Icc (birth h) (finish h)).indicator (fun w => g (phase h w))) labTime at k
  have m := ((integrable_indicator_iff measurableSet_Icc).mp k).mono_set Ioc_subset_Icc_self
  unfold IntegrableOn labTime at m
  rw [Measure.restrict_restrict_of_subset (Ioc_subset_Ioc c.interval.1.le c.interval.2.2)] at m
  exact m

theorem Dynamics.until_start (d : Dynamics D y i h₀) (u : Transition.Jet State) (t : ℝ) :
    untilKnot u h₀ t 0 = u.1 (Join.origin h₀) := by
  have l : min t (knot h₀ 0) ≤ birth h₀ := min_le_right _ _
  rw [untilKnot,d.phase_before l,Ioc_eq_empty_of_le l,setIntegral_empty,sub_zero]

theorem Coherent.until_end (c : Coherent h₀) (u : Transition.Jet State) (t : ℝ) :
    untilKnot u h₀ t (Join.length h₀) = correctedPhase u h₀ t := by
  rw [untilKnot,← c.end_time]
  unfold correctedPhase debit
  rcases le_total t (finish h₀) with j|j
  · rw [min_eq_left j]
  rw [min_eq_right j,phase_after le_rfl c,phase_after j c]

theorem PathIntegrable.split (h : PathIntegrable g h₀)
    (b : birth h₀ ≤ s) (l : s ≤ v) (m : v ≤ finish h₀) :
    (∫ t in Ioc (birth h₀) v, g (phase h₀ t)) =
      (∫ t in Ioc (birth h₀) s, g (phase h₀ t)) + ∫ t in Ioc s v, g (phase h₀ t) := by
  unfold PathIntegrable at h
  rw [← Ioc_union_Ioc_eq_Ioc b l,
    setIntegral_union (Ioc_disjoint_Ioc.mpr ((min_le_left ..).trans (le_max_right ..)))
      measurableSet_Ioc (h.mono_set (Ioc_subset_Ioc le_rfl (l.trans m)))
      (h.mono_set (Ioc_subset_Ioc b m))]
end Restart

end Kinetic.Joint
end Gross.Tree

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
