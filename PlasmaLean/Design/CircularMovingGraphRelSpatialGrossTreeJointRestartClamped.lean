/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeJointRestartKnownPhase

/-! # The joined path with both endpoints clamped -/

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

theorem Dynamics.phase_before (d : Dynamics D y i h₀) (j : t ≤ birth h₀) :
    phase h₀ t = Join.origin h₀ := by
  rcases j.lt_or_eq with k|k
  · rw [phase,ite_eq_left k]
  rw [k]
  exact d.at_knot (Nat.zero_le _)

theorem Dynamics.clamped (d : Dynamics D y i h₀) (t : ℝ) :
    phase h₀ (max (birth h₀) (min t (finish h₀))) = phase h₀ t := by
  have u := d.interval.2.1.le
  rcases le_total t (birth h₀) with l|l
  · rw [max_eq_left ((min_le_left ..).trans l),d.phase_before le_rfl,d.phase_before l]
  rw [max_eq_right (le_min l u)]
  rcases le_total t (finish h₀) with j|j
  · rw [min_eq_left j]
  rw [min_eq_right j,phase_after le_rfl d.toCoherent,phase_after j d.toCoherent]

theorem Dynamics.full_continuous (d : Dynamics D y i h₀) : Continuous (phase h₀) := by
  let f := fun t => max (birth h₀) (min t (finish h₀))
  have m : ∀ t, f t ∈ Icc (birth h₀) (finish h₀) :=
    fun _ => ⟨le_max_left ..,max_le d.interval.2.1.le (min_le_right ..)⟩
  have e : phase h₀ ∘ f = phase h₀ := funext d.clamped
  exact e ▸ d.continuous.comp_continuous (show Continuous f by unfold f; fun_prop) m

theorem Dynamics.all_phases (d : Dynamics D y i h₀) (t : ℝ) :
    phase h₀ t ∈ chamber D y i 0 10 ∧
      (phase h₀ t).1 = max (birth h₀) (min t (finish h₀)) := by
  have m := d.support _ (show max (birth h₀) (min t (finish h₀)) ∈
    Icc (birth h₀) (finish h₀) from
      ⟨le_max_left ..,max_le d.interval.2.1.le (min_le_right ..)⟩)
  rw [d.clamped] at m
  exact m

def Frozen (x : Arc) := ∀ t ∈ Icc (0:ℝ) (start x).1, travel x.1.1 t = start x

theorem Complete.frozen (q : Complete D y i a J F U r Q) :
    ∀ᵐ h ∂Q, ∀ n < Join.length h, Frozen (Join.entry h n) := by
  have e := q.excursions.sde.toProcess.histories
  rw [← q.excursions.sde.projection] at e
  apply q.joined.occurs
  apply ae_restrict_of_ae
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae
    (ae_of_ae_map measurable_fst.aemeasurable e)] with x h
  exact h.2.2.2.1
end Restart

end Kinetic.Joint
end Gross.Tree

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
