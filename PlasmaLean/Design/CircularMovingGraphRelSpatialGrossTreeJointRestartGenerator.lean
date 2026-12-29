/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeJointRestartTotalReal

/-! # Cancellation of the full sum of stopped generator increments -/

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

def jetSum (u : Transition.Jet State) (j k : I) (h : Run) :=
  ∑ n ∈ Finset.range (Join.length h), stepJet u j k (Join.entry h n)

theorem visitSum_jet (r : Arc) (u : Transition.Jet State) (j k : I) :
    visitSum r (stepJet u j k ∘ Prod.snd) = jetSum u j k := by
  funext h
  rw [visitSum_eq]
  rfl

theorem Coherent.indicator_sum (c : Coherent h₀) (l : j ≤ k) (u : Transition.Jet State)
    (h : reads r j.val T E) :
    T.indicator (jetSum u j k) h₀ =
      visitSum r (E.indicator (stepJet u j k ∘ Prod.snd)) h₀ := by
  rw [visitSum_eq]
  by_cases b : h₀ ∈ T
  · rw [indicator_of_mem b,jetSum]
    refine Finset.sum_congr rfl fun n i => ?_
    rcases le_total j.val (Join.entry h₀ n).2 with z|z
    · rw [indicator_of_mem ((h h₀ c n (Finset.mem_range.mp i) z).mp b)]
      rfl
    have q := stepJet_zero u l z
    by_cases v : atVisit r n h₀ ∈ E
    · rw [indicator_of_mem v]
      rfl
    rw [q,indicator_of_notMem v]
  rw [indicator_of_notMem b]
  symm
  refine Finset.sum_eq_zero fun n i => ?_
  by_cases v : atVisit r n h₀ ∈ E
  · rw [indicator_of_mem v]
    have z : (Join.entry h₀ n).2 < j.val :=
      lt_of_not_ge fun a => b ((h h₀ c n (Finset.mem_range.mp i) a).mpr v)
    exact stepJet_zero u l z.le
  exact indicator_of_notMem v _

theorem Complete.generator_sum (q : Complete D y i a J F U r Q)
    (d : Regular D) (l : u₁ ∈ tests y i) (e : j ≤ k) (b : MeasurableSet[kineticHistory r j] T) :
    Integrable (jetSum u₁ j k) Q ∧ (∫ h in T, jetSum u₁ j k h ∂Q) = 0 := by
  obtain ⟨m,E,z,h⟩ := b
  have v : Measurable (stepJet u₁ j k ∘ (Prod.snd : Visit → Arc)) :=
    (stepJet_meas d l j k).comp measurable_snd
  obtain ⟨p,w⟩ := q.visit_center d l e z
  refine ⟨visitSum_jet r u₁ j k ▸ visitSum_integrable v p,?_⟩
  rw [← integral_indicator m,integral_congr_ae (q.coherent.mono
    fun _ c => c.indicator_sum e u₁ h),visitSum_integral (v.indicator z.meas)
    (p.indicator z.meas),integral_indicator z.meas]
  exact w
end Restart

end Kinetic.Joint
end Gross.Tree

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
