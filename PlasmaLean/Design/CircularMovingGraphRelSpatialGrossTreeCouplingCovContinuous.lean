/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeCouplingCovVitali

/-! # Continuous-time square compensation at every real observation -/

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

namespace Kinetic

open ProbabilityTheory
open scoped ProbabilityTheory

variable {W D : Set Space} {y : SI.System W} {i : Fin 4} {r s t : ℝ}
variable {φ ψ θ ξ : Space → ℝ} {α β : ℝ → ℝ} {R : Measure (Tree.Path D)}
variable {τ : ℕ → ℝ} {H : Measure (ℕ → State)} {K L : ℕ → Kernel State State}
    {n m : ℕ} {u : Transition.Jet State}
variable {F : Finset Stamp} {a b c : Stamp} {P : Measure Book} {Q : Measure Marked}
variable {g : State → ℝ} {z : Book} {v w : I}
variable {u' : Transition.Jet State} {V : Set Book}
variable {M : Stamp → Book → ℝ} {U : ℝ → Book → ℝ}

/-- Extend a continuous martingale from the countable clock to the
actual filtration, using uniform integrability on arbitrary right
approximations. -/
theorem MatchesClock.martingale [IsFiniteMeasure P] (k : MatchesClock P M U)
    (h : Martingale M observed P) : Martingale (extendMart M) available P := by
  have e (v : I) : Integrable (extendMart M v) P ∧
      ∀ V : Set Book, MeasurableSet[available v] V →
        (∫ z in V, extendMart M v z ∂P) = ∫ z in V, M last z ∂P := by
    obtain ⟨a,l,m⟩ := upper_times v
    have q : ∀ᵐ z ∂P, Tendsto (fun n => M (a n) z) atTop (𝓝 (extendMart M v z)) := by
      filter_upwards [k.limit m,k.value] with z j b
      rwa [b.1]
    have r := sampling_integral h a _ q
    refine ⟨r.1,?_⟩
    intro V d
    apply tendsto_nhds_unique (r.2 V)
    refine tendsto_const_nhds.congr' (Eventually.of_forall fun n => ?_)
    exact (h.setIntegral_eq (le_last (a n)) (available_le (l n) _ d)).symm
  have d := extend_adapted h
  refine ⟨d,?_⟩
  intro v w j
  apply Filter.EventuallyEq.symm
  exact ae_eq_condExp_of_forall_setIntegral_eq (available.le v) (e w).1
    (fun _ _ _ => (e v).1.integrableOn)
    (fun V m _ => ((e v).2 V m).trans ((e w).2 V (available.mono j _ m)).symm)
    (d v).aestronglyMeasurable

def continuousSquare (y : SI.System W) (i : Fin 4) (u : Transition.Jet State) :=
  extendMart (paidSquare y i u)

def paidAt (y : SI.System W) (i : Fin 4) (u : Transition.Jet State) (t : ℝ) (z : Book) :=
  compensatedAt u t z ^ 2 - along (rateCov y i u u) 0 t z

namespace Ledger
variable (p : Ledger D y i univ P Q)
include p

theorem paid_match (j : u ∈ tests y i) :
    MatchesClock P (paidSquare y i u) (paidAt y i u) := by
  obtain ⟨l,m⟩ := p.rate_regular j j
  filter_upwards [p.primitive j,(p.path_int l m).1,
    ae_all_iff.mpr (p.accrual_eq (rateCov y i u u))] with z h k e
  refine ⟨(h.1.pow 2).sub (along_cont k),?_⟩
  intro a
  rw [paidSquare,paidAt,h.2,e]

theorem continuous_square (j : u ∈ tests y i) :
    Martingale (continuousSquare y i u) available P := by
  have := p.finite
  exact (p.paid_match j).martingale (p.square_martingale j)

theorem real_two (j : u ∈ tests y i) (v : I) : MemLp (realCorrected u v) 2 P := by
  let w : I := ⟨10,by norm_num [I]⟩
  apply (p.real_martingale j).memLp_of_le (show v ≤ w from v.property.2) one_le_two
  apply (p.corrected_two j last).ae_eq
  filter_upwards [p.primitive j,p.real_value j] with z h k
  rw [h.2,k.1,instant_last]

end Ledger

end Kinetic

end Gross.Tree

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
