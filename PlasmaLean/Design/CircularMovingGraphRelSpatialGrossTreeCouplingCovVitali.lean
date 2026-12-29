/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeCouplingCovExact
public import Mathlib.MeasureTheory.Function.UnifTight

/-! # Uniform integrability for arbitrary convergent observations of a closed martingale -/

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

/-- The adapted real-time version uses only preceding observations. -/
def extendMart (M : Stamp → Book → ℝ) (v : I) (z : Book) :=
  limUnder atTop (fun n : ℕ => M (approach v.val n) z)

theorem extend_adapted (h : Martingale M observed P) : StronglyAdapted available (extendMart M) := by
  intro v
  let : MeasurableSpace Book := available v
  apply StronglyMeasurable.limUnder (l:=atTop) (f:=fun n : ℕ => M (approach v.val n))
  exact fun n => (h.1 _).mono (observed_le (preceding_le _ v.property.1))

/-- Every sampling sequence of such a martingale is uniformly
integrable. Thus event integrals converge along every a.s. limit. -/
theorem sampling_integral [IsFiniteMeasure P] (h : Martingale M observed P)
    (a : ℕ → Stamp) (f : Book → ℝ)
    (l : ∀ᵐ z ∂P, Tendsto (fun n => M (a n) z) atTop (𝓝 (f z))) :
    Integrable f P ∧ ∀ V : Set Book, Tendsto (fun n => ∫ z in V, M (a n) z ∂P)
      atTop (𝓝 (∫ z in V, f z ∂P)) := by
  have k : UniformIntegrable (fun n => M (a n)) 1 P :=
    ((h.integrable last).uniformIntegrable_condExp (ℱ:=fun n => observed (a n))
      (fun _ => observed.le _)).ae_eq (fun n => h.2 (le_last _))
  have j := k.integrable_of_ae_tendsto l
  have q : UnifTight (fun n => M (a n)) 1 P := by
    intro ε _
    exact ⟨univ,measure_ne_top _ _,fun _ => by simp⟩
  have v := tendsto_Lp_of_tendsto_ae le_rfl ENNReal.one_ne_top
    (fun n => (h.integrable (a n)).aestronglyMeasurable) (memLp_one_iff_integrable.mpr j)
    k.unifIntegrable q l
  exact ⟨j,tendsto_setIntegral_of_L1' f (Eventually.of_forall fun n => h.integrable (a n)) v⟩

/-- Simultaneous identification on a single set of full measure. -/
def MatchesClock (P : Measure Book) (M : Stamp → Book → ℝ) (U : ℝ → Book → ℝ) :=
  ∀ᵐ z ∂P, ContinuousOn (fun t => U t z) I ∧ ∀ a, M a z = U (instant a) z

theorem MatchesClock.limit (k : MatchesClock P M U) {a : ℕ → Stamp}
    (l : Tendsto (fun n => instant (a n)) atTop (𝓝 v.val)) :
    ∀ᵐ z ∂P, Tendsto (fun n => M (a n) z) atTop (𝓝 (U v.val z)) := by
  filter_upwards [k] with z e
  have t := (e.1 _ v.property).tendsto.comp
    (tendsto_nhdsWithin_iff.mpr ⟨l,Eventually.of_forall fun n => (a n).property⟩)
  exact t.congr' (Eventually.of_forall fun _ => (e.2 _).symm)

theorem MatchesClock.value (k : MatchesClock P M U) :
    ∀ᵐ z ∂P, (∀ v : I, extendMart M v z = U v.val z) ∧
      Continuous (fun v : I => extendMart M v z) := by
  filter_upwards [k] with z e
  have l (v : I) : extendMart M v z = U v.val z := by
    have t := (e.1 _ v.property).tendsto.comp
      (tendsto_nhdsWithin_iff.mpr ⟨approach_time v.property,
        Eventually.of_forall fun n => (approach v.val n).property⟩)
    exact (t.congr' (Eventually.of_forall fun _ => (e.2 _).symm)).limUnder_eq
  exact ⟨l,(continuousOn_iff_continuous_domRestrict.mp e.1).congr (fun v => (l v).symm)⟩

end Kinetic

end Gross.Tree

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
