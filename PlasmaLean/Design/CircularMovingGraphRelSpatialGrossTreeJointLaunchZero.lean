/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeJointLaunchWeight

/-! # The stopped mean identities survive observation of all prior tracks -/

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


open Stochastic

namespace Launch

variable {Y : Type} [m : MeasurableSpace Y]
    {K : Kernel State Y} [IsMarkovKernel K] {t v : I} {μ : Measure Piece}
    {f : Piece → ℝ} {E : Set (Y × Piece)} {Q : Measure (Y × Piece)}


def Centered (Q : Measure (Y × Piece)) (E : Set (Y × Piece)) (f : Piece → ℝ) :=
  IntegrableOn (f ∘ Prod.snd) E Q ∧ (∫ z in E, f z.2 ∂Q) = 0

variable [IsFiniteMeasure μ]

theorem weighted_zero {r : Piece → ℝ≥0∞} (a : Measurable[Renewal.past t] r)
    (b : ∀ z, r z ≤ 1) (h : ∀ A, Seen t A → Renewal.ZeroMean μ A f) :
    let ν := μ.restrict (begun t)
    Integrable f (ν.withDensity r) ∧ (∫ z, f z ∂ν.withDensity r) = 0 := by
  intro ν
  have j : Integrable f ν := (h _ (begun_seen t)).1
  have m : Measurable r := a.mono (past_le t) le_rfl
  have k : ν.withDensity r ≤ ν :=
    (withDensity_mono (g:=1) (ae_of_all _ b)).trans_eq withDensity_one
  refine ⟨j.mono_measure k,?_⟩
  have z : (0 : Piece → ℝ) =ᵐ[ν] ν[f | Renewal.past t] := by
    apply ae_eq_condExp_of_forall_setIntegral_eq (past_le t) j (fun _ _ _ => integrableOn_zero)
      _ stronglyMeasurable_zero.aestronglyMeasurable
    intro S s _
    have e : Seen t (S ∩ begun t) :=
      ⟨s.inter (begun_seen t).knows,fun _ q => q.2.2⟩
    unfold ν
    rw [Measure.restrict_restrict (past_le t _ s),(h _ e).2]
    simp
  let g := fun z => (r z).toReal
  have l : Integrable (g * f) ν := by
    apply j.bdd_mul m.ennreal_toReal.aestronglyMeasurable (c:=1)
    filter_upwards with x
    rw [Real.norm_of_nonneg ENNReal.toReal_nonneg]
    exact (ENNReal.toReal_mono ENNReal.one_ne_top (b x)).trans_eq ENNReal.toReal_one
  have e := condExp_mul_of_stronglyMeasurable_left
    (f:=g) a.ennreal_toReal.stronglyMeasurable l j
  rw [integral_withDensity_eq_integral_toReal_smul m
    (ae_of_all _ (fun z => (b z).trans_lt ENNReal.one_lt_top))]
  change (∫ z, (g * f) z ∂ν) = 0
  rw [← integral_condExp (f:=g * f) (past_le t)]
  exact integral_eq_zero_of_ae ((e.trans (EventuallyEq.rfl.mul z.symm)).trans
    (by simp))

theorem centered (e : Knows t E) (h : ∀ A, Seen t A → Renewal.ZeroMean μ A f) :
    Centered (roll μ K) E f := by
  have p : MeasurePreserving Prod.snd ((roll μ K).restrict E)
      ((μ.restrict (begun t)).withDensity (likelihood K t E)) := ⟨measurable_snd,project e⟩
  obtain ⟨j,l⟩ := weighted_zero (likelihood_meas K e) (likelihood_bound K) h
  exact ⟨(p.integrable_comp j.aestronglyMeasurable).mpr j,(Tags.pull_integral p j).trans l⟩

end Launch

end Kinetic.Joint
end Gross.Tree

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
