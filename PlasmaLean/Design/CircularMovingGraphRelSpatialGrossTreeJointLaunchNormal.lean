/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeJointLaunchZero

/-! # Conditional Gaussian increments in the joint launch filtration -/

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


theorem weighted_law {r : Piece → ℝ≥0∞} (a : Measurable[Renewal.past t] r)
    {B : Piece → Space} (j : Measurable B) {η : Measure Space}
    (h : ∀ A, Seen t A → (μ.restrict A).map B = μ A • η) :
    let ν := μ.restrict (begun t)
    (ν.withDensity r).map B = (ν.withDensity r) univ • η := by
  intro ν
  ext S s
  have k : (ν.restrict (B ⁻¹' S)).trim (past_le t) = η S • ν.trim (past_le t) := by
    refine @Measure.ext Piece (Renewal.past t) _ _ ?_
    intro T b
    have e : Seen t (T ∩ begun t) :=
      ⟨b.inter (begun_seen t).knows,fun _ q => q.2.2⟩
    have l := congrArg (fun m : Measure Space => m S) (h _ e)
    change (μ.restrict (T ∩ begun t)).map B S = _ at l
    have p := past_le t _ b
    rw [Measure.map_apply j s,Measure.restrict_apply (j s)] at l
    rw [trim_measurableSet_eq (past_le t) b,smul_apply,
      trim_measurableSet_eq (past_le t) b,Measure.restrict_apply p]
    unfold ν
    rw [Measure.restrict_apply (p.inter (j s)),Measure.restrict_apply p,inter_comm T,
      inter_assoc,l]
    exact mul_comm _ _
  rw [Measure.map_apply j s,withDensity_apply _ (j s),← lintegral_trim (past_le t) a,
    k,lintegral_smul_measure,lintegral_trim (past_le t) a,smul_apply,
    withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ]
  exact mul_comm _ _

theorem fresh [IsFiniteMeasure μ] (p : Levy.Standard (enlargedLaw F) enlargedPast U)
    (b : Renewal.Fresh μ U) (e : t ≤ v) (a : Knows t E) :
    ((roll μ K).restrict E).map (Levy.increment U t v ∘ Prod.fst ∘ Prod.snd) =
      roll μ K E • Levy.normal e := by
  let B := Levy.increment U t v ∘ (@Prod.fst Enlarged (ℝ × ℝ))
  have j : Measurable B := (p.measurable_increment t v).comp measurable_fst
  change ((roll μ K).restrict E).map (B ∘ Prod.snd) = _
  rw [← Measure.map_map j measurable_snd,project a,
    weighted_law (likelihood_meas K a) j (b t v e),← project a,
    Measure.map_apply measurable_snd MeasurableSet.univ,preimage_univ,Measure.restrict_apply_univ]

end Launch

end Kinetic.Joint
end Gross.Tree

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
