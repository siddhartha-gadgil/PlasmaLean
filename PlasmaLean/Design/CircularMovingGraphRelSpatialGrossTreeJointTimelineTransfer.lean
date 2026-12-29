/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeJointTimelineLaw

/-! # Combining the early and late conditional identities -/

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


-- A conversion mark groups four histories with their Wiener drivers.
set_option synthInstance.maxSize 512


open Stochastic

namespace Timeline

variable {s : FourTracks D y b P w α} {q : Helium s} {t v : I} {j : Fin 3}


variable {E : Set Outcome} {f g : Outcome → ℝ}


theorem Observed.meas (a : Observed t E) : MeasurableSet E :=
  history.le t _ a.knows

theorem fast {u : Piece → ℝ} (a : Observed t E)
    (h : Launch.Centered s.joint (Sum.inl ⁻¹' E) u)
    (stopped : ∀ z : Piece, z.2.2 < t.val → u z = 0) :
    Centered q E (fun z => u (prior z).2) := by
  let A := (Sum.inl : Quadruple → Outcome) ⁻¹' E
  let g := A.indicator (u ∘ Prod.snd)
  have r : E.indicator (fun z => u (prior z).2) = g ∘ prior := by
    funext z
    cases z with
    | inl z => rfl
    | inr z =>
      change E.indicator _ (Sum.inr z) = A.indicator _ z.2.1
      by_cases j : t.val ≤ z.2.1.2.2.2
      · have b : Sum.inr z ∈ E ↔ z.2.1 ∈ A := a.knows.2.2 z j
        by_cases k : z.2.1 ∈ A
        · rw [indicator_of_mem (b.mpr k),indicator_of_mem k]
          rfl
        rw [indicator_of_notMem (mt b.mp k),indicator_of_notMem k]
      simp only [Set.indicator,Function.comp_apply,prior,Sum.elim_inr,stopped _ (lt_of_not_ge j),
        ite_self]
  have b := a.start.full
  have l : Integrable g s.joint := (integrable_indicator_iff b).mpr h.1
  constructor
  · rw [← integrable_indicator_iff a.meas,r]
    exact ((forget q).integrable_comp l.aestronglyMeasurable).mpr l
  rw [← integral_indicator a.meas,r]
  exact (Tags.pull_integral (forget q) l).trans ((integral_indicator b).trans h.2)

def onThermal (g : Converted → ℝ) : Outcome → ℝ := Sum.elim (fun _ => 0) g

theorem thermal {g : Converted → ℝ} (a : MeasurableSet E)
    (h : IntegrableOn g (Sum.inr ⁻¹' E) q.joint)
    (j : (∫ z in Sum.inr ⁻¹' E, g z ∂q.joint) = 0) :
    Centered q E (onThermal g) := by
  unfold Centered IntegrableOn law
  rw [Measure.restrict_add,Measure.restrict_map measurable_inl a,
    Measure.restrict_map measurable_inr a]
  have l : Integrable (onThermal g)
      (((survivors s.joint).restrict (Sum.inl ⁻¹' E)).map Sum.inl) :=
    left_embed.integrable_map_iff.mpr (integrable_zero _ _ _)
  have r : Integrable (onThermal g) ((q.joint.restrict (Sum.inr ⁻¹' E)).map Sum.inr) :=
    right_embed.integrable_map_iff.mpr h
  refine ⟨integrable_add_measure.mpr ⟨l,r⟩,?_⟩
  rw [integral_add_measure l r,left_embed.integral_map,right_embed.integral_map]
  simp only [onThermal,Sum.elim_inl,Sum.elim_inr,integral_zero,zero_add]
  exact j

end Timeline

end Kinetic.Joint
end Gross.Tree

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
