/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeJointRestartDeterministic

/-! # No drift error at the independent censored clock -/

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

theorem Uniformized.product_center (p : Uniformized D y i a F U)
    (d : Regular D) (l : u₁ ∈ Kinetic.tests y i) (e : j ≤ k)
    (G : Kernel State Run) [IsMarkovKernel G] (h : Readable r j E) :
    (∫ z in frame r ⁻¹' E, stepJet u₁ j k (pairAt z).1
      ∂((tagged F G).prod clock).restrict admitted) = 0 := by
  have := p.sde.finite
  have := tagged_finite F G
  let S := frame r ⁻¹' E ∩ admitted
  have b := frame_meas r h.meas
  have m : MeasurableSet S := b.inter admitted_meas
  have a := p.integrable_step d l j k G
  rw [Measure.restrict_restrict b,← integral_indicator m,integral_prod_symm _ (a.indicator m)]
  apply integral_eq_zero_of_ae
  filter_upwards [clock_support] with w v
  let T := (fun z => (z,w)) ⁻¹' S
  have x : MeasurableSet T := measurable_prodMk_right m
  change (∫ z, T.indicator (fun z => stepJet u₁ j k (z.1,w)) z ∂tagged F G) = 0
  rw [integral_indicator x]
  rcases le_total j.val w with g|g
  · exact p.fixed_center l e G w v g ((h.section_meas w g).inter (admitted_section j w))
  exact integral_eq_zero_of_ae (ae_of_all _ fun _ => stepJet_zero u₁ e g)

theorem Complete.visit_center (q : Complete D y i a J F U r Q)
    (d : Regular D) (l : u₁ ∈ Kinetic.tests y i) (e : j ≤ k)
    (h : Readable r j E) :
    Integrable (stepJet u₁ j k ∘ Prod.snd) (readings r Q) ∧
      (∫ z in E, stepJet u₁ j k z.2 ∂readings r Q) = 0 := by
  obtain ⟨G,g,b⟩ := q.frames
  have m : Measurable (stepJet u₁ j k ∘ (Prod.snd : Visit → Arc)) :=
    (stepJet_meas d l j k).comp measurable_snd
  refine ⟨(b.integrable_comp m.aestronglyMeasurable).mp
    (q.excursions.integrable_step d l j k G).integrableOn,?_⟩
  have n : Measurable (fun z : Visit => stepJet u₁ j k z.2) := m
  rw [← b.map_eq,Measure.restrict_map (frame_meas r) h.meas,
    integral_map (frame_meas r).aemeasurable n.aestronglyMeasurable]
  exact q.excursions.product_center d l e G h
end Restart

end Kinetic.Joint
end Gross.Tree

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
