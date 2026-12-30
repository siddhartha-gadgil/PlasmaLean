/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedStoppingEstimate

/-! # Distinct paths reaching a wall or collar -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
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
open scoped Classical

namespace Process

variable {W D U : Set Space} {y : SI.System W} {i : Fin 4} {P : Measure Book}
  {χ : Space → ℝ} {g : State → ℝ} {u : Transition.Jet State} {A : ℝ}

/-- Every book is counted once if it ever touches the given set. There is
no transversality condition and no charge for repeated encounters. -/
theorem hit (p : Process D y i P) (d : Regular D) (c : Continuous χ)
    (n : ∀ x ∈ closure D, 0 ≤ χ x) (w : ∀ x ∈ U, 1 ≤ χ x)
    (h : u ∈ tests y i)
    (k : ∀ z ∈ chamber D y i 0 10, |u.1 z - χ z.2.1| ≤ A) :
    P.real {z | ∃ t ∈ I, particlePosition z t ∈ U} ≤
      (∫ z, χ z.2.1 ∂incoming D y i 0 10) +
      2*A*(incoming D y i 0 10).real univ + ∫ z, |u.2.1 z| ∂occupied D y i 0 10 := by
  have := p.finite
  let b : I := ⟨10,by norm_num [I]⟩
  refine le_trans ?_ (p.estimate d c h k b)
  refine Stopping.contact (X := readout χ) (p.equation _ h).1
    (p.allowance_int d h A) (fun t => t.property.2) ?_ (p.readout_nonneg n b)
    (p.upper d h k) ?_ ?_
  · intro t
    exact c.measurable.comp (p.adapted t).measurable.snd.fst
  · filter_upwards [p.histories] with z r
    exact c.comp (continuousOn_iff_continuous_domRestrict.mp r.1).snd.fst
  · exact ae_of_all _ fun z ⟨t,j,r⟩ => ⟨⟨t,j⟩,w _ r⟩

end Process

end Kinetic
end Gross.Tree
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
