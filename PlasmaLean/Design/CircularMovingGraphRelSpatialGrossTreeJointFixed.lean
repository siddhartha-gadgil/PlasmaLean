/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeJointTests

/-! # Lift a kinetic martingale identity to the parent Brownian extension -/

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

namespace Renewal

variable {D W : Set Space} {y : SI.System W} {i : Fin 4} {F : Measure Book}
    {U : Fin 3 → I → Enlarged → ℝ}

variable {r : State → ℝ} {μ : Measure Piece} {t : ℝ}


variable {s v : I} {A : Set Piece} {p : Proposal} {B : Set Enlarged} {q : ℝ≥0∞}


variable {X : ℝ → Book → ℝ} {j : Fin 3} {u : Transition.Jet State}


theorem lift_center [IsFiniteMeasure F] {M : I → Book → ℝ}
    (h : Martingale M available F) (j : s ≤ v) {T : Set Enlarged}
    (e : MeasurableSet[enlargedPast s] T) :
    (∫ z in T, (M v z.1 - M s z.1) ∂enlargedLaw F) = 0 := by
  have a : Integrable (fun z => M v z - M s z) F := (h.integrable v).sub (h.integrable s)
  have k : MeasurableSet T := enlargedPast.le s _ e
  rw [enlargedLaw,← integral_indicator k,integral_prod_symm _ ((a.comp_fst Stochastic.tripleLaw).indicator k)]
  apply integral_eq_zero_of_ae
  refine ae_of_all _ fun w => ?_
  have c : MeasurableSet[available s] ((fun z => (z,w)) ⁻¹' T) :=
    @measurable_prodMk_right _ _ (available s) (Stochastic.triplePast s) w _ e
  let R := (fun z => (z,w)) ⁻¹' T
  have f : MeasurableSet R := available.le s _ c
  change (∫ z, R.indicator (fun z => M v z - M s z) z ∂F) = 0
  rw [integral_indicator f,integral_sub (h.integrable v).integrableOn
    (h.integrable s).integrableOn,h.setIntegral_eq j c,sub_self]

theorem test_stopped (d : Regular D) (p : Process D y i F) (a : u ∈ tests y i) :
    ∀ᵐ z ∂F, ∀ s : I,
      compensatedAt u (min s.val (exitState z).1) z = realCorrected u s z := by
  filter_upwards [duration d p,p.histories,(p.equation u a).2] with z l h k s
  rw [k.1]
  rcases le_total s.val (exitState z).1 with v | v
  · rw [min_eq_left v]
  rw [min_eq_right v,compensatedAt,compensatedAt,h.2.2.2.2.1 (exitState z).1 ⟨le_rfl,l.2.2⟩,
    h.2.2.2.2.1 _ ⟨v,s.property.2⟩,along,along]
  have e : Ioc (0:ℝ) (exitState z).1 ∩ lived z = Ioc (0:ℝ) s.val ∩ lived z := by
    ext t
    exact ⟨fun x => ⟨⟨x.1.1,x.1.2.trans v⟩,x.2⟩,
      fun x => ⟨⟨x.1.1,x.2.2⟩,x.2⟩⟩
  rw [e]

end Renewal
end Kinetic.Joint
end Gross.Tree

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
