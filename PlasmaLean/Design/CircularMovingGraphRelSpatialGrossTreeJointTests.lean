/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeJointEnvelope

/-! # Borel path corrections and an integrable bound for all kinetic tests -/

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


theorem regular_test (d : Regular D) (j : u ∈ tests y i) :
    Continuous u.1 ∧ Measurable u.2.1 ∧ Integrable u.2.1 (occupied D y i 0 10) := by
  induction j using Submodule.span_induction with
  | mem u h =>
    obtain ⟨α,φ,ψ,a,f,g,rfl⟩ := h
    exact ⟨tensor_cont y i a f g,tensor_meas y i a f g,tensor_int d y i a f g _ _⟩
  | zero => exact ⟨continuous_const,measurable_const,integrable_zero _ _ _⟩
  | add x y _ _ v w => exact ⟨v.1.add w.1,v.2.1.add w.2.1,v.2.2.add w.2.2⟩
  | smul c x _ v => exact ⟨continuous_const.smul v.1,measurable_const.smul v.2.1,
      v.2.2.smul c⟩

theorem test_envelope (d : Regular D) (p : Process D y i F)
    (j : u ∈ tests y i) : Envelope F (compensatedAt u) := by
  have := p.finite
  obtain ⟨c,m,k⟩ := regular_test d j
  obtain ⟨C,l⟩ := (compact d y i 0 10).exists_bound_of_continuousOn c.continuousOn
  obtain ⟨e,h⟩ := p.integrable _ m k
  refine ⟨fun z => C + ∫ t in lived z, ‖u.2.1 (travel z t)‖,(integrable_const C).add h,?_⟩
  filter_upwards [p.histories,e] with z s b t ht
  apply (norm_sub_le _ _).trans
  apply add_le_add (l _ (s.2.2.2.2.2.1 _ ht))
  rw [along,← Measure.restrict_restrict measurableSet_Ioc]
  apply (norm_integral_le_integral_norm _).trans
  exact setIntegral_le_integral (show Integrable (fun x => ‖u.2.1 (travel z x)‖)
    (volume.restrict (lived z)) from b.norm) (ae_of_all _ fun _ => norm_nonneg _)

theorem primitive_joint {g : State → ℝ} (m : Measurable g) :
    Measurable (fun z : ℝ × Book => along g 0 z.1 z.2) := by
  let A := {x : (ℝ × Book) × ℝ |
    (0 < x.2 ∧ x.2 ≤ x.1.1) ∧ x.2 ∈ lived x.1.2}
  have b : MeasurableSet A := ((measurableSet_lt measurable_const measurable_snd).inter
    (measurableSet_le measurable_snd measurable_fst.fst)).inter
      ((measurable_fst.snd.prodMk measurable_snd) lived_meas)
  let f := A.indicator (fun z => g (recovered (z.1.2,z.2)))
  have h : Measurable f := (m.comp
    (recovered_meas.comp (measurable_fst.snd.prodMk measurable_snd))).indicator b
  have l : Measurable (fun z : ℝ × Book => ∫ t, f (z,t)) :=
    (StronglyMeasurable.integral_prod_right (f:=fun z t => f (z,t))
      h.stronglyMeasurable).measurable
  have q : (fun z : ℝ × Book => along g 0 z.1 z.2) = fun z => ∫ t, f (z,t) := by
    funext z
    rw [along,lived,← integral_indicator (measurableSet_Ioc.inter measurableSet_Ioc)]
    rfl
  rwa [q]

theorem test_joint (d : Regular D) (j : u ∈ tests y i) :
    Measurable (Function.uncurry (compensatedAt u)) := by
  obtain ⟨a,m,_⟩ := regular_test d j
  exact (a.measurable.comp (recovered_meas.comp measurable_swap)).sub (primitive_joint m)

end Renewal
end Kinetic.Joint
end Gross.Tree

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
