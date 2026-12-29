/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeCouplingLevyRecord

/-! # Conditional gluing of a reaction mark to a history -/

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

variable {X Y A : Type} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace A]
    {m : Measure X} {r : Measure Y} {f : X → A} {g : Y → A}

/-- Pull a conditional kernel back along a measurable observation. -/
theorem pull_kernel [IsFiniteMeasure m] {k : Kernel A Y} [IsMarkovKernel k]
    (h : Measurable f) :
    (m ⊗ₘ k.comap f h).map (fun z => (f z.1,z.2)) = m.map f ⊗ₘ k := by
  ext s hs
  have u : Measurable (fun z : X × Y => (f z.1,z.2)) :=
    (h.comp measurable_fst).prodMk measurable_snd
  rw [Measure.map_apply u hs,Measure.compProd_apply (u hs),Measure.compProd_apply hs,
    lintegral_map (Kernel.measurable_kernel_prodMk_left hs) h]
  rfl

/-- If the observed endpoint of the history has the law of a given
mark, we can attach the full history without changing either marginal. -/
theorem join [StandardBorelSpace Y] [Nonempty Y] [MeasurableEq A]
    [IsFiniteMeasure m] [IsFiniteMeasure r] (h : Measurable f) (b : Measurable g)
    (e : m.map f = r.map g) :
    ∃ q : Measure (X × Y), IsFiniteMeasure q ∧ q.map Prod.fst = m ∧ q.map Prod.snd = r ∧
      ∀ᵐ z ∂q, f z.1 = g z.2 := by
  let k := condDistrib id g r
  let q := m ⊗ₘ k.comap f h
  let a := fun z : X × Y => (f z.1,z.2)
  let j := fun y => (g y,y)
  have ha : Measurable a := (h.comp measurable_fst).prodMk measurable_snd
  have hj : Measurable j := b.prodMk measurable_id
  have l : q.map a = r.map j := by
    change (m ⊗ₘ k.comap f h).map (fun z => (f z.1,z.2)) = _
    rw [pull_kernel h,e]
    exact compProd_map_condDistrib b.aemeasurable measurable_id.aemeasurable
  refine ⟨q,inferInstance,Measure.fst_compProd _ _,?_,?_⟩
  · have w := congrArg (Measure.map Prod.snd) l
    rw [Measure.map_map measurable_snd ha,Measure.map_map measurable_snd hj] at w
    exact w.trans Measure.map_id
  have z : ∀ᵐ u ∂q.map a, u.1 = g u.2 := by
    rw [l,ae_map_iff (p:=fun u => u.1 = g u.2) (μ:=r) hj.aemeasurable (measurableSet_eq_fun measurable_fst
      (b.comp measurable_snd))]
    exact ae_of_all _ fun _ => rfl
  exact ae_of_ae_map ha.aemeasurable z

end Kinetic.Joint
end Gross.Tree

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
