/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossJoinFibres

/-! # Marking internal and external segment endpoints -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric.Gross.Join
open MeasureTheory Set Filter Topology ProbabilityTheory
open scoped ENNReal ProbabilityTheory

variable {Z Y : Type} [MeasurableSpace Z] [MeasurableSpace Y]
    {α β χ σ ν : Measure Z} {μ : Measure Y} {s e : Y → Z}
variable {K : Kernel Z (Y × Bool)}

/-- The Boolean labels the right endpoint. True means that another
segment will start at this very point. -/
def marked (u v : Measure Y) :=
  u.map (fun y => (y,false)) + v.map (fun y => (y,true))

def more (Y : Type) : Set (Y × Bool) := {p | p.2 = true}

theorem measurable_more : MeasurableSet (more Y) :=
  measurableSet_eq_fun measurable_snd measurable_const

theorem marked_fst (u v : Measure Y) : (marked u v).fst = u + v := by
  have p (m : Measure Y) (a : Bool) : (m.map fun y => (y,a)).fst = m :=
    (Measure.fst_map_prodMk measurable_id measurable_const).trans Measure.map_id
  rw [marked,Measure.fst_add,p,p]

theorem marked_more (u v : Measure Y) :
    ((marked u v).restrict (more Y)).fst = v := by
  have m (a : Bool) : Measurable (fun y : Y => (y,a)) :=
    measurable_id.prodMk measurable_const
  rw [marked,Measure.restrict_add,Measure.restrict_map (m false) measurable_more,
    Measure.restrict_map (m true) measurable_more]
  simp only [more,preimage_ofPred_eq,Bool.false_eq_true,ofPred_false,Measure.restrict_empty,
    Measure.map_zero,zero_add,ofPred_true,Measure.restrict_univ]
  exact (Measure.fst_map_prodMk measurable_id measurable_const).trans Measure.map_id

theorem marked_last (u v : Measure Y) :
    ((marked u v).restrict (more Y)ᶜ).fst = u := by
  have m (a : Bool) : Measurable (fun y : Y => (y,a)) :=
    measurable_id.prodMk measurable_const
  rw [marked,Measure.restrict_add,Measure.restrict_map (m false) measurable_more.compl,
    Measure.restrict_map (m true) measurable_more.compl]
  simp only [preimage_compl,more,preimage_ofPred_eq,Bool.false_eq_true,ofPred_false,compl_empty,
    ofPred_true,compl_univ,Measure.restrict_empty,Measure.map_zero,add_zero,Measure.restrict_univ]
  exact (Measure.fst_map_prodMk measurable_id measurable_const).trans Measure.map_id

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric.Gross.Join
