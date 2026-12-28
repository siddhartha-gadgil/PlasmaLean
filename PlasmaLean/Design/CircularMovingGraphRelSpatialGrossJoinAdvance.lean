/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossJoinDraw

/-! # Extending a history through one exchange -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric.Gross.Join
open MeasureTheory Set Filter Topology ProbabilityTheory
open scoped ENNReal ProbabilityTheory

variable {Z Y : Type} [MeasurableSpace Z] [MeasurableSpace Y]
    {α β χ σ ν : Measure Z} {μ : Measure Y} {s e : Y → Z}
variable {K : Kernel Z (Y × Bool)}
variable {y₀ : Y}
variable {P : Measure (Trail Z Y)}

def advance (e : Y → Z) (K : Kernel Z (Y × Bool)) (P : Measure (Trail Z Y)) :=
  ((draw K P).restrict (unfinished Z Y)).map (extend e)

def done (e : Y → Z) (K : Kernel Z (Y × Bool)) (P : Measure (Trail Z Y)) :=
  ((draw K P).restrict (unfinished Z Y)ᶜ).map (extend e)

theorem extend_split (m : Measurable e) :
    advance e K P + done e K P = (draw K P).map (extend e) := by
  rw [advance,done,← Measure.map_add _ _ (extend_meas m),
    Measure.restrict_add_restrict_compl measurable_unfinished]

theorem advance_sum (m : Measurable e) (F : ℕ → Measure (Trail Z Y)) [∀ n, SFinite (F n)] :
    advance e K (Measure.sum F) = Measure.sum (fun n => advance e K (F n)) := by
  rw [advance,draw,Measure.compProd_sum_left,Measure.restrict_sum _ measurable_unfinished,
    Measure.map_sum (extend_meas m).aemeasurable]
  rfl

variable [IsMarkovKernel K]

instance finite_draw [IsFiniteMeasure P] : IsFiniteMeasure (draw K P) := by
  unfold draw
  infer_instance

instance finite_advance [IsFiniteMeasure P] : IsFiniteMeasure (advance e K P) := by
  unfold advance
  infer_instance

instance finite_done [IsFiniteMeasure P] : IsFiniteMeasure (done e K P) := by
  unfold done
  infer_instance

theorem advance_current [SFinite P] (m : Measurable e) :
    (advance e K P).fst = step e K P.fst :=
  draw_mark m measurable_more

theorem done_current [SFinite P] (m : Measurable e) :
    (done e K P).fst = terminal e K P.fst :=
  draw_mark m measurable_more.compl

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric.Gross.Join
