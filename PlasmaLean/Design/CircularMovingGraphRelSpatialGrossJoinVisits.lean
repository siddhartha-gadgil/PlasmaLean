/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossJoinSlot

/-! # Every marked segment is counted exactly once in intensity -/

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

def visits (P : Measure (Trail Z Y)) := Measure.sum (fun n => slot n P)

theorem sum_increment (Q : Measure (Trial Z Y)) :
    Measure.sum (fun n => increment n Q) = Q.snd.fst := by
  have d : Pairwise (Function.onFun Disjoint (count Z Y)) := by
    intro i j h
    exact disjoint_left.mpr fun p a b => h
      ((show i = length p.1 from a).trans (show j = length p.1 from b).symm)
  have b : (⋃ n, count Z Y n) = univ :=
    eq_univ_of_forall fun p => mem_iUnion.mpr ⟨length p.1,rfl⟩
  have w := Measure.restrict_iUnion (μ:=Q) d count_meas
  rw [b,Measure.restrict_univ] at w
  have k := congrArg (Measure.map (fun p : Trial Z Y => p.2.1)) w
  rw [Measure.map_sum measurable_snd.fst.aemeasurable] at k
  rw [Measure.fst,Measure.snd,Measure.map_map measurable_fst measurable_snd]
  exact k.symm

variable [IsMarkovKernel K]

theorem Process.slot (p : Process μ s e α β χ y₀ K P) (n : ℕ) :
    Join.slot n (done e K P) = increment n (draw K P) := by
  let := p.finite
  have b := congrArg (Join.slot n) p.balance
  rw [slot_add,slot_add,slot_seed,zero_add,slot_extend n p.finish,draw_history] at b
  exact (Measure.add_right_inj _ _ _).mp b

theorem Process.visits (p : Process μ s e α β χ y₀ K P) :
    Join.visits (done e K P) = μ := by
  simp only [Join.visits,p.slot,sum_increment,p.uses]

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric.Gross.Join
