/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularSequence

/-! # A uniform clock for six independently scaled angular orbits -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace

open Layer
namespace Matched

open Flight Flight.Species Kernel
open Rel.Mild Rel.Mild.Pulse
open RelJump
open scoped Classical
namespace Resolved.Angular

open Bath (Turn turn angularFactor angularStep turnLinear)

/-- The actual momentum dependence is retained in the orbit. Only
the species multipliers vary. -/
def six (α : Fin 6 → ℝ) := max (1+α 0+α 2) ‖α‖

theorem six_le (α : Fin 6 → ℝ) : 1+α 0+α 2 ≤ six α := le_max_left ..

theorem six_one {α : Fin 6 → ℝ} (p : ∀ i, 0 ≤ α i) : 1 ≤ six α :=
  ((le_add_of_nonneg_right (p 0)).trans (le_add_of_nonneg_right (p 2))).trans (six_le _)

theorem six_slot (α : Fin 6 → ℝ) (i : Fin 6) : α i ≤ six α :=
  ((le_abs_self _).trans (norm_le_pi_norm α i)).trans (le_max_right ..)

theorem Bound.separate {f : Phase → ℝ} {b : ℝ} (F : Fin 6 → Phase → ℝ)
    (k : ∀ i, Bound (F i) (b/6)) (j : ∀ z, f z = F z.2.1 z) : Bound f b := by
  have m (i : Fin 6) : MeasurableSet {z : Phase | z.2.1 = i} :=
    (measurable_fst.comp measurable_snd) (measurableSet_singleton i)
  let G := fun i => {z : Phase | z.2.1 = i}.indicator (F i)
  have l (i : Fin 6) : Bound (G i) (b/6) := by
    refine Bound.of_eLpNorm ((k i).mem.indicator (m i).nullMeasurableSet) ?_ (k i).nonneg
    exact (eLpNorm_indicator_le _ (m i).nullMeasurableSet).trans (k i).eLp
  have q (s : Finset (Fin 6)) : Bound (∑ i ∈ s, G i) (s.card*(b/6)) := by
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty, Finset.card_empty, Nat.cast_zero, zero_mul]
      exact ⟨MemLp.zero, by simp [size]⟩
    | @insert i s h u =>
      rw [Finset.sum_insert h,Finset.card_insert_of_notMem h,Nat.cast_add,Nat.cast_one,
        add_mul,one_mul,add_comm ((s.card:ℝ)*(b/6))]
      exact (l i).add u
  have eq : f = ∑ i, G i := by
    funext z
    rw [Finset.sum_apply,j,Finset.sum_eq_single z.2.1]
    · exact (indicator_of_mem (show z ∈ {y : Phase | y.2.1 = z.2.1} from rfl) _).symm
    · exact fun i _ h => indicator_of_notMem
        (show z ∉ {y : Phase | y.2.1 = i} from Ne.symm h) _
    · simp
  rw [eq]
  convert q Finset.univ using 1
  norm_num
  ring

end Resolved.Angular

end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
