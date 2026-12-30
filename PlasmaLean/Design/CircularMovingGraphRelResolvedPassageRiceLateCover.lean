/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedPassageRiceLateSeen

/-! # Bounded overlap on a uniform time mesh -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace
open Layer Flight.Species Kernel
namespace Matched.Resolved

open Rel.Mild Mild.Pulse Spatial Cuts MaxwellGroup
open scoped Classical Interval
namespace Orbit
open Gross.Tree.Kinetic
open Bath.Burn.Retain

open Gross Gross.Tree Transition
open Rel.Mild.Column.Change Rel.Mild.Column.Change.Harmonic
namespace Magnetic.Passage.Rice.Wait
open Magnetic.Rapid

variable {W D U : Set Space} {y : SI.System W} {i : Fin 4}
    {B : Space → Space} {k : Collar B} {ℓ r P V t L : ℝ} {s : Phase}

variable {m : Mask k} {C : ℝ}

open MeasureTheory.Measure

variable {Δ : ℝ} {A : Set Space}

/-- No instant is charged more than nine times, including both closed ends. -/
theorem nine (p : 0 < Δ) (J : Finset ℕ) (z : ℝ) :
    (J.filter (fun n : ℕ => |z-n*Δ| ≤ 4*Δ)).card ≤ 9 := by
  let F := J.filter (fun n : ℕ => |z-n*Δ| ≤ 4*Δ)
  change F.card ≤ 9
  rcases F.eq_empty_or_nonempty with h|h
  · simp [h]
  let a := F.min' h
  have c (n : ℕ) (l : n ∈ F) := abs_le.mp (Finset.mem_filter.mp l).2
  have u : F ⊆ Finset.Icc a (a+8) := by
    intro n l
    refine Finset.mem_Icc.mpr ⟨Finset.min'_le _ _ l,?_⟩
    have b : (n:ℝ) ≤ a+8 := by
      apply le_of_mul_le_mul_right _ p
      linarith only [(c n l).1, (c a (Finset.min'_mem F h)).2]
    exact_mod_cast b
  exact (Finset.card_le_card u).trans (by rw [Nat.card_Icc]; omega)

theorem point (p : 0 < Δ) (J : Finset ℕ) (s : Phase) :
    ∑ n ∈ J, (slab A Δ (n*Δ)).indicator (fun _ => (1:ℝ)) s ≤
      {s : Phase | s.2.1 ∈ A}.indicator (fun _ => (9:ℝ)) s := by
  by_cases m : s.2.1 ∈ A
  · have u := nine p J s.1
    simp only [Set.indicator,mem_ofPred_eq,slab,m,and_true,ite_true,← Finset.sum_filter,
      Finset.sum_const,nsmul_eq_mul,mul_one]
    exact_mod_cast u
  simp [Set.indicator,slab,m]

theorem sum_charge {μ : Measure Phase} [IsFiniteMeasure μ]
    (q : MeasurableSet A) (p : 0 < Δ) (J : Finset ℕ) :
    ∑ n ∈ J, μ.real (slab A Δ (n*Δ)) ≤ μ.real {s : Phase | s.2.1 ∈ A} * 9 := by
  have g : MeasurableSet {s : Phase | s.2.1 ∈ A} := q.preimage measurable_snd.fst
  have l (n : ℕ) (_ : n ∈ J) :=
    (integrable_const (μ:=μ) (1:ℝ)).indicator (slab_meas (b:=n*Δ) (Δ:=Δ) q)
  have h := integral_mono (integrable_finsetSum J l)
    ((integrable_const (μ:=μ) (9:ℝ)).indicator g) (point p J)
  rw [integral_finsetSum _ l, integral_indicator g,setIntegral_const,smul_eq_mul] at h
  apply le_trans (le_of_eq ?_) h
  apply Finset.sum_congr rfl
  intro i _
  rw [integral_indicator (slab_meas q),setIntegral_const,smul_eq_mul,mul_one]

end Magnetic.Passage.Rice.Wait
end Orbit
end Matched.Resolved
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
