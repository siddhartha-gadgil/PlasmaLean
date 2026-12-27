/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelColumnLineCost
public import PlasmaLean.Design.CircularMovingGraphRelCapStopHit

/-! # A local electric budget for stopped planar flights -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild
open Fields MeasureTheory Set Filter Topology

open Metric Real
open scoped NNReal


open scoped Interval


open MaxwellGroup Flight Flight.Species
open scoped ENNReal

namespace Column

open Metric
open scoped RealInnerProductSpace ContDiff

def window (D : Field) (b : ℝ) : C(ℝ, C(↥(closedBall (0:Space) b), Space)) :=
  ContinuousMap.curry ⟨fun z => D.val z.1 z.2,
    D.cont.comp (continuous_fst.prodMk (continuous_subtypeVal.comp continuous_snd))⟩

def peak (D : Field) (b : ℝ) (s : ℝ) := ‖window D b s‖

theorem peak_cont (D : Field) (b : ℝ) : Continuous (peak D b) :=
  (window D b).continuous.norm

theorem peak_bound (D : Field) {b A s : ℝ} (p : 0 ≤ A)
    (l : ∀ x ∈ closedBall (0:Space) b, ‖D.val s x‖ ≤ A) :
    peak D b s ≤ A := (ContinuousMap.norm_le _ p).mpr (fun x => l x x.property)

theorem le_peak (D : Field) {b s : ℝ} {x : Space} (l : x ∈ closedBall (0:Space) b) :
    ‖D.val s x‖ ≤ peak D b s :=
  (window D b s).norm_coe_le_norm ⟨x,l⟩

def budget (q : Fin 6 → ℝ) (D : Field) (b P t : ℝ) :=
  P + ∫ s in (0:ℝ)..t, ‖q‖ * peak D b s

variable {q : Fin 6 → ℝ} {T P L b S : ℝ} {D : Field}

structure Stop (q : Fin 6 → ℝ) (D : Field) (b P T L S : ℝ) : Prop where
  pos : 0 < S
  le : S ≤ T
  before : ∀ t ∈ Ico 0 S, budget q D b P t < L
  endpt : budget q D b P S = L ∨ (S = T ∧ budget q D b P S < L)

theorem Stop.bound (w : Stop q D b P T L S) (t : ℝ) (ht : t ∈ Icc 0 S) :
    budget q D b P t ≤ L := by
  rcases ht.2.eq_or_lt with h|h
  · rw [h]
    exact w.endpt.elim Eq.le (fun h => h.2.le)
  exact (w.before t ⟨ht.1,h⟩).le

theorem stop (q : Fin 6 → ℝ) (D : Field) (b : ℝ) (pt : 0 < T) (lp : P < L) :
    ∃ S, Stop q D b P T L S := by
  let w := budget q D b P
  have c : Continuous w :=
    continuous_const.add (intervalIntegral.continuous_primitive
      (fun _ _ => ((peak_cont D b).const_mul ‖q‖).intervalIntegrable _ _) 0)
  have h₀ : w 0 ∈ Iio L := by simpa [w,budget] using lp
  by_cases h : ∃ t ∈ Icc 0 T, w t ∉ Iio L
  · obtain ⟨s,hs,ps,n,d,lt⟩ := isOpen_Iio.exists_first_exit
      (γ:=w) c.continuousOn h₀ h
    rw [closure_Iio] at d
    exact ⟨s,ps,hs.2,lt,Or.inl (le_antisymm d (le_of_not_gt n))⟩
  push Not at h
  exact ⟨T,pt,le_rfl,fun t ht => h t (Ico_subset_Icc_self ht),Or.inr ⟨rfl,h T ⟨pt.le,le_rfl⟩⟩⟩

end Column

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild
