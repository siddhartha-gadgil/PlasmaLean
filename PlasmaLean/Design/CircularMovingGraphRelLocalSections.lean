/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelLocalCell

/-! # A finite family of momentum tests for every compact pair kernel -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel

open MeasureTheory Set PlasmaLean.Contract
open scoped NNReal

open Fields Real
open scoped RealInnerProductSpace

namespace Kernel

open Filter Topology Metric
open scoped ContDiff

namespace Local

/-- A continuous two-particle observable localized by the actual acceptance
windows. Only this fixed cap is used in the approximation argument. -/
structure PairTest (k : Space × Space → ℝ) : Prop where
  cont : Continuous k
  off : ∀ p, 62000 ≤ ‖p‖ → k p = 0

variable {k : Space × Space → ℝ} {μ : Measure Space} {M : ℝ}
    {g g' : Space → ℝ}

/-- All continuous tests of the physical pair multiplied by the channel
are localized, including the fixed scaling into physical units. -/
theorem scaledRate_test (c q : ℝ) {F : Space × Space → ℝ} (m : Continuous F) :
    PairTest (scaledRate c q * F) := by
  refine ⟨(continuous_const.mul (accepted_smooth c).continuous).mul m,?_⟩
  intro p hp
  have h : accepted c p = 0 := by
    by_contra nz
    exact (not_lt_of_ge hp) (accepted_cap nz)
  simp [scaledRate,h]

/-- The swapped kernel is localized on the same compact pair set. -/
theorem PairTest.flip (h : PairTest k) : PairTest (k ∘ Prod.swap) := by
  refine ⟨h.cont.comp continuous_swap,fun p hp => h.off p.swap ?_⟩
  simpa only [Prod.norm_def,Prod.fst_swap,Prod.snd_swap,max_comm] using hp

/-- Compactness of the pair support. -/
theorem PairTest.compact (h : PairTest k) : HasCompactSupport k := by
  apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 62000)
  intro p hp
  exact mem_closedBall_zero_iff.mpr (le_of_not_ge fun a => hp (h.off _ a))

/-- Boundedness used in applying Fubini to the compact test. -/
theorem PairTest.bounded (h : PairTest k) : ∃ C, BoundedPair k C := by
  obtain ⟨C,b⟩ := h.compact.exists_bound_of_continuous h.cont
  exact ⟨C,h.cont.measurable,b⟩

/-- A section at fixed incoming momentum is an ordinary compact test. -/
theorem PairTest.section_test (h : PairTest k) (x : Space) :
    Continuous (fun y => k (x,y)) ∧ HasCompactSupport (fun y => k (x,y)) := by
  refine ⟨h.cont.comp (continuous_const.prodMk continuous_id),?_⟩
  apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 62000)
  intro p hp
  refine mem_closedBall_zero_iff.mpr (le_of_not_ge fun a => hp (h.off (x,p) ?_))
  rw [Prod.norm_def]
  exact le_max_of_le_right a

/-- Uniform continuity of a hazard in its incident momentum at any fixed
bound for the L¹ mass of the other species. -/
theorem PairTest.hazard_section (h : PairTest k) (j : Integrable g μ)
    (b : normOne μ g ≤ M) {x y : Space} {ε : ℝ} (pe : 0 < ε)
    (a : ∀ z, ‖k (x,z) - k (y,z)‖ ≤ ε) :
    dist (hazard μ k g x) (hazard μ k g y) ≤ ε * M := by
  obtain ⟨_,r⟩ := h.bounded
  rw [dist_eq_norm,hazard,hazard,← integral_sub (r.slice j x) (r.slice j y)]
  refine (norm_integral_le_integral_norm _).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left b pe.le)
  rw [normOne,← integral_const_mul]
  refine integral_mono ((r.slice j x).sub (r.slice j y)).norm (j.norm.const_mul _) ?_
  intro z
  simp only [← sub_mul,norm_mul]
  exact mul_le_mul_of_nonneg_right (a z) (norm_nonneg _)

/-- A finite sum of fixed moment discrepancies controls the entire hazard
discrepancy, up to an arbitrarily small mass-dependent constant. -/
theorem PairTest.finite_sections (h : PairTest k) {ε : ℝ} (pe : 0 < ε) :
    ∃ s : Finset Space, ∀ {g g' : Space → ℝ}, Integrable g μ → Integrable g' μ →
      normOne μ g ≤ M → normOne μ g' ≤ M →
      ∀ x, ‖hazard μ k g x - hazard μ k g' x‖ ≤
        ε*M + ε*M + ∑ y ∈ s, ‖hazard μ k g y - hazard μ k g' y‖ := by
  have u := h.compact.uniformContinuous_of_continuous h.cont
  obtain ⟨δ,pd,d⟩ := Metric.uniformContinuous_iff.mp u ε pe
  obtain ⟨s,_,fin,cov⟩ := (isCompact_closedBall (0:Space) 62000).finite_cover_balls pd
  refine ⟨fin.toFinset,?_⟩
  intro g g' i j b b' x
  by_cases hx : x ∈ closedBall (0:Space) 62000
  · obtain ⟨y,hy,near⟩ := mem_iUnion₂.mp (cov hx)
    have w (z : Space) : ‖k (x,z) - k (y,z)‖ ≤ ε := by
      rw [← dist_eq_norm]
      have near' : dist (x,z) (y,z) < δ := by
        rw [Prod.dist_eq]
        exact max_lt (mem_ball.mp near) (by simpa using pd)
      exact (d near').le
    rw [← dist_eq_norm]
    refine (dist_triangle4_right _ _ (hazard μ k g y) (hazard μ k g' y)).trans
      (add_le_add (add_le_add (h.hazard_section i b pe w)
        (h.hazard_section j b' pe w)) ?_)
    rw [dist_eq_norm]
    exact Finset.single_le_sum
      (f := fun z => ‖hazard μ k g z - hazard μ k g' z‖)
      (fun _ _ => norm_nonneg _) (fin.mem_toFinset.mpr hy)
  · have pos := (show 0 ≤ normOne μ g from integral_nonneg fun _ => norm_nonneg _).trans b
    have z (y : Space) : k (x,y) = 0 := by
      apply h.off
      rw [Prod.norm_def]
      exact le_max_of_le_left (not_le.mp (mt mem_closedBall_zero_iff.mpr hx)).le
    simp only [hazard,z,zero_mul,integral_zero,sub_self,norm_zero]
    positivity

end Local

end Kernel

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel
