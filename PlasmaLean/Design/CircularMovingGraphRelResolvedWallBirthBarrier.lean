/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
public import PlasmaLean.Design.CircularMovingGraphRelMatchedKernel

/-! # Smooth spatial barriers separating a compact initial population from a target -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal ContDiff RealInnerProductSpace

namespace Matched
namespace Resolved
namespace WallBirth

structure Barrier (K : Set Space) (χ : Space → ℝ) (M : ℝ) : Prop where
  smooth : ContDiff ℝ ∞ χ
  range : ∀ x, χ x ∈ Icc (0:ℝ) 1
  zero : ∀ x ∈ K, χ =ᶠ[𝓝 x] 0
  grad : ∀ x, ‖fderiv ℝ χ x‖ ≤ M
  hess : ∀ x, ‖fderiv ℝ (fderiv ℝ χ) x‖ ≤ M
  flat : HasCompactSupport (1-χ)

variable {K U : Set Space} {χ : Space → ℝ} {M N : ℝ}

theorem Barrier.mono (b : Barrier K χ M) (n : M ≤ N) :
    Barrier K χ N :=
  ⟨b.smooth,b.range,b.zero,fun x => (b.grad x).trans n,
    fun x => (b.hess x).trans n,b.flat⟩

theorem Barrier.disjoint (b : Barrier K χ M) :
    Disjoint K (tsupport χ) :=
  Set.disjoint_left.mpr fun _ h => notMem_tsupport_iff_eventuallyEq.mpr (b.zero _ h)

theorem Barrier.grad_zero (b : Barrier K χ M) {x : Space} (m : x ∈ K) :
    fderiv ℝ χ x = 0 := by
  rw [(b.zero x m).fderiv_eq (𝕜:=ℝ)]
  simp

theorem Barrier.hess_zero (b : Barrier K χ M) {x : Space} (m : x ∈ K) :
    fderiv ℝ (fderiv ℝ χ) x = 0 := by
  rw [((b.zero x m).fderiv (𝕜:=ℝ)).fderiv_eq (𝕜:=ℝ)]
  simp

theorem smooth_barrier (k : IsCompact K) (u : IsClosed U) (m : Disjoint K U) :
    ∃ M > (0:ℝ), ∃ χ, Barrier K χ M ∧ (∀ x ∈ U, χ =ᶠ[𝓝 x] 1) := by
  obtain ⟨ψ,c,g,h,q,t⟩ := k.exists_contDiff_cutoff_eventuallyEq_one u.isOpen_compl
    (Set.subset_compl_iff_disjoint_right.mpr m)
  let χ := fun x => 1-ψ x
  have s := (contDiff_infty_iff_fderiv.mp c).2
  have b := (contDiff_infty_iff_fderiv.mp s).2
  obtain ⟨R,r⟩ := s.continuous.bounded_above_of_compact_support (q.fderiv ℝ)
  obtain ⟨T,z⟩ := b.continuous.bounded_above_of_compact_support ((q.fderiv ℝ).fderiv ℝ)
  have e : fderiv ℝ χ = -fderiv ℝ ψ := funext (fun _ => fderiv_const_sub _)
  refine ⟨max 1 (max R T),zero_lt_one.trans_le (le_max_left _ _),χ,
    ⟨contDiff_const.sub c,?_,?_,?_,?_,?_⟩,?_⟩
  · intro x
    have a := g (mem_range_self x)
    exact ⟨sub_nonneg.mpr a.2,sub_le_self _ a.1⟩
  · intro x i
    filter_upwards [h x i] with y j
    simp only [χ,j,sub_self,Pi.zero_apply]
  · intro x
    rw [e,Pi.neg_apply,norm_neg]
    exact (r x).trans ((le_max_left _ _).trans (le_max_right _ _))
  · intro x
    rw [e,fderiv_neg]
    refine (norm_neg (fderiv ℝ (fderiv ℝ ψ) x)).trans_le ?_
    exact (z x).trans ((le_max_right _ _).trans (le_max_right _ _))
  · change HasCompactSupport (1 - (1 - ψ))
    rwa [sub_sub_cancel]
  intro x i
  have l : ψ =ᶠ[𝓝 x] 0 :=
    notMem_tsupport_iff_eventuallyEq.mp (fun a => t a i)
  filter_upwards [l] with y j
  exact sub_eq_self.mpr j


theorem barriers (k : IsCompact K) (u : IsClosed U) (m : Disjoint K U) :
    ∃ M > (0:ℝ), ∃ χ₁ χ₂ : Space → ℝ, Barrier K χ₁ M ∧ Barrier K χ₂ M ∧
      (∀ x ∈ U, χ₂ =ᶠ[𝓝 x] 1) ∧ (∀ x ∈ tsupport χ₂, χ₁ =ᶠ[𝓝 x] 1) := by
  obtain ⟨M,p,χ₂,b,a⟩ := smooth_barrier k u m
  obtain ⟨N,_,χ₁,c,e⟩ := smooth_barrier k (isClosed_tsupport _) b.disjoint
  exact ⟨max M N,p.trans_le (le_max_left _ _),χ₁,χ₂,c.mono (le_max_right _ _),
    b.mono (le_max_left _ _),a,e⟩

end WallBirth
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
