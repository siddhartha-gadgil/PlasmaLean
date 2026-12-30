/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Theory.Fields.QSBallEstimate
public import PlasmaLean.Design.CircularMovingGraphRelMatchedRayDomain

/-! # Testing a weak compact stress against translations and rotations -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace

open Layer
namespace Matched

namespace Ray
open Vacuum QSRank


variable {f : Space → Space} {S : Space → Space → Space}

theorem remove_cutoff (h : Load f) {Y : Space → Space} (k : HasCompactSupport Y)
    (v : Space) (weak : ∀ ψ : Space → ℝ, ContDiff ℝ 1 ψ → HasCompactSupport ψ →
      (∫ y, ⟪f y,v⟫ * ψ y) + (∫ y, ⟪Y y,gradient ψ y⟫) = 0)
    (g : Space → ℝ) (d : ContDiff ℝ 1 g) :
    (∫ y, ⟪f y,v⟫ * g y) + (∫ y, ⟪Y y,gradient g y⟫) = 0 := by
  obtain ⟨r,s⟩ := (h.compact.isCompact.union k.isCompact).isBounded.subset_ball 0
  let b : ContDiffBump (0:Space) := ⟨max r 1,max r 1+1,lt_max_of_lt_right zero_lt_one,
    lt_add_one _⟩
  have e {y : Space} (hy : y ∈ tsupport f ∪ tsupport Y) :
      (fun x => b x * g x) =ᶠ[𝓝 y] g := by
    filter_upwards [isOpen_ball.mem_nhds (s hy)] with z hz
    have q : z ∈ closedBall (0:Space) b.rIn :=
      mem_closedBall.mpr ((mem_ball.mp hz).le.trans (le_max_left _ _))
    rw [b.one_of_mem_closedBall q,one_mul]
  have t : HasCompactSupport (fun x => b x * g x) :=
    hasCompactSupport_of_vanish b.hasCompactSupport.isCompact
      (fun y hy => by rw [image_eq_zero_of_notMem_tsupport hy,zero_mul])
  have a (y : Space) : ⟪f y,v⟫ * (b y * g y) = ⟪f y,v⟫ * g y := by
    by_cases n : y ∈ tsupport f
    · exact congrArg (⟪f y,v⟫ * ·) (e (Or.inl n)).eq_of_nhds
    · simp [image_eq_zero_of_notMem_tsupport n]
  have u (y : Space) : ⟪Y y,gradient (fun z => b z * g z) y⟫ = ⟪Y y,gradient g y⟫ := by
    by_cases n : y ∈ tsupport Y
    · rw [(e (Or.inr n)).gradient_eq]
    · simp [image_eq_zero_of_notMem_tsupport n]
  have q := weak _ (b.contDiff.mul d) t
  simp_rw [a,u] at q
  exact q

/-- Only the weak divergence equation against compact scalar tests
is required. The compact stress may have jumps. -/
theorem balanced_of_weak (h : Load f) (i : ∀ v, Integrable (fun y => S y v))
    (k : ∀ v, HasCompactSupport (fun y => S y v))
    (sym : ∀ y v w, ⟪S y v,w⟫ = ⟪v,S y w⟫)
    (weak : ∀ (v : Space) (ψ : Space → ℝ), ContDiff ℝ 1 ψ → HasCompactSupport ψ →
      (∫ y, ⟪f y,v⟫ * ψ y) + (∫ y, ⟪S y v,gradient ψ y⟫) = 0) :
    Balanced f := by
  have t (v : Space) := remove_cutoff h (k v) v (weak v)
  refine ⟨h.smooth,h.compact,?_,?_⟩
  · apply ext_inner_left ℝ
    intro v
    have q := t v (Function.const Space 1) contDiff_const
    simp only [gradient_const,inner_zero_right,integral_zero,add_zero,
      Function.const_apply,mul_one] at q
    rw [inner_zero_right,← integral_inner h.integrable]
    simpa only [real_inner_comm v] using q
  · have e (v : Space) : moment f v = -(∫ y, S y v) := by
      apply ext_inner_left ℝ
      intro w
      let T := innerSL ℝ w
      have q := t v T T.contDiff
      have p (y : Space) : ⟪S y v,gradient T y⟫ = ⟪w,S y v⟫ := by
        rw [inner_gradient_right,T.hasFDerivAt.fderiv]
        simp [T]
      simp_rw [p] at q
      rw [moment,inner_neg_right,← integral_inner (h.integrable_moment v),
        ← integral_inner (i v)]
      simp_rw [real_inner_smul_right]
      exact eq_neg_of_add_eq_zero_left q
    intro v w
    rw [e,e,inner_neg_left,inner_neg_right,inner_exchange (i v) (i w)
      (fun y => sym y v w)]

end Ray

end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
