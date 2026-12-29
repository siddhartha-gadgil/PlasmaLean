/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionHomologyOuterLaunchLower

/-! # Recovering the quadratic price from the slope of the physical power -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist.GraphMetric
open Metric PhaseData CoilControl CoilControl.SmoothBoundary
open Fields.QSRank
open scoped RealInnerProductSpace ContDiff
open CurvedFace Frequency
namespace WallPath.Nonlinear

namespace Evolution

open Material WallVacuum

namespace Homology

open Hyperbolic Interior

namespace Outer

namespace LaunchTest

open Outer.Affine Outer.Slip

variable {R : ℝ → Space ≃ₜ Space} {D E W : Set Space}
    {s t r δ L M μ p q γ : ℝ} {V X B : Space → Space} {x : Space}

variable {φ : Space → ℝ} {f : ℝ → ℝ × Space}
variable {d : ℝ × Space}


theorem coefficient {I : Set ℝ} {P f : ℝ → ℝ} (hn : IsPreconnected I) (z : 0 ∈ I)
    (n : I.Nontrivial) (c : ContinuousAt f 0)
    (h : ∀ᶠ t in 𝓝[I] 0, HasDerivAt P (2*t*f t) t)
    (a : ∀ B < L, ∀ᶠ t in 𝓝 (0:ℝ), B*t^2 ≤ P t - P 0) : L ≤ f 0 := by
  by_contra! e
  obtain ⟨A,i,j⟩ := exists_between e
  obtain ⟨B,k,l⟩ := exists_between j
  obtain ⟨t,ht,nt⟩ := n.exists_ne 0
  have r : Tendsto (fun s : ℝ => s*t) (𝓝 0) (𝓝 0) := by
    have e : Continuous (fun s : ℝ => s*t) := continuous_id.mul continuous_const
    simpa only [zero_mul] using e.tendsto (0:ℝ)
  have y := r.eventually ((eventually_nhdsWithin_iff.mp h).and
    ((a B l).and (c.eventually (gt_mem_nhds i))))
  obtain ⟨δ,p,m⟩ := Metric.eventually_nhds_iff.mp y
  let u := min (δ/2) 1
  have b : 0 < u := lt_min (half_pos p) zero_lt_one
  have g (s) (hs : s ∈ Icc 0 u) := m (show dist s 0 < δ by
    rw [Real.dist_eq,sub_zero,abs_of_nonneg hs.1]
    exact hs.2.trans_lt ((min_le_left _ _).trans_lt (half_lt_self p)))
  let Q := fun x : ℝ => P (x*t) - A*(x*t)^2
  let R := fun x : ℝ => 2*x*t^2*(f (x*t)-A)
  have d (s) (hs : s ∈ Icc 0 u) : HasDerivAt Q (R s) s := by
    have u₁ := segment_mem hn z ht (show s ∈ Icc (0:ℝ) 1 from ⟨hs.1,hs.2.trans (min_le_right _ _)⟩)
    have t₁ := (hasDerivAt_id' s).mul_const t
    have t₂ := (((g _ hs).1 u₁).comp s t₁).sub ((t₁.pow 2).const_mul A)
    convert t₂ using 1
    · rfl
    unfold R
    ring
  obtain ⟨s,hs,w⟩ := exists_hasDerivAt_eq_slope Q R b
    (fun _ hx => (d _ hx).continuousAt.continuousWithinAt)
    (fun _ hx => d _ (Ioo_subset_Icc_self hx))
  have f₁ : R s < 0 := mul_neg_of_pos_of_neg
    (mul_pos (mul_pos (by norm_num) hs.1) (sq_pos_of_ne_zero nt))
    (sub_neg.mpr (g s (Ioo_subset_Icc_self hs)).2.2)
  have f₂ : 0 < Q u - Q 0 := by
    simp only [Q,zero_mul,zero_pow (by decide : 2 ≠ 0),mul_zero,sub_zero]
    linarith only [(g u (right_mem_Icc.mpr b.le)).2.1,
      mul_lt_mul_of_pos_right k (sq_pos_of_ne_zero (mul_ne_zero b.ne' nt))]
  exact f₁.not_ge (w.symm ▸ (div_pos f₂ (sub_pos.mpr b)).le)

end LaunchTest

end Outer

end Homology

end Evolution

end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
