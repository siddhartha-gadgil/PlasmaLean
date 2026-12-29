/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionHomologyOuterCell

/-! # Smooth relative radial scales along an arbitrary pulse segment -/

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

variable {R : ℝ → Space ≃ₜ Space} {D E W : Set Space}
    {s t r δ L M μ p q γ : ℝ} {V X B : Space → Space} {x : Space}


def window (δ : ℝ) := min (1/4) (δ/4)

theorem window_pos (p : 0 < δ) : 0 < window δ := lt_min (by norm_num) (by positivity)

theorem in_range (h : |s| < window δ) : s ∈ Ioo (-δ) δ := by
  have j := h.trans_le (min_le_right _ _ : window δ ≤ δ/4)
  exact abs_lt.mp (by linarith only [j,abs_nonneg s])

theorem ratio (h : |s| < window δ) (j : |t| < window δ) :
    (1+s)/(1+t)-1 ∈ Ioo (-δ) δ := by
  obtain ⟨l,k⟩ := lt_min_iff.mp h
  obtain ⟨d,e⟩ := lt_min_iff.mp j
  have p : 1/2 < 1+t := by linarith only [(abs_lt.mp d).1]
  have q : 0 < δ := by linarith only [k,abs_nonneg s]
  have b : 0 < 1+t := by linarith
  apply abs_lt.mp
  rw [show (1+s)/(1+t)-1 = (s-t)/(1+t) by field_simp; ring,
    abs_div,abs_of_pos b,div_lt_iff₀ b]
  linarith only [abs_sub s t,k,e,mul_lt_mul_of_pos_left p q]

theorem rescale {f : ℝ → ℝ} (c : ContDiff ℝ 2 f) (z : f 0 = 0)
    (h : ∀ t ∈ Icc (0:ℝ) 1, |f t| < window δ) :
    ∃ g : ℝ → ℝ, ContDiff ℝ 2 g ∧ g 0 = f 1 ∧ g 1 = 0 ∧
      ∀ t ∈ Icc 0 1, g t ∈ Ioo (-δ) δ ∧ (1 + g t) * (1 + f t) = 1 + f 1 := by
  obtain ⟨a,l,b,d⟩ := clip (by norm_num : (0:ℝ) < 1/2)
  have i (x) : 0 < 1 + a (f x) := by linarith only [(abs_le.mp (b (f x))).1]
  let g := fun x => (1 + f 1)/(1 + a (f x)) - 1
  have q (x) (hx : x ∈ Icc (0:ℝ) 1) : a (f x) = f x := by
    exact d (abs_lt.mp ((h x hx).trans_le ((min_le_left _ _ : window δ ≤ 1/4).trans
      (by norm_num))))
  have u := right_mem_Icc.mpr (zero_le_one : (0:ℝ) ≤ 1)
  have k (x) (hx : x ∈ Icc (0:ℝ) 1) : 0 < 1+f x := by rw [← q x hx]; exact i x
  refine ⟨g,(contDiff_const.div (contDiff_const.add (l.comp c))
    (fun x => (i x).ne')).sub contDiff_const,?_,?_,?_⟩
  · unfold g
    rw [q 0 (left_mem_Icc.mpr zero_le_one),z,add_zero,div_one]
    ring
  · unfold g
    rw [q 1 u,div_self (k 1 u).ne',sub_self]
  intro x hx
  unfold g
  rw [q x hx,add_sub_cancel,div_mul_cancel₀ _ (k x hx).ne']
  exact ⟨ratio (h _ u) (h _ hx),rfl⟩

end Outer

end Homology

end Evolution

end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
