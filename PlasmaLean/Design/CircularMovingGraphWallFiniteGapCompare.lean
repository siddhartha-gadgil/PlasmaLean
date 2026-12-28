/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteGapBounds

/-! # A pointwise lower comparison for a moving vacuum minimizer -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist
open Metric

open PhaseData
open CoilControl CoilControl.SmoothBoundary
open Fields.QSRank
open scoped RealInnerProductSpace
namespace GraphMetric

open CurvedFace Frequency
open scoped ContDiff

namespace WallPath
namespace Nonlinear

namespace Gap

open Material WallVacuum

variable {D W : Set Space} {B Y V X Z : Space → Space}
    {R : ℝ → Space ≃ₜ Space} {t s : ℝ} {x : Space} {I : Set ℝ}

variable {a b : Space} {L r m : ℝ}

theorem Bounded.change (h : Bounded R I D L)
    (c : ContDiff ℝ 2 (fun z : ℝ × Space => R z.1 z.2))
    (p : Positive R I D) (k : Convex ℝ I) (ht : t ∈ I) (hs : s ∈ I)
    (hx : x ∈ closure D) (a b : Space) :
    |form R s x a b - form R t x a b| ≤ L * (‖a‖*‖b‖) * |s-t| := by
  have u := fun r hr => derivative c (p r hr x hx) a b
  exact Convex.norm_image_sub_le_of_norm_deriv_le
    (f:=fun r => form R r x a b) (fun r hr => (u r hr).differentiableAt)
    (fun r hr => by rw [(u r hr).deriv]; exact h r hr x hx a b) k ht hs

private theorem absorb {r u v y z d : ℝ} (hm : 0 < m)
    (h : |v-u| ≤ L * (y*z) * |d|) (low : m*z^2 ≤ r) :
    2*u ≤ 2*v+r + (L^2/m*d^2)*y^2 := by
  have e := mul_le_mul_of_nonneg_left (abs_le.mp h).1 hm.le
  apply le_of_mul_le_mul_left _ hm
  have eq : m * ((L^2/m*d^2)*y^2) = L^2*d^2*y^2 := by field_simp
  have diff := sq_nonneg (m*z-L*y*|d|)
  rw [sub_sq,mul_pow,mul_pow,mul_pow,sq_abs] at diff
  linarith only [e,mul_le_mul_of_nonneg_left low hm.le,eq,diff]

theorem compare (h : Bounded R I D L)
    (c : ContDiff ℝ 2 (fun z : ℝ × Space => R z.1 z.2))
    (p : Positive R I D) (k : Convex ℝ I) (ht : t ∈ I) (hs : s ∈ I)
    (hx : x ∈ closure D) (hm : 0 < m)
    (low : ∀ a, m*‖a‖^2 ≤ form R s x a a) (a b : Space) :
    form R s x a a + 2*form R t x a (b-a) ≤
      form R s x b b + (L^2/m*(s-t)^2)*‖a‖^2 := by
  rw [expand R s x a b]
  linarith only [absorb hm (h.change c p k ht hs hx a (b-a)) (low (b-a))]

end Gap
end Nonlinear
end WallPath
end GraphMetric
end Persist
end PlasmaLean.Circular.Construction.Flow
