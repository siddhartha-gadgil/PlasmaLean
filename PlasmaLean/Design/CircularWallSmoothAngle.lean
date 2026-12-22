/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularWallCutMoments
import Mathlib.Geometry.Manifold.SmoothApprox

/-! # Smooth representatives of angular coordinates on a shell -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow

open Set Fields Real
open PolynomialField Vacuum Design.RationalStellarator Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist

open MeasureTheory

open Filter Topology
open scoped RealInnerProductSpace

theorem MatchedSeams.smooth_angle {Q : BoxPoint → Space} (m : MatchedSeams Q)
    (cq : ContDiff ℝ 1 Q) (nz : ∀ p ∈ cutBox 1, boxJac cartEquiv Q p ≠ 0)
    (θ : BoxPoint → ℝ) (hc : Angles (fun p => cos (θ p))) (hs : Angles (fun p => sin (θ p)))
    (ct : ContDiff ℝ 1 θ) :
    ∃ a b : Space → ℝ, ContDiff ℝ 2 a ∧ ContDiff ℝ 2 b ∧
      ∀ p ∈ cutBox 1, 0 < a (Q p)*cos (θ p) + b (Q p)*sin (θ p) := by
  have approx {u : BoxPoint → ℝ} (ang : Angles u) (cu : ContDiff ℝ 1 u) :
      ∃ a : Space → ℝ, ContDiff ℝ 2 a ∧ ∀ p ∈ cutBox 1, |a (Q p)-u p| < 1/4 := by
    obtain ⟨f,e,loc⟩ := m.descend (fun _ _ => cq.contDiffAt) nz ang (fun _ _ => cu.contDiffAt)
    obtain ⟨g,cg,_,eq⟩ := test_extension ((compact_cutBox 1).image cq.continuous) f loc
    obtain ⟨a,ca,d,_⟩ := cg.continuous.exists_contDiff_approx 2
      (ε := fun _ => 1/4) continuous_const (fun _ => by norm_num)
    refine ⟨a,ca,?_⟩
    intro p hp
    simpa only [Real.dist_eq,eq (mem_image_of_mem Q hp),e p hp] using d (Q p)
  obtain ⟨a,ca,da⟩ := approx hc ct.cos
  obtain ⟨b,cb,db⟩ := approx hs ct.sin
  refine ⟨a,b,ca,cb,?_⟩
  intro p hp
  have lower {x y : ℝ} (e : |x-y| < 1/4) (u : |y| ≤ 1) : y^2 - 1/4 < x*y := by
    have b := mul_lt_mul_of_lt_of_le_of_nonneg_of_pos e u (abs_nonneg _) (by norm_num)
    rw [← abs_mul] at b
    linarith [(abs_lt.mp b).1]
  linarith [lower (da p hp) (abs_cos_le_one _),lower (db p hp) (abs_sin_le_one _),
    sin_sq_add_cos_sq (θ p)]

end Persist

end PlasmaLean.Circular.Construction.Flow
