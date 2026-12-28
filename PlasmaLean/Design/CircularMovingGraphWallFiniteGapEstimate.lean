/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteGapOptimizer

/-! # Integrated quadratic comparison of the minimizing fields -/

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

theorem difference (cp : IsCompact (closure D))
    (y : NullFlux D (Y-B)) (z : NullFlux D (Z-B)) : NullFlux D (Y-Z) := by
  have q : NullFlux D ((Y-B)-(Z-B)) := by
    refine ⟨y.mem.sub z.mem,?_⟩
    intro A f
    have a := (f.mem cp).mono_measure (Measure.restrict_mono subset_closure le_rfl)
    simp only [Pi.sub_apply (Y-B) (Z-B),inner_sub_left]
    rw [integral_sub (pair_int y.mem a) (pair_int z.mem a),y.test _ f,z.test _ f,sub_self]
  simpa only [sub_sub_sub_cancel_right] using q

theorem estimate (g : Side D B) (w : Chart W V (R t)) (ws : Chart W X (R s))
    (c : ContDiff ℝ 2 (fun z : ℝ × Space => R z.1 z.2))
    (p : Positive R I D) (k : Convex ℝ I) (ht : t ∈ I) (hs : s ∈ I)
    (hm : 0 < m) (low : ∀ x ∈ closure D, ∀ a, m*‖a‖^2 ≤ form R s x a a)
    (h : Bounded R I D L) (z : Optimizer D B R t Z) (y : Optimizer D B R s Y) :
    normSq D R Z s ≤ normSq D R Y s + (L^2/m * Load.energy D Z)*(s-t)^2 := by
  have d := difference g.cp y.null z.null
  have a := z.mem g
  have b := y.mem g
  have u := form_integrable g.cp g.md ws a a
  have v := (form_integrable g.cp g.md w a d.mem).const_mul 2
  have q := form_integrable g.cp g.md ws b b
  have r := (square_int a).const_mul (L^2/m*(s-t)^2)
  have e := setIntegral_mono_on (u.add v) (q.add r) g.md
    (fun x hx => compare h c p k ht hs (subset_closure hx) hm
      (low x (subset_closure hx)) (Z x) (Y x))
  simp only [Pi.add_apply] at e
  rw [integral_add u v,integral_add q r,integral_const_mul,z.stationary _ d,
    mul_zero,add_zero,integral_const_mul] at e
  unfold normSq Load.energy
  simpa only [mul_right_comm (L^2/m) ((s-t)^2)] using e

end Gap
end Nonlinear
end WallPath
end GraphMetric
end Persist
end PlasmaLean.Circular.Construction.Flow
