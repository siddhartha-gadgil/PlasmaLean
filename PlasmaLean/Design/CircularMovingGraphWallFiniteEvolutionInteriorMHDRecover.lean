/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionInteriorMHDSolenoidal

/-! # The unmodified Eulerian system on the protected inner ball -/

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

namespace Interior.MHD

open Hyperbolic

variable {μ p ρ γ T t R : ℝ} {a x : Space}
    {χ : Space → ℝ} {B V : Space → Space} {u : ℝ → Profile Index}
    {I : Set ℝ} {Ω : Set Space}

/-- The full Eulerian equations, with the solenoidal constraint. The
extended Cauchy data need not be divergence-free beyond the ball. -/
theorem recover {f : Profile Index} (gas : Gas μ p ρ γ) (r : 0 < R)
    (o : 0 < T) (s : Solves (matrix μ p ρ γ χ) f T u)
    (c : ContDiff ℝ ∞ χ) (k : HasCompactSupport χ)
    (m : ∀ x ∈ closedBall a (4*R), χ x = 1)
    (b : ∀ x ∈ closedBall a (4*R), ContDiffAt ℝ 2 B x)
    (d : ∀ x ∈ closedBall a (4*R), fieldCurl B x = 0)
    (z : ∀ x ∈ closedBall a (4*R), fieldDiv B x = 0)
    (init : EqOn f (launch V B) (closedBall a (4*R))) (l : tsupport V ⊆ ball a R) :
    ∃ τ ∈ Ioo 0 T, System (ball a (3*R)) (Icc 0 τ) B μ p ρ γ (N u) (U u) (G u) ∧
      LocalVelocity (ball a (3*R)) (closedBall a (2*R)) (Icc 0 τ) (U u) ∧
      EqOn (U u 0) V (ball a (3*R)) := by
  obtain ⟨τ,oτ,v,e⟩ := collar gas r o s c k m b d init l
  let Ω := ball a (3*R)
  let I := Icc 0 τ
  have j : Ω ⊆ closedBall a (4*R) :=
    (ball_subset_ball (by linarith : 3*R ≤ 4*R)).trans ball_subset_closedBall
  have p (t) (ht : t ∈ I) : |t| < T := by rw [abs_of_nonneg ht.1]; exact ht.2.trans_lt oτ.2
  have g (t) (ht : t ∈ I) (x : Space) := s.smooth _ (p t ht) x
  have a (t) (ht : t ∈ I) (x : Space) := Cone.actual s (p t ht) x
  have zero : EqOn (G u 0) B Ω := by
    intro x hx
    rw [G,s.initial,init (j hx)]
    rfl
  have g₀ (x : Space) (hx : x ∈ Ω) : fieldDiv (G u 0) x = 0 := by
    rw [fieldDiv,(zero.eventuallyEq_of_mem (v.op.mem_nhds hx)).fderiv_eq]
    exact z _ (j hx)
  have law (t) (ht : t ∈ I) (x : Space) (hx : x ∈ Ω) :=
    induction gas (m _ (j hx)) (g _ ht x) (a _ ht x)
  refine ⟨τ,oτ,?_,v,?_⟩
  · obtain ⟨S,P,h,f⟩ := v.flow isCompact_Icc
    refine ⟨fun x hx => ⟨?_,zero hx⟩,fun t ht x _ =>
      (smooth_N (g _ ht x)).differentiableAt (by norm_num),fun t ht x _ =>
      (smooth_U (g _ ht x)).differentiableAt (by norm_num),fun t ht x _ =>
      (smooth_G (g _ ht x)).differentiableAt (by norm_num),?_,?_,?_,
      fun t ht x hx => mass gas (m _ (j hx)) (g _ ht x) (a _ ht x) (e _ ht _ hx),law,
      fun t ht x hx => momentum gas (m _ (j hx)) (g _ ht x) (a _ ht x) (e _ ht _ hx)⟩
    · rw [N,s.initial,init (j hx)]
      exact number_pack _ _ _
    · intro t ht x hx
      have y : ContDiffAt ℝ 1 (N u t) x :=
        ((smooth_N (g _ ht x)).of_le (by norm_num)).comp x
          (contDiffAt_const.prodMk contDiffAt_id)
      have n : 0 < N u t x := by rw [N,← clip_eq (e _ ht _ hx)]; exact clip_pos _
      exact (contDiffAt_const.mul (y.rpow contDiffAt_const n.ne')).contDiffWithinAt
    · intro t ht x _
      exact (((smooth_G (g _ ht x)).of_le (by norm_num)).comp x
        (contDiffAt_const.prodMk contDiffAt_id)).contDiffWithinAt
    exact fun _ ht _ hx => Solenoidal.propagate
      (fun t jt x _ => smooth_U (g _ jt x)) (fun t jt x _ => smooth_G (g _ jt x))
      law h f (convex_Icc _ _) (left_mem_Icc.mpr oτ.1.le) g₀ ht hx
  intro x hx
  rw [U,s.initial,init (j hx)]
  rfl

end Interior.MHD

end Evolution

end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
