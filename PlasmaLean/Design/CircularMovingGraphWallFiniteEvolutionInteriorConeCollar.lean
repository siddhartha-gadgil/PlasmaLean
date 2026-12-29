/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionInteriorConeSolutions

/-! # A single undisturbed collar for a short pulse -/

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

namespace Interior

namespace Cone

open TauCeti TauCeti.SymmetricHyperbolic

open Matrix Hyperbolic

variable {ι : Type} [Fintype ι]
    {M : Option (Fin 3) → ℝ × Space → Matrix ι ι ℝ}
    {u : ℝ × Space → ι → ℝ}
    {z : ℝ × Space}

variable {A : Coeff ι} {ν : ι → (ι → ℝ) → ℝ}
    {v : ℝ × Space → ι → ℝ} {S : Set (ℝ × Space)} {K : Set Space}
    {T t : ℝ} {x : Space}

variable {a : Space} {R : ℝ}

theorem between {y : Space} (m : y ∈ ball a (3*R))
    (n : y ∉ closedBall a (2*R)) (q : x ∈ closedBall y R) :
    x ∈ closedBall a (4*R) ∧ x ∉ ball a R := by
  rw [mem_ball] at m
  rw [mem_closedBall] at n q
  rw [mem_closedBall,mem_ball]
  rw [dist_comm x y] at q
  constructor
  · linarith [dist_triangle a y x,dist_comm a y,dist_comm a x]
  linarith [dist_triangle y x a]

/-- Initial support in the ball of radius R leaves an undisturbed
collar out to radius 3R for an entire short interval. The outer radius
4R is only used to define a compact region for comparison. -/
theorem collar {f : Profile ι} {w : ℝ → Profile ι}
    (h : Symmetric A ν) (s : Solves A f T w) (p : 0 < T) (q : 0 < R)
    (b : ∀ z ∈ Icc 0 (T/2) ×ˢ closedBall a (4*R), ContDiffAt ℝ 2 v z)
    (g : ∀ z ∈ Icc 0 (T/2) ×ˢ closedBall a (4*R), At A v z)
    (m : ∀ x ∈ closedBall a (4*R), x ∉ ball a R → f x = v (0,x)) :
    ∃ τ ∈ Ioo 0 T, ∀ t ∈ Icc 0 τ, ∀ y ∈ ball a (3*R),
      y ∉ closedBall a (2*R) → w t y = v (t,y) := by
  obtain ⟨c,d,r⟩ := domain h s (half_lt_self p) (isCompact_closedBall _ _) b g
  let τ := min (T/2) (R/(c+1))
  have e : 0 < τ := by unfold τ; positivity
  refine ⟨τ,⟨e,(min_le_left _ _).trans_lt (half_lt_self p)⟩,?_⟩
  intro t ht y hy h
  have z : t ∈ Icc 0 (T/2) := ⟨ht.1,ht.2.trans (min_le_left _ _)⟩
  have j : c*t < R := by
    have u := (le_div_iff₀ (by positivity : 0 < c+1)).mp (min_le_right (T/2) (R/(c+1)))
    have l := mul_le_mul_of_nonneg_left ht.2 d
    change τ * (c+1) ≤ R at u
    nlinarith
  exact r (y := y) (R := R) (fun _ hx => (between hy h hx).1)
    (fun x hx => m _ (between hy h hx).1 (between hy h hx).2) t z y
    (by simpa using j)

end Cone

end Interior

end Evolution

end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
