/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionInteriorConeFreeze

/-! # Local Lipschitz control of the difference of nonlinear flux terms -/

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

/-- The tuple contains the state at which to evaluate A, the position,
the state at which to evaluate the symmetrizer, and the three spatial
derivatives of the comparison solution. -/
abbrev Inputs (ι : Type) := (ι → ℝ) × Space × (ι → ℝ) × (Fin 3 → ι → ℝ)

def inputs (u v w : ℝ × Space → ι → ℝ) (z : ℝ × Space) : Inputs ι :=
  (w z, z.2, u z, fun a => fderiv ℝ v z (direction (some a)))

def evaluate (A : Coeff ι) (ν : ι → (ι → ℝ) → ℝ) (b : Inputs ι) (i : ι) :=
  ν i b.2.2.1 * ∑ a, ∑ j, A a i j b.2.1 b.1 * b.2.2.2 a j

theorem inputs_regular {w : ℝ × Space → ι → ℝ} (a : ContDiffAt ℝ 2 u z)
    (b : ContDiffAt ℝ 2 v z) (c : ContDiffAt ℝ 2 w z) :
    ContDiffAt ℝ 1 (inputs u v w) z := by
  refine (c.of_le (by norm_num)).prodMk (contDiffAt_snd.prodMk
    ((a.of_le (by norm_num)).prodMk (contDiffAt_pi.mpr ?_)))
  exact fun i => (b.fderiv_right (by norm_num)).clm_apply contDiffAt_const

theorem evaluate_regular (h : Symmetric A ν) :
    ContDiff ℝ ∞ (evaluate A ν) := by
  apply contDiff_pi.mpr
  intro i
  have a : ContDiff ℝ ∞ (fun b : Inputs ι => b.2.2.1) := by fun_prop
  have b : ContDiff ℝ ∞ (fun b : Inputs ι => (b.2.1,b.1)) := by fun_prop
  refine ((h.metric i).comp a).mul (ContDiff.sum fun j _ =>
    ContDiff.sum fun l _ => ((h.smooth j i l).comp b).mul ?_)
  exact contDiff_pi.mp (contDiff_pi.mp
    (show ContDiff ℝ ∞ (fun b : Inputs ι => b.2.2.2) by fun_prop) j) l

/-- Only local coefficient regularity is needed. Both comparisons
are made on one compact ball in the space of input tuples. -/
theorem evaluate_difference (h : Symmetric A ν) (k : IsCompact S)
    (a : ∀ z ∈ S, ContDiffAt ℝ 2 u z)
    (b : ∀ z ∈ S, ContDiffAt ℝ 2 v z) :
    ∃ L : ℝ, ∀ z ∈ S, ‖evaluate A ν (inputs u v u z) - evaluate A ν (inputs u v v z)‖ ≤
      L * ‖u z - v z‖ := by
  have ca : ContinuousOn (inputs u v u) S := fun z hz =>
    (inputs_regular (a z hz) (b z hz) (a z hz)).continuousAt.continuousWithinAt
  have cb : ContinuousOn (inputs u v v) S := fun z hz =>
    (inputs_regular (a z hz) (b z hz) (b z hz)).continuousAt.continuousWithinAt
  obtain ⟨R,r⟩ := ((k.image_of_continuousOn ca).union
    (k.image_of_continuousOn cb)).isBounded.subset_closedBall 0
  obtain ⟨L,l⟩ := (evaluate_regular h).contDiffOn.exists_lipschitzOnWith
    (by simp) (convex_closedBall (0 : Inputs ι) R) (isCompact_closedBall _ _)
  refine ⟨L,?_⟩
  intro z hz
  have q := l.dist_le_mul _ (r (Or.inl (mem_image_of_mem _ hz))) _
    (r (Or.inr (mem_image_of_mem _ hz)))
  have d : dist (inputs u v u z) (inputs u v v z) = dist (u z) (v z) := by
    rw [Prod.dist_eq]
    exact (show max (dist (u z) (v z)) (dist (inputs u v u z).2 (inputs u v u z).2) =
      dist (u z) (v z) by rw [dist_self,max_eq_left dist_nonneg])
  rwa [d,dist_eq_norm,dist_eq_norm] at q

end Cone

end Interior

end Evolution

end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
