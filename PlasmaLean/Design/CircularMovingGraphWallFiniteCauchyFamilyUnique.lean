/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteCauchyFamilyZero

/-! # Two-sided uniqueness of classical solutions -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Hyperbolic

open Fields Vacuum MeasureTheory Filter Metric Set Topology
open scoped ContDiff

open Limit

variable {Ω ι : Type} [Fintype ι] {A : Coeff ι} {ν : ι → (ι → ℝ) → ℝ}
variable {R T C t s : ℝ} {x y : Space} {f : Profile ι} {w : Word}

open GraphMetric.WallPath.Nonlinear.Evolution.Interior

variable {S : ℝ} {u v : ℝ → Profile ι}

private theorem Solves.forward_unique (a : Symmetric A ν)
    (b : Solves A f T u) (c : Solves A f S v)
    (p : 0 ≤ t) (h : t < T) (k : t < S) : u t = v t := by
  classical
  obtain ⟨K,cp,z⟩ := a.support
  have l (r : ℝ) (hr : r ∈ Icc 0 t) : |r| ≤ t := by
    rw [abs_of_nonneg hr.1]
    exact hr.2
  obtain ⟨_,_,d⟩ := Cone.relative a (isCompact_Icc.prod cp)
    (u := Function.uncurry u) (v := Function.uncurry v) (S := Icc 0 t ×ˢ K)
    (fun _ hz => b.smooth _ ((l _ hz.1).trans_lt h) _)
    (fun _ hz => c.smooth _ ((l _ hz.1).trans_lt k) _)
    (fun _ hz => Cone.actual b ((l _ hz.1).trans_lt h) _)
    (fun _ hz => Cone.actual c ((l _ hz.1).trans_lt k) _)
  have i (x : Space) : (Function.uncurry u - Function.uncurry v) (0,x) = 0 := by
    simp [b.initial,c.initial]
  have e (r) (hr : r ∈ Icc 0 t) (x : Space) (hx : x ∉ K) :
      (Function.uncurry u - Function.uncurry v) (r,x) = 0 := by
    have zero := fun i j k => z i j k x hx
    exact sub_eq_zero.mpr ((b.fixed ((l _ hr).trans_lt h) zero).trans
      (c.fixed ((l _ hr).trans_lt k) zero).symm)
  funext x
  exact sub_eq_zero.mp (Batch.zero_relative cp d i e (right_mem_Icc.mpr p) x)

/-- Uniqueness on the common open slab. Compact support of the
coefficients suffices. The two solution profiles may have unbounded
spatial support. -/
theorem Solves.unique (a : Symmetric A ν)
    (b : Solves A f T u) (c : Solves A f S v)
    (h : |t| < T) (k : |t| < S) : u t = v t := by
  rcases le_total 0 t with p|p
  · rw [abs_of_nonneg p] at h k
    exact Solves.forward_unique a b c p h k
  · rw [abs_of_nonpos p] at h k
    simpa only [neg_neg] using
      Solves.forward_unique a.reverse b.reverse c.reverse (neg_nonneg.mpr p) h k

end PlasmaLean.Circular.Construction.Flow.Persist.Hyperbolic
