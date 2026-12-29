/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteCauchyFamilyTopology

/-! # Fixed exterior data and time reflection -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Hyperbolic

open Fields Vacuum MeasureTheory Filter Metric Set Topology
open scoped ContDiff

open Limit

variable {Ω ι : Type} [Fintype ι] {A : Coeff ι} {ν : ι → (ι → ℝ) → ℝ}
variable {R T C t s : ℝ} {x y : Space} {f : Profile ι} {w : Word}

variable {u : ℝ → Profile ι}

/-- Wherever every coefficient vanishes, the value at that point is
constant throughout the entire open slab. -/
theorem Solves.fixed (a : Solves A f T u) (p : |t| < T)
    (z : ∀ b i j v, A b i j x v = 0) : u t x = f x := by
  rw [← a.initial]
  funext i
  have m : t ∈ Ioo (-T) T := abs_lt.mp p
  have l : 0 < T := (abs_nonneg t).trans_lt p
  have q : (0:ℝ) ∈ Ioo (-T) T := ⟨neg_neg_of_pos l,l⟩
  have d : ∀ r ∈ Ioo (-T) T, DifferentiableAt ℝ (fun s => u s x i) r := by
    intro r hr
    have e := (a.smooth r (abs_lt.mpr hr) x).differentiableAt (by norm_num)
    exact (differentiableAt_pi.mp e i).comp r
      (differentiableAt_id.prodMk (differentiableAt_const x))
  have s : ∀ r ∈ Ioo (-T) T, ‖deriv (fun s => u s x i) r‖ ≤ 0 := by
    intro r hr
    simp [a.system r (abs_lt.mpr hr) x i,z]
  have j := Convex.norm_image_sub_le_of_norm_deriv_le d s (convex_Ioo _ _) q m
  rw [zero_mul] at j
  exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm j (norm_nonneg _)))

theorem Symmetric.reverse (a : Symmetric A ν) : Symmetric (-A) ν := by
  obtain ⟨K,k,z⟩ := a.support
  refine ⟨⟨fun b i j => (a.smooth b i j).neg,K,k,?_⟩,a.metric,a.lower,?_⟩
  · intro b i j x hx v
    simp [z b i j x hx]
  · intro b i j x v
    simp [a.symm b i j x v]

theorem Solves.reverse (a : Solves A f T u) :
    Solves (-A) f T (fun s => u (-s)) := by
  refine ⟨by simpa using a.initial,?_,?_⟩
  · intro r hr y
    exact (a.smooth (-r) (by simpa using hr) y).comp (r,y)
      (contDiffAt_fst.neg.prodMk contDiffAt_snd)
  · intro r hr y i
    rw [deriv_comp_neg (fun s => u s y i),a.system _ (by simpa using hr)]
    simp [Finset.sum_neg_distrib]

end PlasmaLean.Circular.Construction.Flow.Persist.Hyperbolic
