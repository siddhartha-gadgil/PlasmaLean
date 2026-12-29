/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteCauchyLimitTime
public import PlasmaLean.Design.CircularMovingGraphWallFiniteCauchyLimitPartial

/-! # Joint C² regularity of the limiting physical state -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Hyperbolic

open Fields Vacuum MeasureTheory Filter Metric Set Topology
open scoped ContDiff


namespace Limit

variable {ι : Type} [Fintype ι] {A : Coeff ι} {f : Profile ι}
variable {T C h t s : ℝ} {x y : Space} {u : ℤ → Profile ι}

namespace Family

variable (g : Family A f T C) {w : Word} {i : ι}

theorem first (a : Localized A) (i : ι) (ht : |t| < T) (x : Space) :
    ContDiffAt ℝ 1 (Function.uncurry (g.value i [])) (t,x) := by
  have z := slab_succ (n := 0)
    (V := g.value i []) (R := g.rate i) (L := g.grad i [])
    (fun _ p => g.time a i p) (fun _ p => g.spatial i (by simp) p)
    (fun _ p => slab_zero (fun _ j => g.rate_cts a i j) p)
    (fun _ p => slab_zero (fun _ j => g.grad_cts i (by simp) j) p) ht x
  simpa using z

theorem first_grad (a : Localized A) (i : ι) (b : Fin 3) (ht : |t| < T) (x : Space) :
    ContDiffAt ℝ 1 (Function.uncurry (g.value i [b])) (t,x) := by
  have z := slab_succ (n := 0)
    (V := g.value i [b]) (R := g.mixed i b) (L := g.grad i [b])
    (fun _ p => g.time_spatial a i b p) (fun _ p => g.spatial i (by simp) p)
    (fun _ p => slab_zero (fun _ j => g.mixed_cts a i b j) p)
    (fun _ p => slab_zero (fun _ j => g.grad_cts i (by simp) j) p) ht x
  simpa using z

theorem first_data (a : Localized A) (ht : |t| < T) (x : Space) :
    ContDiffAt ℝ 1 (Function.uncurry g.data) (t,x) := by
  unfold Function.uncurry data
  refine (contDiffAt_snd.prodMk (contDiffAt_pi.mpr fun i => g.first a i ht x)).prodMk ?_
  exact contDiffAt_pi.mpr fun b => contDiffAt_pi.mpr fun j => g.first_grad a j b ht x

theorem first_rate (a : Localized A) (i : ι) (ht : |t| < T) (x : Space) :
    ContDiffAt ℝ 1 (Function.uncurry (g.rate i)) (t,x) :=
  ((smooth_flux a i).of_le (by simp : (1:ℕ∞ω) ≤ ∞)).contDiffAt.comp
    (t,x) (g.first_data a ht x)

theorem first_gradient (a : Localized A) (i : ι) (ht : |t| < T) (x : Space) :
    ContDiffAt ℝ 1 (Function.uncurry (g.grad i [])) (t,x) := by
  unfold Function.uncurry grad gradient
  refine ContDiffAt.sum fun b _ => ?_
  exact (g.first_grad a i b ht x).smul contDiffAt_const

theorem smooth (a : Localized A) (ht : |t| < T) (x : Space) :
    ContDiffAt ℝ 2 (Function.uncurry g.solution) (t,x) := by
  refine contDiffAt_pi.mpr fun i => ?_
  have z := slab_succ (n := 1)
    (V := g.value i []) (R := g.rate i) (L := g.grad i [])
    (fun _ p => g.time a i p) (fun _ p => g.spatial i (by simp) p)
    (fun _ p => g.first_rate a i p) (fun _ p => g.first_gradient a i p) ht x
  exact z

end Family

end Limit
end PlasmaLean.Circular.Construction.Flow.Persist.Hyperbolic
