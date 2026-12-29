/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteCauchyFamilyRates

/-! # Joint C² regularity of a launch-parameter limit -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Hyperbolic

open Fields Vacuum MeasureTheory Filter Metric Set Topology
open scoped ContDiff

open Limit

variable {Ω ι : Type} [Fintype ι] {A : Coeff ι} {ν : ι → (ι → ℝ) → ℝ}
variable {R T C t s : ℝ} {x y : Space} {f : Profile ι} {w : Word}

namespace Batch

variable {F : Ω → Profile ι} (G : ∀ o, Limit.Family A (F o) T C) (p : Ultrafilter Ω)

theorem first (a : Localized A) (i : ι) (ht : |t| < T) (x : Space) :
    ContDiffAt ℝ 1 (Function.uncurry (value G p i [])) (t,x) := by
  have z := slab_succ (n := 0)
    (V := value G p i []) (R := rate G p i) (L := grad G p i [])
    (fun _ jh => time G p a i jh) (fun _ jh => spatial G p i (by simp) jh)
    (fun _ jh => slab_zero (fun _ j => rate_cts G p a i j) jh)
    (fun _ jh => slab_zero (fun _ j => grad_cts G p i (by simp) j) jh) ht x
  simpa using z

theorem first_grad (a : Localized A) (i : ι) (b : Fin 3) (ht : |t| < T) (x : Space) :
    ContDiffAt ℝ 1 (Function.uncurry (value G p i [b])) (t,x) := by
  have z := slab_succ (n := 0)
    (V := value G p i [b]) (R := mixed G p i b) (L := grad G p i [b])
    (fun _ jh => time_spatial G p a i b jh) (fun _ jh => spatial G p i (by simp) jh)
    (fun _ jh => slab_zero (fun _ j => mixed_cts G p a i b j) jh)
    (fun _ jh => slab_zero (fun _ j => grad_cts G p i (by simp) j) jh) ht x
  simpa using z

theorem first_data (a : Localized A) (ht : |t| < T) (x : Space) :
    ContDiffAt ℝ 1 (Function.uncurry (data G p)) (t,x) := by
  unfold Function.uncurry data
  refine (contDiffAt_snd.prodMk (contDiffAt_pi.mpr fun i => first G p a i ht x)).prodMk ?_
  exact contDiffAt_pi.mpr fun b => contDiffAt_pi.mpr fun j => first_grad G p a j b ht x

theorem first_rate (a : Localized A) (i : ι) (ht : |t| < T) (x : Space) :
    ContDiffAt ℝ 1 (Function.uncurry (rate G p i)) (t,x) :=
  ((smooth_flux a i).of_le (by simp : (1:ℕ∞ω) ≤ ∞)).contDiffAt.comp
    (t,x) (first_data G p a ht x)

theorem first_gradient (a : Localized A) (i : ι) (ht : |t| < T) (x : Space) :
    ContDiffAt ℝ 1 (Function.uncurry (grad G p i [])) (t,x) := by
  unfold Function.uncurry grad Limit.gradient
  refine ContDiffAt.sum fun b _ => ?_
  exact (first_grad G p a i b ht x).smul contDiffAt_const

theorem smooth (a : Localized A) (ht : |t| < T) (x : Space) :
    ContDiffAt ℝ 2 (Function.uncurry (solution G p)) (t,x) := by
  refine contDiffAt_pi.mpr fun i => ?_
  have z := slab_succ (n := 1)
    (V := value G p i []) (R := rate G p i) (L := grad G p i [])
    (fun _ jh => time G p a i jh) (fun _ jh => spatial G p i (by simp) jh)
    (fun _ jh => first_rate G p a i jh) (fun _ jh => first_gradient G p a i jh) ht x
  exact z


end Batch

end PlasmaLean.Circular.Construction.Flow.Persist.Hyperbolic
