/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelColumnRotationDiagonal

/-! # Angular diffusion of a pair under synchronous rotations -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Column.Change
open Fields MeasureTheory Set Filter Topology Real
open scoped RealInnerProductSpace ContDiff
open AngleTest Rel.Kernel

variable {f k : Space → ℝ} {F : Space → Space → ℝ}

theorem rot_add {g : Space → ℝ} (d : Differentiable ℝ f) (e : Differentiable ℝ g)
    (i : Fin 3) (p : Space) :
    rot i (fun x => f x + g x) p = rot i f p + rot i g p := by
  rw [rot_fderiv (d.fun_add e),rot_fderiv d,rot_fderiv e,fderiv_fun_add (d _) (e _)]
  rfl

theorem diagonal_smooth {n : ℕ∞ω} (c : ContDiff ℝ (n+1) (Function.uncurry F)) (i : Fin 3) :
    ContDiff ℝ n (Function.uncurry (diagonal i F)) := by
  have h : diagonal i F = fun p q => rot i (fun x => F x q) p + rot i (F p) q :=
    funext fun p => funext (diagonal_eq (c.differentiable (by simp)) i p)
  rw [h]
  exact (rot_left_smooth c i).add (rot_right_smooth c i)

theorem diagonal_twice (c : ContDiff ℝ 2 (Function.uncurry F))
    (i : Fin 3) (p q : Space) :
    diagonal i (diagonal i F) p q =
      rot i (rot i (fun x => F x q)) p +
      2 * rot i (fun x => rot i (F x) q) p +
      rot i (rot i (F p)) q := by
  have s : ContDiff ℝ (1+1) (Function.uncurry F) := by simpa only [one_add_one_eq_two] using c
  have a := (rot_left_smooth s i).differentiable one_ne_zero
  have b := (rot_right_smooth s i).differentiable one_ne_zero
  have d := (diagonal_smooth s i).differentiable one_ne_zero
  have L : Differentiable ℝ (fun x : Space => (x,q)) := by fun_prop
  have R : Differentiable ℝ (fun y : Space => (p,y)) := by fun_prop
  rw [diagonal_eq d]
  have h : diagonal i F = fun p q => rot i (fun x => F x q) p + rot i (F p) q :=
    funext fun x => funext (diagonal_eq (c.differentiable (by norm_num)) i x)
  rw [h]
  refine (congrArg₂ (· + ·) (rot_add (a.comp L) (b.comp L) i p)
    (rot_add (a.comp R) (b.comp R) i q)).trans ?_
  change rot i (rot i (fun x => F x q)) p + rot i (fun x => rot i (F x) q) p +
    (rot i (fun y => rot i (fun x => F x y) p) q + rot i (rot i (F p)) q) = _
  rw [← mixed_comm c]
  ring

/-- Simultaneous angular diffusion has the two marginal Laplacians and
twice their mixed trace. -/
theorem diagonal_trace (c : ContDiff ℝ 2 (Function.uncurry F)) (p q : Space) :
    (∑ i, diagonal i (diagonal i F) p q) =
      AngleTest.lap (fun x => F x q) p +
      2 * (∑ i, rot i (fun x => rot i (F x) q) p) + AngleTest.lap (F p) q := by
  simp_rw [diagonal_twice c,Finset.sum_add_distrib,← Finset.mul_sum,lap_eq]

/-- A general test of the momentum difference sees the angular Laplacian
of that difference under simultaneous rotation. -/
theorem diagonal_trace_sub (c : ContDiff ℝ 2 k) (p q : Space) :
    AngleTest.lap (fun x => k (x-q)) p +
      2 * (∑ i, rot i (fun x => rot i (fun y => k (x-y)) q) p) +
      AngleTest.lap (fun y => k (p-y)) q = AngleTest.lap k (p-q) :=
  (diagonal_trace (sub_smooth c) p q).symm.trans (diagonal_lap_sub k p q)

/-- A radial test leaves exactly a square of the difference between
the two scalar noise amplitudes. -/
theorem Invariant.noise (h : Invariant F) (a b : ℝ) (p q : Space) :
    a^2 * AngleTest.lap (fun x => F x q) p +
      2*a*b * (∑ i, rot i (fun x => rot i (F x) q) p) +
      b^2 * AngleTest.lap (F p) q = (a-b)^2 * AngleTest.lap (fun x => F x q) p := by
  rw [h.trace,h.lap]
  ring

theorem noise_sub (h : ∀ x y, ‖x‖ = ‖y‖ → k x = k y)
    (a b : ℝ) (p q : Space) :
    a^2 * AngleTest.lap (fun x => k (x-q)) p +
      2*a*b * (∑ i, rot i (fun x => rot i (fun y => k (x-y)) q) p) +
      b^2 * AngleTest.lap (fun y => k (p-y)) q =
      (a-b)^2 * AngleTest.lap (fun x => k (x-q)) p :=
  (invariant_sub h).noise a b p q

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Column.Change
