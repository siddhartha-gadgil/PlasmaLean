/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import Mathlib.Analysis.Calculus.Deriv.Shift
public import PlasmaLean.Design.CircularMovingGraphRelColumnInterfaces

/-! # Rotations of a two-point kernel -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Column.Change
open Fields MeasureTheory Set Filter Topology Real
open scoped RealInnerProductSpace ContDiff
open AngleTest Rel.Kernel

variable {f k : Space → ℝ} {F : Space → Space → ℝ}

/-- Infinitesimal positive rotation about the indicated Cartesian axis. -/
def rot (i : Fin 3) (f : Space → ℝ) (p : Space) := deriv (curve f i p) 0

/-- Invariance under simultaneous rotations about each Cartesian axis. -/
def Invariant (F : Space → Space → ℝ) : Prop :=
  ∀ (i : Fin 3) (s : ℝ) (p q : Space),
    F (AngleTest.orbit i p s) (AngleTest.orbit i q s) = F p q

theorem rot_fderiv (d : Differentiable ℝ f) (i : Fin 3) (p : Space) :
    rot i f p = fderiv ℝ f p (axisVelocity i p) := by
  have h := ((d _).hasFDerivAt.comp_hasDerivAt 0 (orbit_tangent i p)).deriv
  rw [orbit_zero] at h
  exact h

theorem rot_orbit (f : Space → ℝ) (i : Fin 3) (p : Space) (s : ℝ) :
    rot i f (AngleTest.orbit i p s) = deriv (curve f i p) s := by
  have e : curve f i (AngleTest.orbit i p s) = fun t => curve f i p (s+t) :=
    funext fun t => congrArg f (orbit_add i p s t)
  rw [rot,e,deriv_comp_const_add,add_zero]

theorem rot_rot (f : Space → ℝ) (i : Fin 3) (p : Space) :
    rot i (rot i f) p = deriv (deriv (curve f i p)) 0 := by
  have e : curve (rot i f) i p = deriv (curve f i p) := funext (rot_orbit f i p)
  rw [rot,e]

theorem lap_eq (f : Space → ℝ) (p : Space) :
    AngleTest.lap f p = ∑ i, rot i (rot i f) p := by
  simp only [AngleTest.lap,rot_rot]

theorem rot_neg (i : Fin 3) (f : Space → ℝ) (p : Space) :
    rot i (fun x => -f x) p = -rot i f p := by
  exact deriv.fun_neg (f:=curve f i p)

theorem Invariant.reverse (h : Invariant F) (i : Fin 3) (p q : Space) (s : ℝ) :
    F p (AngleTest.orbit i q s) = F (AngleTest.orbit i p (-s)) q := by
  simpa only [orbit_add,neg_add_cancel,orbit_zero] using
    h i s (AngleTest.orbit i p (-s)) q

theorem Invariant.first (h : Invariant F) (i : Fin 3) (p q : Space) :
    rot i (F p) q = -rot i (fun x => F x q) p := by
  let g := curve (fun x => F x q) i p
  have e : curve (F p) i q = fun s => g (-s) := funext (h.reverse i p q)
  rw [rot,e,deriv_comp_neg,neg_zero]
  rfl

theorem Invariant.second (h : Invariant F) (i : Fin 3) (p q : Space) :
    deriv (deriv (curve (F p) i q)) 0 = deriv (deriv (curve (fun x => F x q) i p)) 0 := by
  let g := curve (fun x => F x q) i p
  have e : curve (F p) i q = fun s => g (-s) := funext (h.reverse i p q)
  have e' : deriv (curve (F p) i q) = fun s => -deriv g (-s) := by
    rw [e]
    exact funext (deriv_comp_neg g)
  rw [e',deriv.fun_neg,deriv_comp_neg,neg_zero,neg_neg]

/-- The minus sign in the mixed derivative is the cancellation that
remains after radial mollification of an angular diffusion term. -/
theorem Invariant.mixed (h : Invariant F) (i j : Fin 3) (p q : Space) :
    rot i (fun x => rot j (F x) q) p = -rot i (rot j (fun x => F x q)) p := by
  simp_rw [h.first j _ q]
  exact rot_neg i _ p

theorem Invariant.lap (h : Invariant F) (p q : Space) :
    AngleTest.lap (F p) q = AngleTest.lap (fun x => F x q) p :=
  Finset.sum_congr rfl fun i _ => h.second i p q

theorem Invariant.trace (h : Invariant F) (p q : Space) :
    (∑ i, rot i (fun x => rot i (F x) q) p) = -AngleTest.lap (fun x => F x q) p := by
  simp_rw [h.mixed,Finset.sum_neg_distrib,lap_eq]

theorem orbit_sub (i : Fin 3) (p q : Space) (s : ℝ) :
    AngleTest.orbit i p s - AngleTest.orbit i q s = AngleTest.orbit i (p-q) s :=
  (map_sub (axisRotation i s) p q).symm

theorem invariant_sub (h : ∀ x y, ‖x‖ = ‖y‖ → k x = k y) :
    Invariant (fun p q => k (p-q)) := by
  intro i s p q
  change k (_ - _) = k (p-q)
  rw [orbit_sub]
  exact h _ _ ((axisRotation i s).norm_map _)

theorem rot_sub (h : ∀ x y, ‖x‖ = ‖y‖ → k x = k y) (i : Fin 3) (p q : Space) :
    rot i (fun y => k (p-y)) q = -rot i (fun x => k (x-q)) p :=
  (invariant_sub h).first i p q

theorem mixed_sub (h : ∀ x y, ‖x‖ = ‖y‖ → k x = k y) (i : Fin 3) (p q : Space) :
    rot i (fun x => rot i (fun y => k (x-y)) q) p = -rot i (rot i (fun x => k (x-q))) p :=
  (invariant_sub h).mixed i i p q

theorem lap_sub (h : ∀ x y, ‖x‖ = ‖y‖ → k x = k y) (p q : Space) :
    AngleTest.lap (fun y => k (p-y)) q = AngleTest.lap (fun x => k (x-q)) p :=
  (invariant_sub h).lap p q

theorem trace_sub (h : ∀ x y, ‖x‖ = ‖y‖ → k x = k y) (p q : Space) :
    (∑ i, rot i (fun x => rot i (fun y => k (x-y)) q) p) =
      -AngleTest.lap (fun x => k (x-q)) p :=
  (invariant_sub h).trace p q

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Column.Change
