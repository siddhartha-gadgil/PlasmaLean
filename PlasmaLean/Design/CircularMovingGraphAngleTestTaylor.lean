/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphCompensated

/-! # Angular test convergence -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.AngleTest
open Fields MeasureTheory Set Filter Topology Real Metric
open scoped ContDiff RealInnerProductSpace

def orbit (i : Fin 3) (x : Space) (s : ℝ) := Bath.turn s (i,true) x
def curve (f : Space → ℝ) (i : Fin 3) (x : Space) := f ∘ orbit i x
def difference (f : ℝ → ℝ) (b : ℝ) := f b + f (-b) - 2*f 0

theorem orbit_smooth (i : Fin 3) :
    ContDiff ℝ ∞ (Function.uncurry (orbit i)) := by
  rw [contDiff_euclidean]
  intro j
  fin_cases i <;> fin_cases j <;> simp [Function.uncurry,orbit,Bath.turn] <;> fun_prop

variable {f : Space → ℝ}

theorem curve_smooth (c : ContDiff ℝ 2 f) (i : Fin 3) :
    ContDiff ℝ 2 (Function.uncurry (curve f i)) :=
  c.comp ((orbit_smooth i).of_le (by simp))

theorem joint_deriv {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {g : X → ℝ → F} {n : ℕ∞ω}
    (h : ContDiff ℝ (n+1) (Function.uncurry g)) :
    ContDiff ℝ n (fun p : X × ℝ => deriv (g p.1) p.2) := by
  have a : ContDiff ℝ (n+1)
      (Function.uncurry (fun p : X × ℝ => g p.1)) :=
    h.comp (show ContDiff ℝ (n+1) (fun q : (X × ℝ) × ℝ => (q.1.1,q.2)) by fun_prop)
  exact (a.fderiv contDiff_snd le_rfl).clm_apply contDiff_const

theorem joint_second (c : ContDiff ℝ 2 f) (i : Fin 3) :
    Continuous (fun p : Space × ℝ => deriv (deriv (curve f i p.1)) p.2) :=
  (joint_deriv (n := 0) (g := fun x => deriv (curve f i x))
    (joint_deriv (n := 1) (curve_smooth c i))).continuous

theorem taylor {g : ℝ → ℝ} (c : ContDiff ℝ 2 g) {b : ℝ} (hb : b ≠ 0) :
    ∃ s ∈ uIoo 0 b, g b - (g 0 + b * deriv g 0) = deriv (deriv g) s * b^2/2 := by
  obtain ⟨s,ms,h⟩ := taylor_mean_remainder_lagrange_iteratedDeriv (n := 1) hb.symm c.contDiffOn
  refine ⟨s,ms,?_⟩
  rw [taylorWithinEval_succ g 0,iteratedDeriv_succ] at h
  norm_num [Nat.factorial,iteratedDerivWithin_one,iteratedDeriv_one,smul_eq_mul,
    (c.differentiable (by norm_num) 0).derivWithin
      (uniqueDiffOn_uIcc hb.symm _ left_mem_uIcc)] at h
  exact h

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.AngleTest
