/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelCollisionBoost

/-! # Center and laboratory frames for arbitrary incoming momenta -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel

open MeasureTheory Set PlasmaLean.Contract
open scoped NNReal

open Fields
open scoped RealInnerProductSpace

namespace Collision

/-- Positive rest mass makes the energy strictly larger than the spatial momentum. -/
theorem timelike {m : ℝ} (p : 0 < m) (v : Space) : ‖v‖ < H m v := by
  rw [H,Real.lt_sqrt (norm_nonneg _)]
  exact lt_add_of_pos_left _ (sq_pos_of_pos p)

/-- Positivity of total energy. -/
theorem H_pos {m : ℝ} (p : 0 < m) (v : Space) : 0 < H m v :=
  (norm_nonneg _).trans_lt (timelike p v)

/-- The positive mass-shell root solves the dispersion relation. -/
theorem H_sq (m : ℝ) (v : Space) : H m v ^ 2 = m^2+‖v‖^2 :=
  Real.sq_sqrt (by positivity)

/-- At fixed positive mass the energy is one-Lipschitz in lab momentum. -/
theorem H_lipschitz {m : ℝ} (p : 0 < m) (v w : Space) : |H m v-H m w| ≤ ‖v-w‖ := by
  have l := H_pos p v
  have r := H_pos p w
  have e : |H m v-H m w| * (H m v+H m w) = |‖v‖-‖w‖| * (‖v‖+‖w‖) := by
    rw [← abs_of_nonneg (add_pos l r).le,← abs_of_nonneg (by positivity : 0 ≤ ‖v‖+‖w‖),
      ← abs_mul,← abs_mul]
    congr 1
    linarith only [H_sq m v,H_sq m w]
  apply le_of_mul_le_mul_right _ (add_pos l r)
  rw [e]
  exact mul_le_mul (abs_norm_sub_norm_le _ _) (add_le_add (timelike p v).le (timelike p w).le)
    (by positivity) (by positivity)

namespace Frame

variable (f : Frame)

/-- The boost for prescribed total momentum and center energy. -/
def fromCenter (P : Space) (W : ℝ) (p : 0 < W) : Frame :=
  ⟨P,H W P,W,H_pos p P,p,H_sq W P⟩

/-- The boost for prescribed total momentum and lab energy. -/
def fromLab (P : Space) (U : ℝ) (p : ‖P‖ < U) : Frame := by
  have h := (norm_nonneg _).trans_lt p
  have e := sub_pos.mpr ((sq_lt_sq₀ (norm_nonneg _) h.le).mpr p)
  exact ⟨P,U,Real.sqrt (U^2-‖P‖^2),(norm_nonneg _).trans_lt p,Real.sqrt_pos.mpr e,
    by rw [Real.sq_sqrt e.le,sub_add_cancel]⟩

/-- Positivity determines the frame once P and the lab energy are fixed. -/
theorem eq_of_lab (g : Frame) (p : f.P = g.P) (u : f.U = g.U) : f = g := by
  have w : f.W = g.W := by
    have x := f.shell
    rw [p,u,g.shell] at x
    have q := add_right_cancel x
    exact (sq_eq_sq₀ f.center_pos.le g.center_pos.le).mp q.symm
  cases f
  cases g
  congr

/-- Positivity determines the frame once P and the invariant mass are fixed. -/
theorem eq_of_center (g : Frame) (p : f.P = g.P) (w : f.W = g.W) : f = g := by
  apply f.eq_of_lab g p
  apply (sq_eq_sq₀ f.lab_pos.le g.lab_pos.le).mp
  rw [f.shell,p,w,g.shell]

/-- Evaluation on positive-shell input agrees with the positive output root. -/
theorem transform_H {m : ℝ} (p : 0 < m) (v : Space) :
    f.energy (H m v) v = H m (f.momentum (H m v) v) :=
  f.on_shell p (H_pos p _) (H_sq _ _)

/-- Inverse boost applied to lab data with the correct total four-momentum
returns opposite spatial momenta and energy sum equal to the invariant mass. -/
theorem to_center {h k : ℝ} {v w : Space} (p : v+w = f.P) (u : h+k = f.U) :
    f.reverse.momentum h v + f.reverse.momentum k w = 0 ∧
    f.reverse.energy h v + f.reverse.energy k w = f.W := by
  have z : f.reverse.shift v + f.reverse.shift w = f.W-f.U := by
    change ⟪-f.P,v⟫/(f.U+f.W)+⟪-f.P,w⟫/(f.U+f.W) = _
    rw [← add_div,← inner_add_right,p,inner_neg_left,real_inner_self_eq_norm_sq,
      div_eq_iff (add_pos f.lab_pos f.center_pos).ne']
    linarith only [f.shell]
  have q : f.reverse.coeff h v + f.reverse.coeff k w = 1 := by
    rw [coeff,coeff,← add_div,div_eq_iff f.reverse.center_pos.ne']
    change _ = 1*f.W
    linarith only [u,z]
  constructor
  · rw [momentum,momentum,add_add_add_comm,← add_smul,q,p,one_smul]
    exact add_neg_cancel f.P
  · rw [f.reverse.energy_eq,f.reverse.energy_eq]
    change _*f.U+_+(_*f.U+_) = _
    linarith only [z,congrArg (fun x => x*f.U) q]

/-- Inverting a boost in the reverse frame recovers the initial lab data. -/
theorem back (h : ℝ) (w : Space) :
    f.momentum (f.reverse.energy h w) (f.reverse.momentum h w) = w ∧
    f.energy (f.reverse.energy h w) (f.reverse.momentum h w) = h := by
  have e : f.reverse.reverse = f := by simp [reverse]
  simpa only [e] using f.reverse.inverse h w

end Frame

end Collision

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel
