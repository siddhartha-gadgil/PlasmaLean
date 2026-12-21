/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularPersistAction

/-! # Invariance of the action along a vertical homotopy -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist
open Metric

variable {A ρ : Plane → ℝ} {U V T : Plane → Plane} {f : ℝ → ℝ} {r : ℝ}


def bridge (f : ℝ → ℝ) (Y : ℝ → Plane) (q : Plane) : Plane :=
  ((Y q.1).1,f (Y q.1).1 + q.2*((Y q.1).2 - f (Y q.1).1))

theorem action_preserved {Y : ℝ → Plane} {s : ℝ}
    (af : AnalyticOnNhd ℝ f univ) (pf : Function.Periodic f (2*π))
    (atT : AnalyticOnNhd ℝ T (band f r)) (dt : degree T) (ar : Preserves (band f r) T ρ)
    (inv : ∀ t, (T (t,f t)).2 = f (T (t,f t)).1)
    (le : s ≤ r) (safe : MapsTo T (band f s) (band f r))
    (cy : ContDiff ℝ 2 Y) (dy : ∀ t, Y (t+2*π) = Y t + ((2*π,0):Plane))
    (ins : ∀ t, Y t ∈ band f s) :
    action (primitive ρ f) Y = action (primitive ρ f) (T ∘ Y) := by
  let Z := bridge f Y
  have cf : ContDiff ℝ 2 f := af.contDiff
  have cz : ContDiff ℝ 2 Z := by unfold Z bridge; fun_prop
  have dz : degree Z := by
    intro q
    simp [Z,bridge,dy,pf (Y q.1).1]
  have dv : degree (T ∘ Z) := fun q => by simp only [Function.comp_apply,dz q,dt (Z q)]
  have m (q) (hq : q ∈ cell) : Z q ∈ band f s := by
    change |f (Y q.1).1 + q.2*((Y q.1).2 - f (Y q.1).1) - f (Y q.1).1| < s
    rw [add_sub_cancel_left,abs_mul,abs_of_nonneg hq.2.1]
    exact (mul_le_of_le_one_left (abs_nonneg _) hq.2.2).trans_lt (ins q.1)
  have mz (q) (hq : q ∈ cell) : Z q ∈ band f r := lt_of_lt_of_le (m q hq) le
  have aρ : AnalyticOnNhd ℝ ρ (band f r) := fun y hy => (ar.2.2.2.2.1 y (Or.inl hy)).1
  have au (q) (hq : q ∈ cell) := primitive_regular af aρ (mz q hq)
  have av (q) (hq : q ∈ cell) := primitive_regular af aρ (safe (m q hq))
  have pa : Function.Periodic (primitive ρ f) ((2*π,0) : Plane) := by
    intro q
    have e (s : ℝ) : ρ (q.1+2*π,s) = ρ (q.1,s) := by simpa using ar.1 (q.1,s)
    simp [primitive,pf q.1,e]
  have law := action_diff pa dz dv (fun _ _ => cz.contDiffAt)
    (fun q hq => (atT _ (mz q hq)).contDiffAt.comp q cz.contDiffAt)
    (fun q hq => (au q hq).1) (fun q hq => (av q hq).1)
  have e := law (by
    intro q hq
    rw [Function.comp_apply,(au q hq).2,(av q hq).2,fderiv_comp _ (atT _ (mz q hq)).differentiableAt
      (cz.differentiable (by norm_num) q)]
    have mul (L M : Plane →L[ℝ] Plane) : (L.comp M).det = L.det * M.det :=
      LinearMap.det_comp L.toLinearMap M.toLinearMap
    rw [mul,← mul_assoc,(ar.2.2.2.2.2 _ (mz q hq)).1])
  have top (t) : Z (t,1) = Y t := by simp [Z,bridge]
  have bot (t) : Z (t,0) = ((Y t).1,f (Y t).1) := by simp [Z,bridge]
  have zero (t) : primitive ρ f (T (t,f t)) = 0 := by simp [primitive,inv t]
  simp only [Function.comp_apply,top,bot] at e
  have z (t) : primitive ρ f (t,f t) = 0 := by simp [primitive]
  unfold action at e ⊢
  simpa [zero,z,Function.comp_def,sub_eq_zero] using e

end Persist

end PlasmaLean.Circular.Construction.Flow
