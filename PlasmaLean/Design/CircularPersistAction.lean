/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularPersistCurl
public import PlasmaLean.Design.CircularPersistRectangle
public import PlasmaLean.Design.CircularPersistPrimitive

/-! # Period cancellation for a magnetic action integral -/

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

def action (A : Plane → ℝ) (Y : ℝ → Plane) :=
  ∫ t in (0:ℝ)..2*π, A (Y t) * deriv (fun u => (Y u).1) t

def cell : Set Plane := Icc (0:ℝ) (2*π) ×ˢ Icc (0:ℝ) 1

def degree (U : Plane → Plane) :=
  ∀ q, U (q+((2*π,0):Plane)) = U q + ((2*π,0):Plane)

theorem coeff_per (pa : Function.Periodic A ((2*π,0):Plane)) (du : degree U) (v : Plane) :
    Function.Periodic (coeff A U v) ((2*π,0):Plane) := by
  intro q
  unfold coeff
  rw [du,pa _,← fderiv_comp_add_right,funext du,fderiv_add_const]

theorem coeff_edge {s : ℝ} (hs : s ∈ Icc (0:ℝ) 1)
    (u : ∀ q ∈ cell, ContDiffAt ℝ 2 U q) (a : ∀ q ∈ cell, ContDiffAt ℝ 1 A (U q)) :
    IntervalIntegrable (fun t => coeff A U (1,0) (t,s)) volume 0 (2*π) ∧
    (∫ t in (0:ℝ)..2*π, coeff A U (1,0) (t,s)) = action A (fun t => U (t,s)) := by
  have m (t) (ht : t ∈ uIcc 0 (2*π)) : (t,s) ∈ cell :=
    ⟨by rwa [uIcc_of_le two_pi_pos.le] at ht,hs⟩
  constructor
  · apply ContinuousOn.intervalIntegrable
    intro t ht
    exact ((coeff_smooth (a _ (m t ht)) (u _ (m t ht)) (1,0)).continuousAt.comp
      (f := fun y => (y,s)) (x := t) (continuousAt_id.prodMk continuousAt_const)).continuousWithinAt
  · unfold action
    apply intervalIntegral.integral_congr
    intro t ht
    have h := (u _ (m t ht)).differentiableAt (by norm_num)
    have d := h.hasFDerivAt.comp_hasDerivAt t ((hasDerivAt_id' t).prodMk (hasDerivAt_const t s))
    dsimp only
    rw [show deriv (fun y => (U (y,s)).1) t = (fderiv ℝ U (t,s) (1,0)).1 from ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t d).deriv]
    rfl

theorem action_diff (pa : Function.Periodic A ((2*π,0):Plane)) (du : degree U) (dv : degree V)
    (u : ∀ q ∈ cell, ContDiffAt ℝ 2 U q) (v : ∀ q ∈ cell, ContDiffAt ℝ 2 V q)
    (a : ∀ q ∈ cell, ContDiffAt ℝ 1 A (U q)) (b : ∀ q ∈ cell, ContDiffAt ℝ 1 A (V q))
    (law : ∀ q ∈ cell, fderiv ℝ A (U q) (0,1) * (fderiv ℝ U q).det =
      fderiv ℝ A (V q) (0,1) * (fderiv ℝ V q).det) :
    action A (fun t => U (t,1)) - action A (fun t => V (t,1)) =
    action A (fun t => U (t,0)) - action A (fun t => V (t,0)) := by
  let F := fun e => coeff A U e - coeff A V e
  have c (e) (q) (m : q ∈ cell) : ContDiffAt ℝ 1 (F e) q :=
    (coeff_smooth (a q m) (u q m) e).sub (coeff_smooth (b q m) (v q m) e)
  have eq (q) (m : q ∈ cell) : fderiv ℝ (F (1,0)) q (0,1) = fderiv ℝ (F (0,1)) q (1,0) := by
    have d (e) := ((coeff_smooth (a q m) (u q m) e).differentiableAt one_ne_zero).hasFDerivAt.sub
      ((coeff_smooth (b q m) (v q m) e).differentiableAt one_ne_zero).hasFDerivAt
    unfold F
    rw [(d _).fderiv,(d _).fderiv]
    simp only [sub_apply]
    linarith [coeff_curl (a q m) (u q m),coeff_curl (b q m) (v q m),law q m]
  have p (s : ℝ) (_ : s ∈ Icc (0:ℝ) 1) : F (0,1) (2*π,s) = F (0,1) (0,s) := by
    simpa [F] using ((coeff_per pa du (0,1)).sub (coeff_per pa dv (0,1))) (0,s)
  have h := rectangle (c _) (c _) eq p
  have e {s} (hs : s ∈ Icc (0:ℝ) 1) := coeff_edge hs u a
  have g {s} (hs : s ∈ Icc (0:ℝ) 1) := coeff_edge hs v b
  simp only [F,Pi.sub_apply] at h
  have l := left_mem_Icc.mpr (zero_le_one : (0:ℝ) ≤ 1)
  have r := right_mem_Icc.mpr (zero_le_one : (0:ℝ) ≤ 1)
  rw [intervalIntegral.integral_sub (e r).1 (g r).1,intervalIntegral.integral_sub (e l).1 (g l).1,
    (e r).2,(g r).2,(e l).2,(g l).2] at h
  exact h

end Persist

end PlasmaLean.Circular.Construction.Flow
