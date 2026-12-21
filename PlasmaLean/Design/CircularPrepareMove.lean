/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularPrepareTune
public import PlasmaLean.Design.CircularPrepareSelection

/-! # Uniformity of the Hamiltonian bounds under winding changes -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.CoilControl.Newton
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval

open Metric JetData

def Settings.enlarge (d : Settings) : Settings :=
  {d with B := d.B + (d.L+d.r), hB := add_nonneg d.hB (add_nonneg d.hL d.hr.le)}

theorem winding_move {V : Angles → ℂ} {ω a : ℝ} {v : State5} {B L r : ℝ}
    (bd : LocalBound (winding (a:ℂ) V) v r B) (le : ‖v.2.2.1‖ ≤ L)
    (near : |ω-a| ≤ 1) : LocalBound (winding (ω:ℂ) V) v r (B+(L+r)) := by
  have eq : winding (ω:ℂ) V = fun y => winding (a:ℂ) V y - ((ω:ℂ)-a)*y.2.2.1 := by
    funext y
    unfold winding
    ring
  rw [eq]
  refine ⟨bd.hol.sub (by fun_prop),?_⟩
  intro y hy
  have dist := (mem_ball.mp hy).le
  simp only [Prod.dist_eq,max_le_iff] at dist
  have norm : ‖y.2.2.1‖ ≤ L+r := by
    rw [add_comm]
    exact (norm_le_norm_sub_add _ v.2.2.1).trans (add_le_add
      (by simpa only [dist_eq_norm] using dist.2.2.1) le)
  refine (norm_sub_le _ _).trans (add_le_add (bd.bound y hy) ?_)
  rw [norm_mul,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
  exact (mul_le_of_le_one_left (norm_nonneg _) near).trans norm

structure Chosen (d : Settings) (a : ℝ) where
  σ : ℝ
  e : ℝ
  A : ℝ
  D : ℝ
  run : Schedule d.s σ e A D d.r
  pos : 0 < e
  ok : ∀ ω ∈ patch a (2*d.γ) 1, Allowed (d.plan run) ω

def Settings.choose (d : Settings) (a : ℝ) : Chosen d a := by
  apply Classical.choice
  obtain ⟨σ,e,A,D,run,pos,ok⟩ := d.tune a
  exact ⟨σ,e,A,D,run,pos,ok⟩

end PlasmaLean.Circular.CoilControl.Newton
