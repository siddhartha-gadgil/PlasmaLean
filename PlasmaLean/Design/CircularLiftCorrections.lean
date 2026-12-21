/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularLiftSlice
public import PlasmaLean.Design.CircularLiftIteration
public import PlasmaLean.Design.CircularLiftPotential


/-! # The real restrictions satisfy the summable correction estimates -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.CoilControl.Newton
open Metric
namespace Setup

theorem corrections {q : Plan} {u : Setup q} {ω : ℝ} {w : Allowed q ω} {G : ℕ → Lift}
    (st : ∀ i, u.Stage ω i (G i))
    (up : ∀ i, ∃ d : u.Data (w.atStep i) (G i), G (i+1) = d.update)
    {t : ℂ} (ht : t ∈ ball (0:ℂ) q.ρ) :
    q.run.budget.Corrections (fun i => slice (G i t).X) ∧
    q.run.budget.Corrections (fun i => slice (G i t).W) := by
  have pos (i : ℕ) : 0 < q.run.width i := (w.atStep i).pos
  have good (i : ℕ) (z : ℝ × ℝ) : GoodAt q i t (z.1,z.2) :=
    ⟨ht,by simp [strip,pos]⟩
  have sm (i : ℕ) := (st i).smooth.smooth t ht
  have le (i : ℕ) : q.run.width (i+1) ≤ q.run.width i := by
    rw [q.run.shrink]
    linarith [q.run.pos i]
  have bd (i : ℕ) (z : ℝ × ℝ) : dist ((G i t).state (z.1,z.2))
      ((G (i+1) t).state (z.1,z.2)) ≤ q.run.budget.cost i / 2 := by
    obtain ⟨d,eq⟩ := up i
    rw [eq,dist_comm]
    exact ((st i).step d (good (i+1) z)).1
  simp only [dist_eq_norm,Prod.norm_def,Prod.fst_sub,Prod.snd_sub,max_le_iff] at bd
  constructor
  · refine ⟨fun i => slice_smooth (pos i) (sm i).x,?_,?_⟩
    · intro z
      refine ⟨1/2,fun i => ?_⟩
      rw [dist_eq_norm,Real.norm_eq_abs,slice,slice,← Complex.sub_re,one_div,inv_mul_eq_div]
      exact (Complex.abs_re_le_norm _).trans (bd i z).1
    · intro i z
      rw [dist_eq_norm]
      exact (slice_deriv_bound (pos (i+1)) (fun x hx => (sm i).x x (smaller (le i) hx))
        (sm (i+1)).x z (bd i z).2.2.1 (bd i z).2.1).trans_eq (by ring)
  · refine ⟨fun i => slice_smooth (pos i) (sm i).w,?_,?_⟩
    · intro z
      refine ⟨q.L^2 + 1 + ‖(z.1:ℂ)‖ + (1+|ω|)*‖(z.2:ℂ)‖,fun i => ?_⟩
      obtain ⟨d,eq⟩ := up i
      have bound := d.potential_dist (good (i+1) z)
      rw [dist_eq_norm] at bound
      rw [eq,dist_eq_norm,Real.norm_eq_abs,slice,slice,← Complex.sub_re]
      exact (Complex.abs_re_le_norm _).trans bound
    · intro i z
      rw [dist_eq_norm]
      exact (slice_deriv_bound (pos (i+1)) (fun x hx => (sm i).w x (smaller (le i) hx))
        (sm (i+1)).w z (bd i z).2.2.2.2 (bd i z).2.2.2.1).trans_eq (by ring)

end Setup

end PlasmaLean.Circular.CoilControl.Newton
