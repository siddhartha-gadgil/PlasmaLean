/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphAuditWindingSize

/-! # Uniform bound for the periodic potential and angle correction -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.CoilControl.Newton
open Set Filter Topology Fields MeasureTheory Real Metric
open scoped Interval

namespace WindingAudit

variable {s C L M E : ℝ} {l l₀ : Labels}

def disp (l : Labels) : Angular := fun z => l.X z - z.1
def remainder (l : Labels) : Angular := fun z => l.W z - (l.b*z.1 + l.c*z.2)

structure Values (l : Labels) (s C : ℝ) : Prop where
  b : ‖l.b‖ ≤ C
  c : ‖l.c‖ ≤ C
  x : ∀ z ∈ strip s, ‖disp l z‖ ≤ C
  w : ∀ z ∈ strip s, ‖remainder l z‖ ≤ C

theorem values (hs : 0 < s) (i : l₀.X = Prod.fst) (h : ∀ z ∈ strip s, ContinuousAt l₀.W z)
    (L M : ℝ) (pe : 0 ≤ E) :
    ∃ C > (0:ℝ), ∀ x : ℝ, |x| ≤ M → ∀ l : Labels, Close l l₀ s L E x →
      Shifts l s → Values l (s/2) C := by
  obtain ⟨C,p,f⟩ := size hs h L M pe
  have k := (cell_compact s).prod (cell_compact s)
  let u := fun z : Angles => C + (C * ‖z.1‖ + C * ‖z.2‖)
  obtain ⟨N,v⟩ := k.exists_bound_of_continuousOn (f := u) (by unfold u; fun_prop)
  have g := le_max_left C (max (E/2) N)
  refine ⟨_,p.trans_le g,?_⟩
  intro x hx l c a
  obtain ⟨b,d,w⟩ := f x hx l c a
  refine ⟨b.trans g,d.trans g,?_,?_⟩
  · intro z hz
    have q := (c.near _ (smaller (half_le_self hs.le) hz)).1
    rw [i,dist_eq_norm] at q
    exact q.trans ((le_max_left _ _).trans (le_max_right _ _))
  refine reduce ?_ ?_ ?_
  · intro y t h
    simp only [remainder,a.wa y t h]
    ring
  · intro y t h
    simp only [remainder,a.wu y t h]
    ring
  intro z hz
  apply le_trans _ ((le_max_right _ _).trans (le_max_right _ _))
  apply le_trans _ ((le_abs_self (u z)).trans ((Real.norm_eq_abs _).symm.le.trans (v _ hz)))
  refine (norm_sub_le _ _).trans (add_le_add (w z hz) ((norm_add_le _ _).trans ?_))
  rw [norm_mul,norm_mul]
  exact add_le_add (mul_le_mul_of_nonneg_right b (norm_nonneg _))
    (mul_le_mul_of_nonneg_right d (norm_nonneg _))

end WindingAudit
end PlasmaLean.Circular.CoilControl.Newton
