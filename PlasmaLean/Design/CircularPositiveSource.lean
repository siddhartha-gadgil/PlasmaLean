/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularTraceTrial

/-! # A nontrivial nonnegative source gives a positive toroidal period -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Set Harmonic Axis Filter MeasureTheory Control
open scoped Topology

open Fields Forms Contract
open scoped RealInnerProductSpace


variable {A : ℝ × ℝ → ℝ × ℝ →L[ℝ] Space} {F G : ℝ × ℝ → ℝ}
variable {c C D r ε : ℝ} {q : ℝ × ℝ}

variable {m l : ℝ} {S : Set (ℝ × ℝ)}


theorem positive_source_period {ι : ℝ} (irr : Irrational ι) (cg : ContDiff ℝ 2 G)
    (gx : ∀ x u, G (x+2*π,u) = G (x,u)) (gt : ∀ x u, G (x,u+2*π) = G (x,u)+l)
    (bd : ∀ z, 0 ≤ fderiv ℝ G z (ι,1)) (pos : 0 < fderiv ℝ G q (ι,1)) : 0 < l := by
  by_contra! neg
  obtain ⟨E,pe,le,_⟩ := seed_taylor cg gx gt
  have dg := cg.differentiable (by norm_num)
  have min : IsLocalMin G q := by
    filter_upwards [Metric.closedBall_mem_nhds q one_pos] with y hy
    change G q ≤ G y
    apply le_of_forall_pos_le_add
    intro ε pε
    obtain ⟨η,pη,control⟩ := increment_control irr one_pos pe pε
    have per : PeriodLift (fun _ => 0) 0 (fun _ => 0) := by
      refine ⟨?_,fun _ _ => rfl,fun _ _ => by simp⟩
      intro x y M b
      simpa using b x (left_mem_segment ℝ x y)
    have e := control continuous_const (fun x v => by simp) per dg gx gt le neg
      le_rfl pη.le (fun z => by simpa using bd z) y q
      (by simpa [Metric.mem_closedBall,dist_eq_norm] using hy)
    linarith
  rw [min.fderiv_eq_zero,zero_apply] at pos
  exact pos.false

variable {p : Poly} {R z : ℝ → ℝ → ℝ} {ι : ℝ}

theorem IrrationalTorus.positive_trace (h : IrrationalTorus p R z ι)
    {g : ℝ × ℝ → ℝ} (cg : ContDiff ℝ 5 g)
    (gx : ∀ x u, g (x+2*π,u) = g (x,u)) (gt : ∀ x u, g (x,u+2*π) = g (x,u))
    (nn : ∀ y, 0 ≤ g y) (pos : 0 < g q) :
    let K := torusMap R z
    ∃ (X : ℝ × ℝ → Space) (l : ℝ), 0 < l ∧ TraceForm K X 1 l ∧
      ∀ y, ⟪X y,target p (K y)⟫ = g y := by
  intro K
  obtain ⟨X,l,x,e⟩ := h.solve_trace 1 (by norm_num) (by norm_num; exact cg) gx gt
  refine ⟨X,l,?_,x,e⟩
  obtain ⟨_,_,_,_,G,cf,fx,ft,d⟩ := x
  obtain ⟨w,a,pa,_,clock⟩ := h.positive_clock
  have law (y) : fderiv ℝ G y (ι,1) = w y*g y := by
    rw [← d,(clock y).2,real_inner_smul_right,e]
  apply positive_source_period (q := q) h.1 (by simpa using cf) fx ft
  · intro y
    rw [law]
    exact mul_nonneg (pa.le.trans (clock y).1) (nn y)
  rw [law]
  exact mul_pos (pa.trans_le (clock q).1) pos

end PlasmaLean.Circular.Construction.Flow
