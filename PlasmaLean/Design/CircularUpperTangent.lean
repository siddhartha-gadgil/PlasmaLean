/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularSecondBound

/-! # Uniform upper tangent estimates by halving increments -/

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

variable {R : ℝ}

theorem SecondBound.upper (h : SecondBound F D R) (pd : 0 < D) (df : DifferentiableAt ℝ F q)
    (pe : 0 < ε) (v : ℝ × ℝ) (rp : 0 < r) (sm : r ≤ R) (le : ‖v‖ ≤ r) :
    F (q+v)-F q-fderiv ℝ F q v ≤ ε*‖v‖ + 9*(D*r^2 + D*‖v‖^2/r) := by
  obtain ⟨a,pa,sub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    ((hasFDerivAt_iff_isLittleO_nhds_zero.mp df.hasFDerivAt).bound pe)
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt (‖v‖/a) (by norm_num : (1:ℝ) < 2)
  have size := ((div_lt_iff₀ pa).mp hn).le
  clear hn
  induction n generalizing v r with
  | zero =>
    rw [pow_zero,one_mul] at size
    have l : ‖F (q+v)-F q-fderiv ℝ F q v‖ ≤ ε*‖v‖ :=
      sub (Metric.mem_closedBall.mpr (by simpa using size : dist v 0 ≤ a))
    rw [Real.norm_eq_abs] at l
    exact ((le_abs_self _).trans l).trans (le_add_of_nonneg_right (by positivity))
  | succ n ih =>
    let u := (1/2 : ℝ) • v
    have nu : ‖u‖ = ‖v‖/2 := by
      rw [show u = (1/2 : ℝ) • v from rfl,norm_smul,Real.norm_of_nonneg (by norm_num)]
      ring
    have uu : u+u = v := by unfold u; rw [← add_smul]; norm_num
    have small : ‖u‖ ≤ 2*r/3 := by linarith
    have step := ih u (r := 2*r/3) (by positivity) (by linarith) small
      (by rw [pow_succ] at size; linarith)
    have diff := h (q+u) u r rp sm (by linarith)
    rw [add_assoc,uu,add_sub_cancel_right] at diff
    have l : fderiv ℝ F q v = fderiv ℝ F q u + fderiv ℝ F q u := by rw [← map_add,uu]
    rw [nu,show D*(‖v‖/2)^2/(2*r/3) = 3/8*(D*‖v‖^2/r) by ring] at step
    rw [nu] at diff
    rw [show D*(‖v‖/2)^2/r = 1/4*(D*‖v‖^2/r) by ring] at diff
    linarith [show 0 ≤ D*‖v‖^2/r by positivity]

theorem SecondBound.uniform_upper (h : SecondBound F D R) (pd : 0 < D) (pr : 0 < R)
    (pe : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ q, DifferentiableAt ℝ F q → ∀ v : ℝ × ℝ, ‖v‖ ≤ δ →
      F (q+v)-F q-fderiv ℝ F q v ≤ ε*‖v‖ := by
  obtain ⟨δ,pδ,scale⟩ := SecondBound.scale pd pr (half_pos pe)
  refine ⟨δ,pδ,?_⟩
  intro q df v hv
  rcases (norm_nonneg v).eq_or_lt with z|p
  · simp [norm_eq_zero.mp z.symm]
  obtain ⟨r,rp,s,b,e⟩ := scale v p hv
  linarith [h.upper pd df (half_pos pe) v rp s b]

end PlasmaLean.Circular.Construction.Flow
