/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularQuadraticUpper

/-! # Quadratic upper supports and one-sided control of slopes -/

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

variable {R : ℝ} {L : NNReal} {P : ℝ × ℝ →L[ℝ] ℝ}


variable {B : ℝ}

theorem QuadraticUpper.support (h : QuadraticUpper F B) (pb : 0 < B)
    (lf : LipschitzWith L F) (p : Reachable F q P) (v : ℝ × ℝ) (hv : ‖v‖ ≤ 1) :
    F (q+v)-F q-P v ≤ B/2*‖v‖^2 := by
  have weak : SecondBound F B 1 := by
    intro x y r rp r1 yr
    exact (h x y (yr.trans r1)).trans ((mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg y) yr 2) pb.le).trans (le_add_of_nonneg_right (by positivity)))
  have bound (ε : ℝ) (pe : 0 < ε) : F (q+v)-F q-P v ≤ ε*‖v‖+B/2*‖v‖^2 := by
    obtain ⟨a,pa,sub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (p.upper weak pb one_pos lf pe)
    obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt (‖v‖/a) (by norm_num : (1:ℝ) < 2)
    have size := ((div_lt_iff₀ pa).mp hn).le
    clear hn
    induction n generalizing v with
    | zero =>
      rw [pow_zero,one_mul] at size
      have l : F (q+v)-F q-P v ≤ ε*‖v‖ :=
        sub (Metric.mem_closedBall.mpr (by simpa using size : dist v 0 ≤ a))
      exact l.trans (le_add_of_nonneg_right (by positivity))
    | succ n ih =>
      let u := (1/2 : ℝ) • v
      have nu : ‖u‖ = ‖v‖/2 := by
        unfold u
        rw [norm_smul,Real.norm_of_nonneg (by norm_num)]
        ring
      have uu : u+u = v := by unfold u; rw [← add_smul]; norm_num
      have sm : ‖u‖ ≤ 1 := by linarith
      have step := ih u sm (by rw [pow_succ] at size; linarith)
      have diff := h (q+u) u sm
      unfold secondInc at diff
      rw [add_assoc,uu,add_sub_cancel_right] at diff
      have l : P v = P u + P u := by rw [← map_add,uu]
      rw [nu] at diff step
      linarith
  by_contra! bad
  obtain ⟨ε,pe,lt⟩ := exists_between (div_pos (sub_pos.mpr bad) (show 0 < ‖v‖+1 by positivity))
  linarith [bound ε pe,(lt_div_iff₀ (by positivity)).mp lt]


theorem QuadraticUpper.slope (h : QuadraticUpper F B) (pb : 0 < B)
    (lf : LipschitzWith L F) {x y t : ℝ} {Q : ℝ × ℝ →L[ℝ] ℝ}
    (px : Reachable F (x,t) P) (py : Reachable F (y,t) Q) (xy : x < y) :
    Q (1,0)-P (1,0) ≤ B*(y-x) := by
  have short {z : ℝ} {J : ℝ × ℝ →L[ℝ] ℝ} (pz : Reachable F (z,t) J)
      (xz : x < z) (sm : z-x ≤ 1) : J (1,0)-P (1,0) ≤ B*(z-x) := by
    let v := (z-x) • ((1,0) : ℝ × ℝ)
    have nv : ‖v‖ = z-x := by
      simp [v,Real.norm_of_nonneg (sub_nonneg.mpr xz.le),Prod.norm_def,xz.le]
    have a := h.support pb lf px v (nv.le.trans sm)
    have b := h.support pb lf pz (-v) (by rw [norm_neg,nv]; exact sm)
    rw [show (x,t)+v = (z,t) by ext <;> simp [v],nv] at a
    rw [show (z,t)+ -v = (x,t) by ext <;> simp [v],map_neg,norm_neg,nv] at b
    simp only [v,map_smul,smul_eq_mul] at a b
    apply le_of_mul_le_mul_left _ (sub_pos.mpr xz)
    linarith
  obtain ⟨n,hn⟩ := exists_nat_ge (y-x)
  induction n generalizing y Q with
  | zero => simp at hn; linarith
  | succ n ih =>
    by_cases sm : y-x ≤ 1
    · exact short py xy sm
    obtain ⟨J,pz⟩ := reachable_exists lf (y-1,t)
    push_cast at hn
    have a := ih pz (by linarith) (by linarith)
    have b := h.support pb lf pz (1,0) (by simp [Prod.norm_def])
    have d := h.support pb lf py (-(1,0)) (by simp [Prod.norm_def])
    rw [show (y-1,t)+(1,0) = (y,t) by simp [Prod.mk_add_mk]] at b
    rw [show (y,t)+ -(1,0) = (y-1,t) by ext <;> simp [sub_eq_add_neg],map_neg,norm_neg] at d
    simp [Prod.norm_def] at b d
    linarith

end PlasmaLean.Circular.Construction.Flow
