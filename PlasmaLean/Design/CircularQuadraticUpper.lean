/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularContractStep

/-! # A maximum principle for the quadratic second difference -/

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


variable {m : ℝ}

private theorem inc_max (cf : Continuous F) (fx : ∀ x u, F (x+2*π,u) = F (x,u))
    (ft : ∀ x u, F (x,u+2*π) = F (x,u)+m) (B : ℝ) :
    ∃ q v, ‖v‖ ≤ 1 ∧ ∀ z w, ‖w‖ ≤ 1 →
      secondInc F z w-B*‖w‖^2 ≤ secondInc F q v-B*‖v‖^2 := by
  let f := fun p : (ℝ × ℝ) × (ℝ × ℝ) => secondInc F p.1 p.2-B*‖p.2‖^2
  have c : Continuous f := by unfold f secondInc; fun_prop
  have cp := ((isCompact_Icc (a := (0:ℝ)) (b := 2*π)).prod
    (isCompact_Icc (a := (0:ℝ)) (b := 2*π))).prod (isCompact_closedBall (0 : ℝ × ℝ) 1)
  obtain ⟨⟨q,v⟩,⟨_,hv⟩,mx⟩ := cp.exists_isMaxOn
    ⟨((0,0),0),⟨left_mem_Icc.mpr two_pi_pos.le,left_mem_Icc.mpr two_pi_pos.le⟩,
      Metric.mem_closedBall_self zero_le_one⟩ c.continuousOn
  refine ⟨q,v,by simpa [Metric.mem_closedBall] using hv,?_⟩
  rintro ⟨x,t⟩ w hw
  obtain ⟨k,hk,_⟩ := existsUnique_sub_zsmul_mem_Ico two_pi_pos x 0
  obtain ⟨n,hn,_⟩ := existsUnique_sub_zsmul_mem_Ico two_pi_pos t 0
  rw [zero_add] at hk hn
  have a := mx (a := ((x-k • (2*π),t-n • (2*π)),w))
    ⟨⟨Ico_subset_Icc_self hk,Ico_subset_Icc_self hn⟩,by simpa [Metric.mem_closedBall] using hw⟩
  have ex : Function.Periodic (fun y => f ((y,t-n • (2*π)),w)) (2*π) := by
    intro y
    rcases w with ⟨w₁,w₂⟩
    simp [f,secondInc,Prod.mk_add_mk,Prod.mk_sub_mk,add_right_comm y (2*π),
      add_sub_right_comm y,fx]
  have et : Function.Periodic (fun y => f ((x,y),w)) (2*π) := by
    intro y
    rcases w with ⟨w₁,w₂⟩
    simp [f,secondInc,Prod.mk_add_mk,Prod.mk_sub_mk,add_right_comm y (2*π),
      add_sub_right_comm y,ft]
    ring
  exact ((ex.sub_zsmul_eq (x := x) k).trans (et.sub_zsmul_eq (x := t) n)).symm.le.trans a

def QuadraticUpper (F : ℝ × ℝ → ℝ) (B : ℝ) : Prop :=
  ∀ q v, ‖v‖ ≤ 1 → secondInc F q v ≤ B*‖v‖^2

theorem quadratic_upper {H : ℝ} (sol : ViscosityEikonal A F) (per : PeriodLift A m F)
    (cp : 0 < c) (Cp : 0 < C) (lo : ∀ z v, c*‖v‖ ≤ ‖A z v‖)
    (hi : ∀ z v, ‖A z v‖ ≤ C*‖v‖) (lip : ∀ x z, ‖A x - A z‖ ≤ C*‖x-z‖)
    (hp : 0 < H) (sec : ∀ q v, ‖(A (q+v)-A q)-(A q-A (q-v))‖ ≤ H*‖v‖^2) :
    QuadraticUpper F (H+2*C+4*C^2/c+1) := by
  let B := H+2*C+4*C^2/c+1
  let E := 8*C+2*(C+2*C^2/c)
  have pb : 0 < B := by unfold B; positivity
  have ep : 0 < E := by unfold E; positivity
  obtain ⟨q,v,nv,mx⟩ := inc_max sol.1 per.2.1 per.2.2 B
  intro x y hy
  suffices v = 0 by
    have e := mx x y hy
    rw [this] at e
    simp [secondInc] at e
    unfold secondInc
    change _ ≤ B*‖y‖^2
    linarith
  by_contra ne
  have pv := norm_pos_iff.mpr ne
  obtain ⟨s,sp,st⟩ := exists_between
    (show 0 < min 1 (min (c/(2*C)) (‖v‖^2/E)) by positivity)
  obtain ⟨s1,l⟩ := lt_min_iff.mp st
  obtain ⟨l₁,l₂⟩ := lt_min_iff.mp l
  have small : 2*C*s ≤ c := by rw [mul_comm]; exact ((lt_div_iff₀ (by positivity)).mp l₁).le
  obtain ⟨z,b⟩ := contract_step sol per.1 cp Cp lo hi lip sec q v nv sp small
  have eq : ‖(1-s) • v‖ = (1-s)*‖v‖ := by
    rw [norm_smul,Real.norm_of_nonneg (sub_nonneg.mpr s1.le)]
  have e := mx z ((1-s) • v) (by rw [eq]; nlinarith)
  rw [eq] at e
  have g := mul_lt_mul_of_pos_right ((lt_div_iff₀ ep).mp l₂) sp
  have d := mul_nonneg (mul_nonneg (mul_nonneg pb.le sp.le) (sub_nonneg.mpr s1.le)) (sq_nonneg ‖v‖)
  rw [show H+2*C+4*C^2/c = B-1 by unfold B; ring] at b
  unfold E at g
  linarith

end PlasmaLean.Circular.Construction.Flow
