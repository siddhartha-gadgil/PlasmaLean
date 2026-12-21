/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularPressureQuadratic

/-! # Two-sided quadratic comparison at critical anchors -/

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


variable {m B : ℝ}

def QuadraticContact (F : ℝ × ℝ → ℝ) (q : ℝ × ℝ) (B : ℝ) : Prop :=
  ∀ v : ℝ × ℝ, ‖v‖ ≤ 1 → |F (q+v)-F q-fderiv ℝ F q v| ≤ B/2*‖v‖^2

theorem CriticalAnchor.quadratic (h : CriticalAnchor A m q) (ca : Continuous A)
    (px : ∀ x t, A (x+2*π,t) = A (x,t)) (pt : ∀ x t, A (x,t+2*π) = A (x,t))
    (cp : 0 < c) (Cp : 0 < C) (lo : ∀ z v, c*‖v‖ ≤ ‖A z v‖)
    (hi : ∀ z v, ‖A z v‖ ≤ C*‖v‖) (lip : ∀ x z, ‖A x - A z‖ ≤ C*‖x-z‖)
    (pb : 0 < B) (sc : ∀ {n G}, PeriodLift A n G → ViscosityEikonal A G → QuadraticUpper G B)
    (per : PeriodLift A m F) : QuadraticContact F q B := by
  intro v hv
  have up {n G} (a : CriticalAnchor A n q) (g : PeriodLift A n G) :
      G (q+v)-G q-fderiv ℝ G q v ≤ B/2*‖v‖^2 := by
    obtain ⟨H,pH,sol,e,b⟩ := anchor_envelope ca px pt q a g
    have d := a.common ca px pt cp Cp lo hi lip g pH
    have r : Reachable H q (fderiv ℝ G q) :=
      ⟨fun _ => q,fun _ => d.differentiableAt,tendsto_const_nhds,by
        simp only [d.fderiv]; exact tendsto_const_nhds⟩
    have lf := pH.1.lipschitz (fun x => ContinuousLinearMap.opNorm_le_bound _ Cp.le (hi x))
    linarith [(sc pH sol).support pb lf r v hv,b (q+v)]
  refine abs_le.mpr ⟨?_,up h per⟩
  have low := up (h.opposite ca) per.opposite
  rw [fderiv_neg] at low
  simp only [Pi.neg_apply,neg_apply] at low
  linarith


theorem QuadraticContact.compare (h : QuadraticContact F q B) (pb : 0 < B)
    {y : ℝ × ℝ} (near : ‖y-q‖ < 1/2)
    (upper : ∀ v : ℝ × ℝ, ‖v‖ ≤ 1 → F (y+v)-F y-P v ≤ B/2*‖v‖^2) :
    ‖P-fderiv ℝ F q‖ ≤ 3*B*‖y-q‖ := by
  by_contra! bad
  obtain ⟨r,dr,lt⟩ := exists_between (lt_min near
    ((lt_div_iff₀ (by positivity : 0 < 3*B)).mpr (by rwa [mul_comm])))
  obtain ⟨sm,b⟩ := lt_min_iff.mp lt
  have pr := (norm_nonneg _).trans_lt dr
  have bound (v : ℝ × ℝ) (nv : ‖v‖ = 1) : fderiv ℝ F q v-P v ≤ 3*B*r := by
    have nr : ‖r • v‖ = r := by rw [norm_smul,nv,mul_one,Real.norm_of_nonneg pr.le]
    have nw : ‖y-q+r • v‖ ≤ 2*r := (norm_add_le _ _).trans (by linarith)
    have l := (abs_le.mp (h (y-q+r • v) (by linarith))).1
    have a := (abs_le.mp (h (y-q) (by linarith))).2
    have u := upper (r • v) (by linarith)
    rw [← add_assoc,add_sub_cancel,map_add,map_smul,smul_eq_mul] at l
    rw [add_sub_cancel] at a
    rw [nr,map_smul,smul_eq_mul] at u
    apply le_of_mul_le_mul_left _ pr
    linarith only [l,a,u,mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) nw 2) pb.le,
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) dr.le 2) pb.le]
  apply (not_le.mpr ((lt_div_iff₀ (by positivity : 0 < 3*B)).mp b))
  rw [mul_comm]
  apply ContinuousLinearMap.opNorm_le_of_unit_norm (by positivity)
  intro v nv
  have e := bound (-v) (by rwa [norm_neg])
  rw [map_neg,map_neg] at e
  rw [Real.norm_eq_abs,sub_apply,abs_le]
  constructor <;> linarith [bound v nv]

end PlasmaLean.Circular.Construction.Flow
