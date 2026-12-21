/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularUpperTangent

/-! # Continuity on the differentiability set and a criterion for classical regularity -/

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


variable {R : ℝ} {L : NNReal}

theorem SecondBound.continuousOn (h : SecondBound F D R) (pd : 0 < D) (pr : 0 < R)
    (lf : LipschitzWith L F) :
    ContinuousOn (fderiv ℝ F) {q | DifferentiableAt ℝ F q} := by
  intro q dq
  change DifferentiableAt ℝ F q at dq
  rw [Metric.continuousWithinAt_iff]
  intro ε pe
  have p : 0 < ε/8 := by positivity
  obtain ⟨δ,pδ,up⟩ := h.uniform_upper pd pr p
  obtain ⟨a,pa,sub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    ((hasFDerivAt_iff_isLittleO_nhds_zero.mp dq.hasFDerivAt).bound p)
  let r := min a δ
  have rp : 0 < r := lt_min pa pδ
  refine ⟨ε/8*r/((L:ℝ)+1),by positivity,?_⟩
  intro x dx small
  have near : (L:ℝ)*dist x q ≤ ε/8*r := by
    have l := (lt_div_iff₀ (by positivity : 0 < (L:ℝ)+1)).mp small
    linarith [dist_nonneg (x := x) (y := q)]
  have aux (v : ℝ × ℝ) (hv : ‖v‖ = 1) : fderiv ℝ F q v - fderiv ℝ F x v ≤ ε/2 := by
    have nv : ‖r • v‖ = r := by rw [norm_smul,hv,mul_one,Real.norm_of_nonneg rp.le]
    have l : ‖F (q+r • v)-F q-fderiv ℝ F q (r • v)‖ ≤ ε/8*‖r • v‖ :=
      sub (Metric.mem_closedBall.mpr (by rw [dist_zero_right,nv]; exact min_le_left a δ))
    have u := up x dx (r • v) (nv.trans_le (min_le_right _ _))
    rw [Real.norm_eq_abs,abs_le,map_smul,smul_eq_mul,nv] at l
    rw [map_smul,smul_eq_mul,nv] at u
    have e := lf.dist_le_mul (x+r • v) (q+r • v)
    rw [dist_add_right] at e
    have e₁ := e.trans near
    have e₂ := (lf.dist_le_mul x q).trans near
    rw [Real.dist_eq,abs_le] at e₁ e₂
    apply le_of_mul_le_mul_left _ rp
    linarith [e₁.1,e₂.2,l.1]
  rw [dist_eq_norm]
  refine lt_of_le_of_lt (ContinuousLinearMap.opNorm_le_of_unit_norm (half_pos pe).le ?_)
    (half_lt_self pe)
  intro v hv
  rw [sub_apply,Real.norm_eq_abs,abs_le]
  have a := aux (-v) (by rwa [norm_neg])
  rw [map_neg,map_neg] at a
  constructor <;> linarith [aux v hv]

def LowerContact (F : ℝ × ℝ → ℝ) (q : ℝ × ℝ) : Prop :=
  ∃ G : ℝ × ℝ → ℝ, DifferentiableAt ℝ G q ∧ G q = F q ∧ ∀ᶠ x in 𝓝 q, G x ≤ F x

theorem SecondBound.contact_iff (h : SecondBound F D R) (pd : 0 < D) (pr : 0 < R) :
    LowerContact F q ↔ DifferentiableAt ℝ F q := by
  constructor
  · rintro ⟨G,dg,e,l⟩
    exact (h.contact pd pr dg e l).differentiableAt
  · exact fun d => ⟨F,d,rfl,Eventually.of_forall fun _ => le_rfl⟩

theorem SecondBound.classical_iff (h : SecondBound F D R) (pd : 0 < D) (pr : 0 < R)
    (lf : LipschitzWith L F) : ContDiff ℝ 1 F ↔ ∀ q, LowerContact F q := by
  simp_rw [h.contact_iff pd pr]
  refine ⟨fun d => d.differentiable (by norm_num),fun df =>
    contDiff_one_iff_fderiv.mpr ⟨df,?_⟩⟩
  have all : {q | DifferentiableAt ℝ F q} = univ := Set.eq_univ_of_forall df
  have ct := h.continuousOn pd pr lf
  rwa [all,continuousOn_univ] at ct

end PlasmaLean.Circular.Construction.Flow
