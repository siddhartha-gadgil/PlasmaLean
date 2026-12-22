/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularStackEnergyFace

/-! # A classical matching criterion for dipole tests -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.CoilControl
open Set Filter Topology Fields MeasureTheory Real
open Forms Construction.Flow



namespace SmoothBoundary

open Construction.Flow.PhaseData Fields.QSRank Vacuum
open scoped RealInnerProductSpace Classical

open Construction.Flow.Persist

namespace AngularDensity
private def box := Ioc 0 (2*π) ×ˢ Ioc 0 (2*π)
private def μ := ((volume : Measure ℝ).prod volume).restrict box

private theorem integrable {f : ℝ × ℝ → ℝ} (cf : Continuous f) : Integrable f μ :=
  (ContinuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
    cf.continuousOn).mono_set (prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)

private theorem box_eq {f : ℝ × ℝ → ℝ} (cf : Continuous f) :
    (∫ z, f z ∂μ) = ∫ x in (0:ℝ)..2*π, ∫ y in (0:ℝ)..2*π, f (x,y) := by
  have h := integrable cf
  simp only [intervalIntegral.integral_of_le two_pi_pos.le]
  unfold μ box at *
  rw [← Measure.prod_restrict] at h ⊢
  exact integral_prod f h

private theorem vanish {v : ℝ × ℝ → ℝ} (cv : Continuous v)
    (pa : ∀ x y, v (x+2*π,y) = v (x,y)) (pu : ∀ x y, v (x,y+2*π) = v (x,y))
    (h : (∫ z, v z * v z ∂μ) = 0) : ∀ z, v z = 0 := by
  have ae := (integral_eq_zero_iff_of_nonneg (f := fun z => v z * v z)
    (fun z => mul_self_nonneg _) (integrable (cv.mul cv))).mp h
  unfold μ at ae
  have eq := Measure.eqOn_of_ae_eq ae (cv.mul cv).continuousOn continuousOn_const (by
    rw [box,interior_prod_eq,interior_Ioc,closure_prod_eq,closure_Ioo two_pi_pos.ne]
    exact prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
  rintro ⟨x,y⟩
  obtain ⟨n,hn,_⟩ := existsUnique_sub_zsmul_mem_Ioc two_pi_pos x 0
  obtain ⟨m,hm,_⟩ := existsUnique_sub_zsmul_mem_Ioc two_pi_pos y 0
  simp only [zero_add] at hn hm
  have z := eq (show (x-n • (2*π), y-m • (2*π)) ∈ box from ⟨hn,hm⟩)
  have a : Function.Periodic (fun t => v (t,y)) (2*π) := fun t => pa t y
  have b : Function.Periodic (fun t => v (x-n • (2*π),t)) (2*π) := fun t => pu _ t
  rw [← a.sub_zsmul_eq (x := x) n,← b.sub_zsmul_eq (x := y) m]
  exact mul_self_eq_zero.mp z


theorem strict {q : AnglePoint → ℝ} (cq : Continuous q) (pq : Periodic q) :
    0 ≤ cell (q * q) ∧ (cell (q * q) = 0 → q = 0) := by
  have e : cell (q * q) = ∫ z, q z * q z ∂μ := (box_eq (cq.mul cq)).symm
  rw [e]
  exact ⟨integral_nonneg (fun _ => mul_self_nonneg _),
    fun h => funext (vanish cq pq.first pq.second h)⟩

end AngularDensity

/-- The remaining analytic input is the existence of a matched classical
harmonic pair for an annihilator. No energy inequalities are hypotheses. -/
structure ClassicalTrace (i : CurvedFace) {Z : Type*} (φ : Z → AnglePoint → ℝ) : Prop where
  reg : ∀ z, ContDiff ℝ 1 (φ z) ∧ Periodic (φ z)
  matching : ∀ q, ContDiff ℝ 1 q → Periodic q → cell q = 0 →
    (∀ z, cell (q * φ z) = 0) → Matched i q

theorem ClassicalTrace.unique {i : CurvedFace} {Z : Type*} {φ : Z → AnglePoint → ℝ}
    (h : ClassicalTrace i φ) (out : i.Outward (core i.R i.z))
    (op : IsOpen (core i.R i.z)) (cp : IsCompact (closure (core i.R i.z)))
    {q : AnglePoint → ℝ} (cq : ContDiff ℝ 1 q) (pq : Periodic q) (mq : cell q = 0)
    (ann : ∀ z, cell (q * φ z) = 0) : q = 0 :=
  (h.matching q cq pq mq ann).zero out op cp

/-- After uniqueness, the L² pairing itself certifies detection. The two
auxiliary operators here are the identity and zero, not physical solution
operators. Their only role is to reuse the finite-selection theorem. -/
def ClassicalTrace.certificate {i : CurvedFace} {Z : Type*} {φ : Z → AnglePoint → ℝ}
    (h : ClassicalTrace i φ) (out : i.Outward (core i.R i.z))
    (op : IsOpen (core i.R i.z)) (cp : IsCompact (closure (core i.R i.z))) :
    DipoleGreen φ where
  reg := h.reg
  N := id
  Λ := fun _ => 0
  interior := by intros; simp [cell]
  exterior := fun _ cq pq _ => AngularDensity.strict cq.continuous pq
  trace := fun _ cq pq mq ann => by simpa using h.unique out op cp cq pq mq ann

end SmoothBoundary

end PlasmaLean.Circular.CoilControl
