/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallL2ThinCost

/-! # Arbitrary normal Fourier data are invisible to volume tests -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

open PhaseData Stress Metric Persist

namespace Persist.GraphMetric.WallL2

open CoilControl SmoothBoundary Frequency CurvedFace Fields.QSRank
open scoped Classical ComplexConjugate RealInnerProductSpace ContDiff ENNReal


namespace Thin
variable {i o : CurvedFace} {A : Map3} {f : Label} {E : ℝ} {U : Set Space}

theorem produce (i o : CurvedFace)
    (off : Disjoint (range o.toTestFace.map) (range i.toTestFace.map))
    {b : Label} (c : ContDiff ℝ 2 b) (p : Periodic b) :
    ∃ d : Space → ℝ, ContDiff ℝ 2 d ∧
      (∀ q, d (i.toTestFace.map q) = 0 ∧ gradient d (i.toTestFace.map q) = b q • i.N q) ∧
      ∀ q, gradient d (o.toTestFace.map q) = 0 := by
  have desc (x y : Plane) (h : i.toTestFace.map x = i.toTestFace.map y) : b x = b y := by
    obtain ⟨a,k,rfl⟩ := i.emb.injective x y h
    exact (periodic_add_int (f:=b) (fun q => by rcases q with ⟨r,s⟩; simpa using p.1 r s)
      (fun q => by rcases q with ⟨r,s⟩; simpa using p.2 r s) x a k).symm
  obtain ⟨d,cd,_,dis,h⟩ := i.normal_trace_order (n:=2) (by norm_num) (a:=fun _ => 0)
    contDiff_const c (fun _ _ _ => rfl) desc o.emb.periodicTorus.isCompact_range_torusMap.isClosed off
  refine ⟨d,cd,fun q => ⟨(h q).1,?_⟩,?_⟩
  · have t : d ∘ i.toTestFace.map = fun _ => 0 := funext fun q => (h q).1
    have s := fderiv_comp q (cd.differentiable (by norm_num) (i.toTestFace.map q))
      (show DifferentiableAt ℝ i.toTestFace.map q from (i.ak _ trivial).differentiableAt)
    rw [t,fderiv_const_apply] at s
    have sur : Function.Surjective (fderiv ℝ i.tube (0,q)) :=
      (LinearMap.injective_iff_surjective_of_finrank_eq_finrank cartEquiv.toLinearEquiv.finrank_eq).mp
        (i.tube_imm i.normal_analytic q)
    apply ext_inner_right ℝ
    intro v
    obtain ⟨w,rfl⟩ := sur v
    have tang : ⟪gradient d (i.toTestFace.map q), fderiv ℝ i.toTestFace.map q w.2⟫ = 0 := by
      rw [inner_gradient_left]
      exact (DFunLike.congr_fun s w.2).symm
    rw [i.tube_deriv i.normal_analytic,real_inner_smul_left,inner_add_right,
      inner_add_right,tang,real_inner_comm (fderiv ℝ i.toTestFace.map q w.2) (i.N q),
      i.normal,real_inner_smul_right,real_inner_smul_right,inner_neg_right,
      inner_neg_right,(h q).2,real_inner_self_eq_norm_sq,i.unit]
    ring
  intro q
  have e : o.toTestFace.map q ∉ tsupport d := disjoint_left.mp dis (mem_range_self _)
  apply ext_inner_right ℝ
  intro z
  rw [inner_gradient_left,fderiv_of_notMem_tsupport ℝ e,inner_zero_left]
  rfl

/-- A bounded volume response cannot pay for a nonzero normal sheet load. -/
theorem annihilate (off : Disjoint (range o.toTestFace.map) (range i.toTestFace.map))
    (cp : IsCompact (closure U))
    (t : ∀ T, ClosedTest (closure U) T → (∀ q, T (o.toTestFace.map q) = 0) →
      (i.loadWork f A T)^2 ≤ E * ∫ x in U, ‖T x‖^2)
    {b : Label} (c : ContDiff ℝ 2 b) (p : Periodic b) :
    (∫ q, (f q * ⟪A q,i.N q⟫) * b q ∂cellMeasure) = 0 := by
  obtain ⟨d,cd,inn,out⟩ := produce i o off c p
  have r := (vanishing_cost cd cp).const_mul E
  rw [mul_zero] at r
  apply eq_zero_of_pow_eq_zero (n:=2)
  apply le_antisymm _ (sq_nonneg _)
  apply le_of_tendsto_of_tendsto tendsto_const_nhds r
  filter_upwards with n
  have z := t _ (test cd n) (fun q => by rw [grad cd,out,smul_zero])
  convert z using 2
  unfold loadWork
  apply integral_congr_ae
  filter_upwards with q
  rw [on_face cd (inn q).1,(inn q).2,real_inner_smul_right]
  ring

end Thin

end Persist.GraphMetric.WallL2
end PlasmaLean.Circular.Construction.Flow
