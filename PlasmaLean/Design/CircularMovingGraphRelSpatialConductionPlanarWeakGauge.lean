/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialConductionPlanarWeakLimit

/-! # The meridional one-form and its exact correction -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Bath.Burn Bath.Burn.Rel Rel.Mild
open Fields MeasureTheory Set Filter Topology Metric Flight Flight.Species Real
open scoped RealInnerProductSpace Interval
namespace Conduction.PlanarResponse
open Planar.Line Rel.Average Rel.Collision

open Planar Planar.Kinetic
open scoped ContDiff
open Rel.Kernel Rel.Kernel.Local Rel.Kernel.Local.Reaction Column Column.Change
open Column.Change.Kato
namespace Opening

variable {T e M P D Z L : ℝ} {d : Calibrated} {par : Parameters}
    {angle : Fin 6 → ℝ → ℝ} {H : ℝ → Space} {l r₀ : Seed (charges e)}
    {h C R U : ℝ} {z : ℝ × ℝ} {v : ℝ} {i : Fin 6}

open Pulse Pulse.Discrepancy Pulse.Discrepancy.Rays Pulse.Discrepancy.Rays.Maxwell
open Column.Sheet CoilControl MaxwellGroup RelBackground
open Rel.Transfer (Sensors)
open Spatial

open Forms Vacuum Design.RationalStellarator Rotation
open scoped NNReal

variable {Ψ : Space ≃ₜ Space} {j : CurvedFace} {q : AnglePoint}

open PhaseData Fields.QSRank CurvedFace CoilControl.SmoothBoundary

theorem longitude_smooth {x : Space} (h : x ∈ domain) :
    ContDiffAt ℝ 3 longitudeField x := by
  let a (x : Space) := x 0
  let b (x : Space) := x 1
  have ca : ContDiff ℝ 4 a := (EuclideanSpace.proj 0 : Space →L[ℝ] ℝ).contDiff
  have cb : ContDiff ℝ 4 b := (EuclideanSpace.proj 1 : Space →L[ℝ] ℝ).contDiff
  have ga : ContDiff ℝ 3 (_root_.gradient a) := GraphJet.grad_reg (by norm_num; exact ca)
  have gb : ContDiff ℝ 3 (_root_.gradient b) := GraphJet.grad_reg (by norm_num; exact cb)
  have u : ContDiff ℝ 3 a := ca.of_le (by norm_num)
  have v : ContDiff ℝ 3 b := cb.of_le (by norm_num)
  have d : ContDiff ℝ 3 (fun z => a z ^ 2 + b z ^ 2) := (u.pow 2).add (v.pow 2)
  have m : a x ^ 2 + b x ^ 2 ≠ 0 := (show 0 < r2 x from h).ne'
  exact (d.contDiffAt.inv m).smul ((u.smul gb).sub (v.smul ga)).contDiffAt

theorem corrected_closed {χ : Space → ℝ} (c : ContDiff ℝ 3 χ) {x : Space} (h : x ∈ domain) :
    ContDiffAt ℝ 2 (longitudeField - _root_.gradient χ) x ∧
      fieldCurl (longitudeField - _root_.gradient χ) x = 0 := by
  have d : ContDiff ℝ 2 (_root_.gradient χ) := GraphJet.grad_reg (by norm_num; exact c)
  have l : ContDiffAt ℝ 2 longitudeField x := (longitude_smooth h).of_le (by norm_num)
  refine ⟨l.sub d.contDiffAt,?_⟩
  obtain ⟨_,_,sub,_,curl⟩ := longitude_closed
  have z := (gradient_test (c.of_le (by norm_num))).2 x
  rw [fieldCurl,fderiv_sub (l.differentiableAt (by norm_num)) (d.differentiable (by norm_num) _),
    sub_eq_add_neg,← neg_one_smul ℝ (fderiv ℝ (_root_.gradient χ) x),CylAlgebra.curlOp_add,
    CylAlgebra.curlOp_smul,curl _ (sub h),z,smul_zero,add_zero]

theorem PhysicalFace.axis (a : PhysicalFace Ψ j) (q : Plane) :
    movedPoint Ψ j q ∈ domain := by
  obtain ⟨R,z,e,m⟩ := a.shape
  rw [m]
  change 0 < (R q.1 q.2 * cos q.2)^2 + (R q.1 q.2 * sin q.2)^2
  rw [mul_pow,mul_pow,← mul_add,cos_sq_add_sin_sq,mul_one]
  exact sq_pos_of_ne_zero (surface_axial e q)

theorem PhysicalFace.gauge (a : PhysicalFace Ψ j)
    {K : Set Space} (ck : IsClosed K) (off : Disjoint K (range (movedPoint Ψ j))) :
    ∃ g : Space → ℝ, ContDiff ℝ 3 g ∧ HasCompactSupport g ∧ Disjoint K (tsupport g) ∧
      (∀ q, g (movedPoint Ψ j q) = 0) ∧ Tracks Ψ j (longitudeField - _root_.gradient g) := by
  let b (q : Plane) := ⟪longitudeField (movedPoint Ψ j q),movedNormal Ψ j q⟫
  have c : ContDiff ℝ 3 b := by
    apply contDiff_iff_contDiffAt.mpr
    intro q
    have p : ContDiff ℝ 3 (movedPoint Ψ j) := (a.reg.point_smooth j).of_le (by norm_num)
    have n : ContDiff ℝ 3 (movedNormal Ψ j) := (a.reg.normal_smooth j).of_le (by norm_num)
    exact ((longitude_smooth (a.axis q)).comp q p.contDiffAt).inner ℝ n.contDiffAt
  have per (p q : Plane) (e : j.toTestFace.map p = j.toTestFace.map q) : b p = b q := by
    simp only [b,movedPoint,e,movedNormal_descends Ψ j p q e]
  obtain ⟨G,h,_,_,eg⟩ := a.reg.trace j (n := 3) (u := b) (by norm_num)
    (by simpa using c) per ck off
  obtain ⟨d,s,k,m,ed⟩ := a.reg.defining j ck off
  have cg : ContDiff ℝ 3 G := by simpa using h
  have cd : ContDiff ℝ 3 d := s.of_le (by norm_num)
  have sub : tsupport (d*G) ⊆ tsupport d :=
    closure_mono (fun x a => fun z => a (by simp [show d x = 0 from z]))
  refine ⟨d*G,cd.mul cg,k.mul_right,m.mono_right sub,fun q => ?_,fun q => ?_⟩
  · simp [(ed q).1]
  have eq : _root_.gradient (d*G) (movedPoint Ψ j q) = b q • movedNormal Ψ j q := by
    apply ext_inner_right ℝ
    intro v
    rw [inner_gradient_left,fderiv_mul (cd.differentiable (by norm_num) _)
      (cg.differentiable (by norm_num) _),(ed q).1,eg,zero_smul,zero_add,real_inner_smul_left,
      ← (ed q).2,inner_gradient_left]
    rfl
  simp only [Pi.sub_apply,eq,b,outward,inner_neg_right,neg_smul,smul_neg,neg_neg]

end Opening

end Conduction.PlanarResponse
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
