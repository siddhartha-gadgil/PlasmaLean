/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphJointControl
public import PlasmaLean.Design.CircularMovingTraceSplit
public import PlasmaLean.Design.CircularMovingGraphJetDefining

/-! # Longitude control from the shell circulation -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist.GraphMetric

open PhaseData Frequency CoilControl CoilControl.SmoothBoundary
open CurvedFace
open scoped RealInnerProductSpace
open AmbientShift
open scoped ContDiff

open TraceProduct Fields.CylAlgebra

/-- A field with zero surface pullback is realized by a gradient on the face.
The defining function permits a prescribed normal component without changing
the tangential differential. -/
theorem normal_repair (i : CurvedFace) (E : Space → Space)
    (c : ∀ q, ContDiffAt ℝ 1 E (i.toTestFace.map q))
    (t : ∀ q v, ⟪E (i.toTestFace.map q),fderiv ℝ i.toTestFace.map q v⟫ = 0) :
    ∃ f : Space → ℝ, (∀ q, ContDiffAt ℝ 1 f (i.toTestFace.map q)) ∧
      ∀ q, gradient f (i.toTestFace.map q) = E (i.toTestFace.map q) := by
  obtain ⟨d,cd,_,_,h⟩ := i.signed_defining isClosed_empty (by simp)
  let g := fun x => ⟪E x,gradient d x⟫
  have cg (q) : ContDiffAt ℝ 1 g (i.toTestFace.map q) :=
    (c q).inner ℝ (gradient_test (cd.of_le (by norm_num))).1.contDiffAt
  refine ⟨fun x => d x * g x,fun q =>
    (cd.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 8)).contDiffAt.mul (cg q),?_⟩
  intro q
  have sur : Function.Surjective (fderiv ℝ i.tube (0,q)) :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank cartEquiv.toLinearEquiv.finrank_eq).mp
      (i.tube_imm i.normal_analytic q)
  apply ext_inner_right ℝ
  intro v
  obtain ⟨w,rfl⟩ := sur v
  rw [inner_gradient_left,fderiv_fun_mul (cd.differentiable (by norm_num) _)
    ((cg q).differentiableAt one_ne_zero),(h q).1,zero_smul,zero_add,
    smul_apply,← inner_gradient_left,(h q).2]
  simp only [g,(h q).2,i.tube_deriv i.normal_analytic,inner_add_right,t,real_inner_smul_right,
    inner_neg_right,real_inner_self_eq_norm_sq,i.unit,one_pow,smul_eq_mul]
  rw [real_inner_comm (fderiv ℝ i.toTestFace.map q w.2),i.normal]
  ring

set_option maxHeartbeats 600000 in
/-- Normalize the toroidal period and remove the exact part of the trace,
including its full ambient normal component. -/
theorem shell_longitude (i : CurvedFace) (pos : ∀ a b, 0 < i.R a b)
    {Ω : Set Space} {B : Space → Space} (vac : VacuumField Ω B)
    (mem : ∀ q, i.toTestFace.map q ∈ Ω)
    (mer : poloidalPeriod B i.R i.z 0 = 0)
    (lon : toroidalPeriod B i.R i.z 0 ≠ 0) :
    let a := toroidalPeriod B i.R i.z 0 / (2*π)
    ∃ f : Space → ℝ, (∀ q, ContDiffAt ℝ 1 f (i.toTestFace.map q)) ∧
      ∀ q, (longitudeField + gradient f) (i.toTestFace.map q) =
        a⁻¹ • B (i.toTestFace.map q) := by
  intro a
  have nz : a ≠ 0 := div_ne_zero lon (by positivity)
  obtain ⟨g,cg,h⟩ := i.trace_split vac mem mer
  let E := fun x => a⁻¹ • B x - longitudeField x - a⁻¹ • gradient g x
  have ce (q) : ContDiffAt ℝ 1 E (i.toTestFace.map q) := by
    obtain ⟨U,op,inc,c,_⟩ := longitude_closed
    have m : i.toTestFace.map q ∈ CylAlgebra.domain := by
      change 0 < (i.R q.1 q.2 * cos q.2)^2 + (i.R q.1 q.2 * sin q.2)^2
      rw [mul_pow,mul_pow,← mul_add,cos_sq_add_sin_sq,mul_one]
      exact pow_pos (pos _ _) _
    have r : ContDiffAt ℝ 1 B (i.toTestFace.map q) := (vac.analyticOnNhd _ (mem q)).contDiffAt
    exact (((show ContDiffAt ℝ 1 (fun _ : Space => a⁻¹) (i.toTestFace.map q) from contDiffAt_const).smul r).sub
      (c.contDiffAt (op.mem_nhds (inc m)))).sub
      ((show ContDiffAt ℝ 1 (fun _ : Space => a⁻¹) (i.toTestFace.map q) from contDiffAt_const).smul (gradient_test cg).1.contDiffAt)
  have te (q v) : ⟪E (i.toTestFace.map q),fderiv ℝ i.toTestFace.map q v⟫ = 0 := by
    have z := h q
    rw [← i.pull_gradient g (fun x _ => cg.differentiable (by norm_num) x) q,
      ← i.longitude_pull pos q] at z
    have p := DFunLike.congr_fun z v
    simp only [torusForm,ContinuousLinearMap.comp_apply,add_apply,smul_apply,innerSL_apply_apply,
      smul_eq_mul] at p
    simp only [E,inner_sub_left,real_inner_smul_left]
    change ⟪B (i.toTestFace.map q),fderiv ℝ i.toTestFace.map q v⟫ =
      ⟪gradient g (i.toTestFace.map q),fderiv ℝ i.toTestFace.map q v⟫ + a * ⟪longitudeField (i.toTestFace.map q),fderiv ℝ i.toTestFace.map q v⟫ at p
    rw [p]
    rw [mul_add,inv_mul_cancel_left₀ nz]
    ring
  obtain ⟨b,cb,hb⟩ := normal_repair i E ce te
  refine ⟨a⁻¹ • g + b,fun q =>
    ((show ContDiffAt ℝ 1 (fun _ : Space => a⁻¹) (i.toTestFace.map q) from contDiffAt_const).smul (cg.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)).contDiffAt).add (cb q),fun q => ?_⟩
  have e : gradient (a⁻¹ • g + b) (i.toTestFace.map q) =
      a⁻¹ • gradient g (i.toTestFace.map q) + gradient b (i.toTestFace.map q) := by
    apply ext_inner_right ℝ
    intro y
    rw [inner_gradient_left,inner_add_left,real_inner_smul_left,inner_gradient_left,
      inner_gradient_left,fderiv_add (cg.differentiable (by norm_num) _ |>.const_smul _)
      ((cb q).differentiableAt one_ne_zero),fderiv_const_smul (cg.differentiable (by norm_num) _),
      add_apply,smul_apply,smul_eq_mul]
  rw [Pi.add_apply,e,hb]
  unfold E
  abel

/-- The normalized shell ray supplies the precise longitude variation required
by the equilibrium theorem without changing the incident data. -/
theorem shell_control {J : Type*} [NormedAddCommGroup J] [NormedSpace ℝ J]
    (i : CurvedFace) (A B : SurfacePair → VectorModes) (h : J) (l : ℝ)
    (base : (spectralTrace (s := 18) (by norm_num)).Reference i A B 0)
    (pos : ∀ a b, 0 < i.R a b)
    {Ω : Set Space} (vac : VacuumField Ω i.Y)
    (mem : ∀ q, i.toTestFace.map q ∈ Ω)
    (mer : poloidalPeriod i.Y i.R i.z 0 = 0)
    (lon : toroidalPeriod i.Y i.R i.z 0 ≠ 0) :
    let c := l⁻¹ * (toroidalPeriod i.Y i.R i.z 0 / (2*π))⁻¹
    ∃ f : Space → ℝ, (∀ q, ContDiffAt ℝ 1 f (i.toTestFace.map q)) ∧
      i.FieldChange (spectralTrace (s := 18) (by norm_num))
        (innerControl A) (shellControl c B) (periodPath SurfacePair h)
        (l⁻¹ • (longitudeField + gradient f)) := by
  intro c
  obtain ⟨f,cf,e⟩ := shell_longitude i pos vac mem mer lon
  have r := shell_period i A B h c base
  refine ⟨f,cf,r.1,fun q => ?_⟩
  rw [Pi.smul_apply,e,← mul_smul]
  exact r.2 q

end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
