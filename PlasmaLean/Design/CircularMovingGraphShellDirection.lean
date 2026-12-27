/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphJointControl

/-! # Longitudinal pressure variation from mixed shell periods -/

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

/-- The period of the pullback in the flow direction, per unit angular time. -/
def flowPeriod (i : CurvedFace) :=
  poloidalPeriod i.Y i.R i.z 0 / (2*π) * i.ω + toroidalPeriod i.Y i.R i.z 0 / (2*π)

/-- The exact part of the pullback is periodic even when neither period vanishes. -/
theorem flow_split (i : CurvedFace) {Ω : Set Space} (vac : VacuumField Ω i.Y)
    (mem : ∀ q, i.toTestFace.map q ∈ Ω) :
    ∃ f : Space → ℝ, ContDiff ℝ 2 f ∧ ∀ q,
      torusForm i.Y i.R i.z q (i.ω,1) =
        fderiv ℝ (f ∘ i.toTestFace.map) q (i.ω,1) + flowPeriod i := by
  obtain ⟨g,pg,qg,dg⟩ := i.periodic_c2.exists_periodic_potential_of_curl_eq_zero vac.isOpen
    (vac.contDiffOn.of_le (by norm_num)) vac.curl_eq_zero mem 0 0
  have cb : ContDiff ℝ 1 (i.Y ∘ i.toTestFace.map) :=
    contDiff_iff_contDiffAt.mpr fun p => (i.ay p trivial).contDiffAt
  have cf : ContDiff ℝ 1 (torusForm i.Y i.R i.z) :=
    ((innerSL ℝ (E := Space)).contDiff.comp cb).clm_comp
      ((i.periodic_c2.contDiff_torusMap).fderiv_right (by norm_num))
  have cg : ContDiff ℝ 2 g := by
    rw [show (2 : WithTop ℕ∞) = 1+1 by norm_num,contDiff_succ_iff_fderiv]
    refine ⟨fun p => (dg p).differentiableAt,?_,?_⟩
    · simp
    · rw [show fderiv ℝ g = _ from funext fun p => (dg p).fderiv]
      exact (cf.sub contDiff_const).sub contDiff_const
  have de : i.Descends g := i.descends (fun x y => by simpa using pg (x,y))
    (fun x y => by simpa using qg (x,y))
  obtain ⟨f,reg,val⟩ := i.face_extension cg de
  refine ⟨f,reg,fun p => ?_⟩
  rw [show f ∘ i.toTestFace.map = g from funext val,(dg p).fderiv]
  simp only [flowPeriod,sub_apply,smul_apply,smul_eq_mul,
    show ContinuousLinearMap.fst ℝ ℝ ℝ (i.ω,1) = i.ω from rfl,
    show ContinuousLinearMap.snd ℝ ℝ ℝ (i.ω,1) = 1 from rfl]
  ring

/-- At a maximum of the periodic potential the drift is the strictly positive
speed times the squared length of the immersed flow vector. -/
theorem flow_pos (i : CurvedFace) {f : Space → ℝ} (cf : ContDiff ℝ 2 f)
    (eq : ∀ q, torusForm i.Y i.R i.z q (i.ω,1) =
        fderiv ℝ (f ∘ i.toTestFace.map) q (i.ω,1) + flowPeriod i) :
    0 < flowPeriod i := by
  obtain ⟨x,⟨q,rfl⟩,mx⟩ := i.emb.periodicTorus.isCompact_range_torusMap.exists_isMaxOn
    (range_nonempty _) cf.continuous.continuousOn
  have a : IsLocalMax (f ∘ i.toTestFace.map) q :=
    Eventually.of_forall fun p => mx (mem_range_self p)
  have z := eq q
  rw [a.fderiv_eq_zero,zero_apply,zero_add] at z
  rw [← z]
  change 0 < ⟪i.Y (i.toTestFace.map q),fderiv ℝ i.toTestFace.map q (i.ω,1)⟫
  rw [← i.vel q,map_smul,real_inner_smul_left]
  apply mul_pos (i.pos.trans_le (i.le q))
  apply real_inner_self_pos.mpr
  intro e
  have h : (i.ω, (1:ℝ)) = (0 : Plane) := i.emb.immersion q (e.trans (map_zero _).symm)
  exact one_ne_zero (congrArg Prod.snd h : (1:ℝ) = 0)

/-- For pressure measurements, a mixed circulation can always replace pure
longitude. The difference is perpendicular to the reference field on the face. -/
theorem shell_direction (i : CurvedFace) (pos : ∀ a b, 0 < i.R a b)
    {Ω : Set Space} (vac : VacuumField Ω i.Y)
    (mem : ∀ q, i.toTestFace.map q ∈ Ω) :
    0 < flowPeriod i ∧ ∃ f : Space → ℝ, ContDiff ℝ 2 f ∧ ∀ q,
      ⟪(longitudeField + gradient f) (i.toTestFace.map q),i.Y (i.toTestFace.map q)⟫ =
        ⟪((flowPeriod i)⁻¹ • i.Y) (i.toTestFace.map q),i.Y (i.toTestFace.map q)⟫ := by
  obtain ⟨g,cg,eg⟩ := flow_split i vac mem
  have p := flow_pos i cg eg
  let a := (flowPeriod i)⁻¹
  refine ⟨p,a • g,contDiff_const.smul cg,fun q => ?_⟩
  have f := eg q
  rw [← i.pull_gradient g (fun x _ => cg.differentiable (by norm_num) x) q] at f
  have l : ⟪longitudeField (i.toTestFace.map q),fderiv ℝ i.toTestFace.map q (i.ω,1)⟫ = 1 :=
    DFunLike.congr_fun (i.longitude_pull pos q) (i.ω,1)
  change ⟪i.Y (i.toTestFace.map q),fderiv ℝ i.toTestFace.map q (i.ω,1)⟫ =
    ⟪gradient g (i.toTestFace.map q),fderiv ℝ i.toTestFace.map q (i.ω,1)⟫ + flowPeriod i at f
  have m := i.vel q
  rw [map_smul] at m
  have k (x y : Space) : ⟪gradient (a • g) x,y⟫ = a * ⟪gradient g x,y⟫ := by
    rw [inner_gradient_left,inner_gradient_left,fderiv_const_smul
      (cg.differentiable (by norm_num) x),smul_apply,smul_eq_mul]
  rw [Pi.add_apply,Pi.smul_apply,inner_add_left,k,real_inner_smul_left]
  conv_lhs => rw [← m,real_inner_smul_right,real_inner_smul_right,l]
  have v := congrArg (fun z : Space => ⟪i.Y (i.toTestFace.map q),z⟫) m.symm
  rw [real_inner_smul_right,f] at v
  rw [v]
  unfold a
  field_simp [p.ne']
  ring

open TraceProduct

/-- With the drift normalization, scaling the shell gives precisely the
projected period change used by the pressure argument. -/
theorem shell_projected_change {J : Type*} [NormedAddCommGroup J] [NormedSpace ℝ J]
    (i : CurvedFace) (A B : SurfacePair → VectorModes) (h : J) (l : ℝ)
    (base : (spectralTrace (s := 18) (by norm_num)).Reference i A B 0)
    (pos : ∀ a b, 0 < i.R a b)
    {Ω : Set Space} (vac : VacuumField Ω i.Y)
    (mem : ∀ q, i.toTestFace.map q ∈ Ω) :
    let c := l⁻¹ * (flowPeriod i)⁻¹
    ∃ f : Space → ℝ, (∀ q, ContDiffAt ℝ 1 f (i.toTestFace.map q)) ∧
      i.ProjectedChange (spectralTrace (s := 18) (by norm_num))
        (innerControl A) (shellControl c B) (periodPath SurfacePair h)
        (l⁻¹ • (longitudeField + gradient f)) := by
  intro c
  obtain ⟨_,f,cf,e⟩ := shell_direction i pos vac mem
  refine ⟨f,fun _ => (cf.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)).contDiffAt,
    c • i.Y,shell_period i A B h c base,fun q => ?_⟩
  unfold c
  rw [mul_smul,Pi.smul_apply,Pi.smul_apply l⁻¹,real_inner_smul_left,
    real_inner_smul_left,e]

end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
