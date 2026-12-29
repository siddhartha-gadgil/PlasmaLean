/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphWallLinearAuditDefining

/-! # Strong transversality and first-order vanishing of the magnetic normal derivative -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist.GraphMetric
open PhaseData Frequency CoilControl CoilControl.SmoothBoundary CurvedFace
open scoped RealInnerProductSpace ContDiff
open Fields.QSRank
namespace WallLinear
open WallClose

namespace Audit

variable {Ψ : Space ≃ₜ Space} {D : Set Space} {i : CurvedFace}
    {d : Space → ℝ} {B : Space → Space} {a : ℝ}

theorem from_tube {P : Space → Prop} (Ψ : Space ≃ₜ Space) (i : CurvedFace) (q : Plane)
    (t : ∀ᶠ z : BoxPoint in 𝓝 (0,q), P (Ψ (i.tube z))) :
    ∀ᶠ x in 𝓝 (movedPoint Ψ i q), P x := by
  obtain ⟨T,c,l,r,_⟩ := i.tube_inverse q
  have m : T (i.toTestFace.map q) = (0,q) := by
    simpa [CurvedFace.tube,CurvedFace.ray] using l.self_of_nhds
  have v : Tendsto Ψ.symm (𝓝 (movedPoint Ψ i q)) (𝓝 (i.toTestFace.map q)) := by
    simpa [movedPoint] using Ψ.symm.continuous.tendsto (movedPoint Ψ i q)
  have u : Tendsto T (𝓝 (i.toTestFace.map q)) (𝓝 (0,q)) := m ▸ c.continuousAt
  filter_upwards [v.eventually r,(u.comp v).eventually t] with x hx tx
  simpa only [Function.comp_apply,hx,Ψ.apply_symm_apply] using tx

theorem Radial.zero (e : Radial Ψ i d a) (q : Plane) : d (movedPoint Ψ i q) = 0 := by
  simpa [movedPoint,CurvedFace.tube,CurvedFace.ray] using (e q).self_of_nhds

theorem Radial.side (e : Radial Ψ i d a) (s : SideSign Ψ i D a) (q : Plane) :
    ∀ᶠ x in 𝓝 (movedPoint Ψ i q), x ∈ D ↔ 0 < d x := by
  obtain ⟨δ,p,h⟩ := s
  apply from_tube Ψ i q
  filter_upwards [e q,continuousAt_fst.abs.eventually
    (gt_mem_nhds (show |((0:ℝ),q).1| < δ by simpa using p))] with z hz t
  rw [hz]
  exact h z.1 t z.2

theorem Radial.regular (e : Radial Ψ i d a) (r : RegularMove Ψ) (c : ContDiff ℝ 2 d)
    (n : a ≠ 0) (q : Plane) : fderiv ℝ d (movedPoint Ψ i q) ≠ 0 := by
  let g (t : ℝ) := Ψ (i.tube (t,q))
  have cg : ContDiff ℝ 1 g :=
    (r.smooth.of_le (by norm_num)).comp ((i.tube_analytic i.normal_analytic).contDiff.comp
      (contDiff_id.prodMk contDiff_const))
  have t : d ∘ g =ᶠ[𝓝 (0:ℝ)] (fun t => a*t) := by
    filter_upwards [(continuousAt_id.prodMk_nhds continuousAt_const).eventually (e q)]
      with x hx
    exact hx
  have h : HasDerivAt (d ∘ g) (fderiv ℝ d (g 0) (deriv g 0)) 0 :=
    (c.differentiable (by norm_num) _).hasFDerivAt.comp_hasDerivAt _
      (cg.differentiable one_ne_zero _).hasDerivAt
  have s := h.unique (((hasDerivAt_id' (0:ℝ)).const_mul a).congr_of_eventuallyEq t)
  intro z
  rw [show g 0 = movedPoint Ψ i q by simp [g,movedPoint,CurvedFace.tube,CurvedFace.ray],
    z,mul_one] at s
  exact n s.symm

theorem Radial.field (e : Radial Ψ i d a) (r : RegularMove Ψ) (c : ContDiff ℝ 2 d)
    (t : ∀ z : Plane, ∃ v, fderiv ℝ (movedPoint Ψ i) z v = B (movedPoint Ψ i z))
    (q : Plane) : fderiv ℝ d (movedPoint Ψ i q) (B (movedPoint Ψ i q)) = 0 := by
  obtain ⟨v,h⟩ := t q
  have z : d ∘ movedPoint Ψ i = (fun _ => 0) := funext e.zero
  have m := fderiv_comp q (c.differentiable (by norm_num) (movedPoint Ψ i q))
    ((r.point_smooth i).differentiable (by norm_num) q)
  rw [z,fderiv_const_apply] at m
  rw [← h]
  exact (DFunLike.congr_fun m v).symm

theorem Radial.tangent (e : Radial Ψ i d a) (r : RegularMove Ψ) (c : ContDiff ℝ 2 d)
    (n : |a| = 1) (t : ∀ z : Plane, ∃ v, fderiv ℝ (movedPoint Ψ i) z v = B (movedPoint Ψ i z))
    (q : Plane) (cb : ContDiffAt ℝ 1 B (movedPoint Ψ i q)) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ᶠ x in 𝓝 (movedPoint Ψ i q), ‖fderiv ℝ d x (B x)‖ ≤ L*|d x| := by
  let Y (x : Space) := fderiv ℝ d x (B x)
  let F (z : BoxPoint) := Ψ (i.tube z)
  have cf : ContDiff ℝ 1 F :=
    (r.smooth.of_le (by norm_num)).comp (i.tube_analytic i.normal_analytic).contDiff
  have b : ContDiffAt ℝ 1 Y (movedPoint Ψ i q) :=
    (c.fderiv_right (by norm_num : (1:ℕ∞ω)+1 ≤ 2)).contDiffAt.clm_apply cb
  have z (p : Plane) : F (0,p) = movedPoint Ψ i p := by
    simp [F,movedPoint,CurvedFace.tube,CurvedFace.ray]
  rw [← z] at b
  obtain ⟨K,S,m,h⟩ := (b.comp (0,q) cf.contDiffAt).exists_lipschitzOnWith
  refine ⟨K,K.coe_nonneg,from_tube Ψ i q ?_⟩
  have v : Tendsto (fun x : BoxPoint => ((0:ℝ),x.2)) (𝓝 (0,q)) (𝓝 (0,q)) :=
    tendsto_const_nhds.prodMk_nhds continuousAt_snd
  filter_upwards [m,v m,e q] with y hy k ey
  have l := h.dist_le_mul _ hy _ k
  change dist (Y (F y)) (Y (F (0,y.2))) ≤ _ at l
  rw [ey,abs_mul,n,one_mul]
  rw [z,show Y (movedPoint Ψ i y.2) = 0 from e.field r c t _,dist_zero_right] at l
  simpa [Y,F,Prod.dist_eq,Real.dist_eq] using l

end Audit
end WallLinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
