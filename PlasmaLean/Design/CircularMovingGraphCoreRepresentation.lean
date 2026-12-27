/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphLoopPressure

/-! # Newton kernel representation in the moving plasma core -/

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

open Metric


open Frequency



open Stress Fields.CylAlgebra

open TraceProduct

open CoilControl.Newtonian

private theorem det_triple (A : Space →L[ℝ] Space) :
    A.det = inner ℝ (cross (A (coordVec 0)) (A (coordVec 1))) (A (coordVec 2)) := by
  change LinearMap.det A.toLinearMap = _
  rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis,Matrix.det_fin_three]
  simp [LinearMap.toMatrix_apply,coordVec,cross,crossProduct,PiLp.inner_apply,Fin.sum_univ_three]
  ring

private theorem det_transform (L : Space →L[ℝ] Space) (u v w : Space) :
    ⟪cross (L u) (L v), L w⟫ = L.det * ⟪cross u v,w⟫ := by
  let B : Space →L[ℝ] Space :=
    (EuclideanSpace.proj 0).smulRight u + (EuclideanSpace.proj 1).smulRight v +
    (EuclideanSpace.proj 2).smulRight w
  have h : (L.comp B).det = L.det * B.det := by
    exact LinearMap.det_comp L.toLinearMap B.toLinearMap
  rw [det_triple,det_triple B] at h
  simpa [B,coordVec] using h


/-- Oriented scalar Newton kernel for a single field component. -/
def coreKernel (K A : Plane → Space) (y u : Space) (q : Plane) : ℝ :=
  let B := A q
  let L := inverseCube (y - K q)
  ⟪⟪L,u⟫ • B - (⟪L,B⟫ • u - ⟪B,u⟫ • L),
    cross (fderiv ℝ K q (1,0)) (fderiv ℝ K q (0,1))⟫

section
variable (i : CurvedFace) {σ : ℝ}
    (ori : ∀ q, cross (fderiv ℝ i.toTestFace.map q (1,0))
      (fderiv ℝ i.toTestFace.map q (0,1)) = (σ*i.area q) • i.N q)
    {Ψ : Space ≃ₜ Space} (h : RegularMove Ψ)
include ori h

private theorem moved_oriented {K : Plane → Space}
    (chart : ∀ q, Ψ (i.toTestFace.map q) = K q) (A : Space → Space) (q : Plane) :
    ⟪A (K q),cross (fderiv ℝ K q (1,0)) (fderiv ℝ K q (0,1))⟫ =
      σ * SmoothBoundary.flux i (fluxPull Ψ A) q := by
  let J := fderiv ℝ Ψ (i.toTestFace.map q)
  let v := A (K q)
  have rot := det_transform J (fderiv ℝ i.toTestFace.map q (1,0))
    (fderiv ℝ i.toTestFace.map q (0,1)) (J.inverse v)
  rw [(h.invert _).self_apply_inverse,ori,real_inner_smul_left,real_inner_comm v _,
    real_inner_comm _ (i.N q)] at rot
  have dk : fderiv ℝ K q = J.comp (fderiv ℝ i.toTestFace.map q) := by
    rw [show K = Ψ ∘ i.toTestFace.map from (funext chart).symm]
    exact fderiv_comp q (h.smooth.differentiable (by norm_num) _) (i.ak q trivial).differentiableAt
  rw [dk,ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,
    SmoothBoundary.flux,fluxPull,chart,real_inner_smul_left]
  exact rot.trans (by unfold J v; ring)

private theorem core_identity
    (oi : i.Outward (core i.R i.z)) (ci : IsCompact (closure (core i.R i.z)))
    {K A : Plane → Space} {U : Set Space} {F : Space → Space}
    (f : SideVacuum U (Ψ '' core i.R i.z) F)
    (sub : closure (Ψ '' core i.R i.z) ⊆ U)
    (chart : ∀ q, Ψ (i.toTestFace.map q) = K q)
    (trace : ∀ q, F (K q) = A q)
    {y : Space} (hy : y ∈ Ψ '' core i.R i.z) (u : Space) :
    σ * Newtonian.mass * ⟪F y,u⟫ = ∫ q, coreKernel K A y u q ∂cellMeasure := by
  let D := Ψ '' core i.R i.z
  have op : IsOpen D := Ψ.isOpenMap _
    (i.emb.periodicTorus.isCompact_range_torusMap.isClosed.isOpen_compl.pathComponentIn _)
  have cp : IsCompact (closure D) := by
    unfold D
    rw [← Ψ.image_closure]
    exact ci.image Ψ.continuous
  have axis : circle 0 ∈ core i.R i.z := by
    obtain ⟨δ,pδ,r⟩ := oi
    exact mem_pathComponentIn_self
      (pathComponentIn_nonempty_iff.mp ⟨_,(r _ ⟨half_pos pδ,half_lt_self pδ⟩ 0).1⟩)
  obtain ⟨B,cb,_,eq⟩ := cut_regular cp f.isOpen sub (by norm_num) f.contDiffOn
  have same (q) : B (K q) = A q := by
    have b : K q ∈ closure D := by
      unfold D
      rw [← chart,← Ψ.image_closure,i.closure_core_eq oi]
      exact mem_image_of_mem _ (.inr (mem_range_self q))
    exact (eq _ b).self_of_nhds.trans (trace q)
  obtain ⟨δ,pd,ball⟩ := Metric.isOpen_iff.mp op y hy
  have bd (x) (hx : x ∉ D) : δ ≤ ‖x-y‖ := by
    by_contra! h
    exact hx (ball (by rwa [mem_ball,dist_eq_norm]))
  have bi (q) : δ ≤ ‖K q-y‖ := by
    apply bd
    rw [← chart]
    intro hx
    obtain ⟨z,hz,e⟩ := hx
    have s : i.toTestFace.map q ∈ core i.R i.z := (Ψ.injective e) ▸ hz
    exact pathComponentIn_subset s (mem_range_self q)
  have lim := density_limit y (u := fun x => ⟪B x,u⟫) (cb.continuous.inner continuous_const)
  rw [← (eq _ (subset_closure hy)).self_of_nhds]
  have lim' := lim.const_mul (-σ)
  convert tendsto_nhds_unique lim' (tendsto_const_nhds.congr' ?_) using 1
  · ring
  filter_upwards [self_mem_nhdsWithin,(eventually_lt_nhds pd).filter_mono nhdsWithin_le_nhds]
    with r hr rd
  change 0 < r at hr
  let L := (pole univ y hr).Y
  have id : EqOn (fieldDiv (tensor B L u)) (fun x => ⟪B x,u⟫ * -Newtonian.density y r x) D := by
    intro x hx
    have d : fieldDiv B x = 0 := by
      rw [fieldDiv,(eq _ (subset_closure hx)).fderiv_eq]
      exact f.div_eq_zero _ hx
    have c : fieldCurl B x = 0 := by
      rw [fieldCurl,(eq _ (subset_closure hx)).fderiv_eq]
      exact f.curl_eq_zero _ hx
    rw [tensor_div (cb.differentiable one_ne_zero x)
      ((pole univ y hr).cy.differentiable one_ne_zero x) c (pole_curl y hr x) d,pole_div]
    rfl
  have ga := h.gauss i oi axis ci (tensor_reg cb (pole univ y hr).cy u)
  erw [setIntegral_congr_fun op.measurableSet id] at ga
  have ed : (∫ x in D, ⟪B x,u⟫ * -Newtonian.density y r x) =
      ∫ x, ⟪B x,u⟫ * -Newtonian.density y r x := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro x hx
    simp [density_zero hr (rd.le.trans (bd x hx))]
  rw [ed] at ga
  change _ = -σ * (∫ x, ⟪B x,u⟫ * -Newtonian.density y r x)
  rw [ga,neg_mul_neg,movedFlux,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with q
  have e : inverseCube (y-K q) = L (K q) := by
    rw [show L (K q) = _ from (pole_outside univ y hr (rd.le.trans (bi q))).2,← neg_sub (K q) y]
    simp only [inverseCube,norm_neg,smul_neg]
  rw [← moved_oriented i ori h chart]
  simp only [tensor,same,coreKernel,e]

  rfl

end

/-- Recover the physical field at every point of the displaced core from
its realized trace and the displaced chart alone. -/
theorem core_representation (i : CurvedFace) (oi : i.Outward (core i.R i.z))
    (ci : IsCompact (closure (core i.R i.z))) {σ : ℝ}
    (ori : ∀ q, cross (fderiv ℝ i.toTestFace.map q (1,0))
      (fderiv ℝ i.toTestFace.map q (0,1)) = (σ*i.area q) • i.N q)
    {Ψ : Space ≃ₜ Space} (h : RegularMove Ψ)
    {K : Set Space} {n : ℕ} {l : ℝ} {j : CoilControl.Jet K n} {a b d e : Plane → Space}
    (v : TraceVacuum l j a b d e)
    (chart : ∀ q, Ψ (i.toTestFace.map q) = torusMap v.R v.z q)
    (im : Ψ '' core i.R i.z = core v.R v.z)
    {y : Space} (hy : y ∈ core v.R v.z) (u : Space) :
    σ * Newtonian.mass * ⟪v.F y,u⟫ =
      ∫ q, coreKernel (torusMap v.R v.z) (l • a) y u q ∂cellMeasure :=
  core_identity i ori h oi ci (U := v.U) (by rw [im]; exact v.coreVac)
    (by rw [im]; exact v.dom.first) chart v.trace₁ (by rwa [im]) u

/-- The reference field uses exactly the same kernel with the unperturbed chart. -/
theorem reference_representation (i : CurvedFace) (oi : i.Outward (core i.R i.z))
    (ci : IsCompact (closure (core i.R i.z))) {σ : ℝ}
    (ori : ∀ q, cross (fderiv ℝ i.toTestFace.map q (1,0))
      (fderiv ℝ i.toTestFace.map q (0,1)) = (σ*i.area q) • i.N q)
    {U : Set Space} (vac : VacuumField U i.X) (sub : closure (core i.R i.z) ⊆ U)
    (l : ℝ) {A : Plane → Space} (trace : ∀ q, A q = i.X (i.toTestFace.map q))
    {y : Space} (hy : y ∈ core i.R i.z) (u : Space) :
    σ * Newtonian.mass * ⟪l • i.X y,u⟫ =
      ∫ q, coreKernel i.toTestFace.map (l • A) y u q ∂cellMeasure := by
  have h : RegularMove (Homeomorph.refl Space) := by
    constructor
    · exact contDiff_id
    · intro x
      change (fderiv ℝ id x).IsInvertible
      rw [fderiv_id]
      exact ⟨ContinuousLinearEquiv.refl ℝ _,rfl⟩
    · intro x
      change 0 < (fderiv ℝ id x).det
      rw [fderiv_id]
      exact (show (0:ℝ) < 1 from one_pos).trans_eq (LinearMap.det_id.symm)
  have v := vac.smul l
  have im : Homeomorph.refl Space '' core i.R i.z = core i.R i.z := image_id _
  refine core_identity i ori h oi ci (U := U) (F := l • i.X) ?_
    (by rw [im]; exact sub) (fun _ => rfl) (fun q => by simp [trace]) (by rwa [im]) u
  rw [im]
  exact ⟨v.isOpen,v.contDiffOn.of_le (by norm_num),
    fun x hx => v.div_eq_zero x (sub (subset_closure hx)),
    fun x hx => v.curl_eq_zero x (sub (subset_closure hx))⟩

end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
