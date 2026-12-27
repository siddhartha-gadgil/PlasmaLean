/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphExitChartFlux
public import PlasmaLean.Design.CircularMovingGraphSidePatch
public import PlasmaLean.Design.CircularMovingFluxOrientation

/-! # The absorbing wall of a curved torus in straight angles -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open PolynomialField Vacuum Design.RationalStellarator Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton
namespace Persist.Bath
open PhaseData CoilControl CoilControl.SmoothBoundary GraphMetric
open scoped RealInnerProductSpace

/-- Each seam occurs exactly once. -/
def wallCell : Set Plane := Ico 0 (2*π) ×ˢ Ico 0 (2*π)

private theorem seam {x y : ℝ} (a : x ∈ Ico 0 (2*π)) (b : y ∈ Ico 0 (2*π))
    (k : ℤ) (e : y = x + 2*π*k) : x = y := by
  have u := existsUnique_sub_zsmul_mem_Ico two_pi_pos y 0
  have m : y - k • (2*π) ∈ Ico 0 (0 + 2*π) := by
    rw [e,zsmul_eq_mul,mul_comm (k:ℝ),add_sub_cancel_right,zero_add]
    exact a
  have n : y - (0:ℤ) • (2*π) ∈ Ico 0 (0 + 2*π) := by simpa
  simpa [u.unique m n] using e.symm

variable (i : CurvedFace) (oi : i.Outward (core i.R i.z))
include oi

theorem torus_exit : ExitChart (core i.R i.z) i.toTestFace.map wallCell := by
  have op : IsOpen (core i.R i.z) :=
    i.emb.periodicTorus.isCompact_range_torusMap.isClosed.isOpen_compl.pathComponentIn _
  refine ⟨op,fun q => (i.ak q trivial).differentiableAt,
    measurableSet_Ico.prod measurableSet_Ico,?_,?_,?_⟩
  · intro q _
    rw [op.frontier_eq,i.closure_core_eq oi]
    have h : i.toTestFace.map q ∈ range i.toTestFace.map := ⟨q,rfl⟩
    exact ⟨.inr h,disjoint_right.mp i.core_off h⟩
  · intro p hp q hq e
    obtain ⟨m,n,eq⟩ := i.emb.injective p q e
    exact Prod.ext (seam hp.1 hq.1 m (congrArg Prod.fst eq))
      (seam hp.2 hq.2 n (congrArg Prod.snd eq))
  intro x hx
  obtain ⟨q,rfl⟩ := frontier_core oi hx
  obtain ⟨m,hm,_⟩ := existsUnique_sub_zsmul_mem_Ico two_pi_pos q.1 0
  obtain ⟨n,hn,_⟩ := existsUnique_sub_zsmul_mem_Ico two_pi_pos q.2 0
  refine ⟨q + (2*π*((-m:ℤ):ℝ),2*π*((-n:ℤ):ℝ)),⟨?_,?_⟩,
    periodic_add_int i.emb.periodicTorus.torusMap_add_θ i.emb.periodicTorus.torusMap_add_φ q (-m) (-n)⟩
  · simpa [zsmul_eq_mul,mul_comm (m:ℝ),sub_eq_add_neg] using hm
  · simpa [zsmul_eq_mul,mul_comm (n:ℝ),sub_eq_add_neg] using hn

private theorem torus_level (q : Plane) :
    ∃ g : Space → ℝ, HasFDerivAt g (innerSL ℝ (-i.N q)) (i.toTestFace.map q) ∧
      g (i.toTestFace.map q) = 0 ∧
      ∀ᶠ x in 𝓝 (i.toTestFace.map q), x ∈ closure (core i.R i.z) → g x ≤ 0 := by
  obtain ⟨D,an,left,right,_⟩ := i.tube_inverse q
  have zero : i.tube (0,q) = i.toTestFace.map q := by simp [CurvedFace.tube,CurvedFace.ray]
  have base : D (i.toTestFace.map q) = (0,q) := by rw [← zero]; exact left.self_of_nhds
  let g := fun x => (D x).1
  have d := an.differentiableAt.hasFDerivAt.fst
  refine ⟨g,?_,by simp [g,base],?_⟩
  · have dt := (i.tube_analytic i.normal_analytic (0,q) trivial).differentiableAt.hasFDerivAt
    have l := (show HasFDerivAt g (fderiv ℝ g (i.tube (0,q))) (i.tube (0,q)) by
      rw [zero]; exact d.differentiableAt.hasFDerivAt).comp (0,q) dt
    have e : g ∘ i.tube =ᶠ[𝓝 ((0:ℝ),q)] Prod.fst :=
      left.mono fun _ h => congrArg Prod.fst h
    have eq := l.unique ((hasFDerivAt_fst (𝕜 := ℝ)).congr_of_eventuallyEq e)
    rw [zero] at eq
    have sur : Function.Surjective (fderiv ℝ i.tube (0,q)) :=
      (LinearMap.injective_iff_surjective_of_finrank_eq_finrank cartEquiv.toLinearEquiv.finrank_eq).mp
        (i.tube_imm i.normal_analytic q)
    have idn : fderiv ℝ g (i.toTestFace.map q) = innerSL ℝ (-i.N q) := by
      apply ContinuousLinearMap.ext
      intro v
      obtain ⟨u,rfl⟩ := sur v
      have a := DFunLike.congr_fun eq u
      change fderiv ℝ g (i.toTestFace.map q) (fderiv ℝ i.tube (0,q) u) = u.1 at a
      rw [a,innerSL_apply_apply,i.tube_deriv i.normal_analytic,inner_add_right,
        inner_neg_left,real_inner_comm (fderiv ℝ i.toTestFace.map q u.2) (i.N q),i.normal,
        real_inner_smul_right,real_inner_self_eq_norm_sq,norm_neg,i.unit]
      ring
    rw [← idn]
    exact d.differentiableAt.hasFDerivAt
  have a := an.continuousAt
  rw [ContinuousAt,base] at a
  filter_upwards [a.eventually (tube_sides i oi q),right] with x h hx cl
  by_contra! pos
  have bad := h.2.mpr pos
  rw [hx,interior_compl] at bad
  exact bad cl

/-- The wall normal used by the inward tube is negated to face the exterior. -/
theorem torus_outward : (torus_exit i oi).Outward (fun q => -i.N q) i.area := by
  refine ⟨fun q _ => (norm_neg _).trans (i.unit q),fun q _ => jac_positive i.toClockFace q,?_,?_⟩
  · obtain ⟨σ,abs,eq⟩ := i.flux_orientation
    intro q _
    refine ⟨-(σ*i.area q),?_,by rw [eq,neg_smul,smul_neg,neg_neg]⟩
    rw [abs_neg,abs_mul,abs,one_mul,abs_of_pos (show 0 < i.area q from jac_positive i.toClockFace q)]
  intro q _
  obtain ⟨g,d,e,h⟩ := torus_level i oi q
  exact ⟨g,1,one_pos,by rwa [one_smul],e,h.mono fun x a m => a (subset_closure m)⟩

/-- The same two angular derivatives span all grazing velocities. -/
theorem torus_grazing : Nonempty (GrazingWall (core i.R i.z)) := by
  refine ⟨GrazingWall.ofParam i.toTestFace.map (i.emb.contDiff_torusMap) ?_⟩
  intro x hx
  obtain ⟨q,rfl⟩ := frontier_core oi hx
  obtain ⟨g,d,e,h⟩ := torus_level i oi q
  refine ⟨q,-g,rfl,d.neg.differentiableAt,by simp [e],
    h.mono fun x a m => neg_nonneg.mpr (a m),?_⟩
  intro v hv
  have sur : Function.Surjective (fderiv ℝ i.tube (0,q)) :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank cartEquiv.toLinearEquiv.finrank_eq).mp
      (i.tube_imm i.normal_analytic q)
  obtain ⟨u,rfl⟩ := sur v
  rw [d.neg.fderiv] at hv
  change -⟪-i.N q,fderiv ℝ i.tube (0,q) u⟫ = 0 at hv
  rw [neg_eq_zero,
    i.tube_deriv i.normal_analytic,inner_add_right,inner_neg_left,
    real_inner_comm (fderiv ℝ i.toTestFace.map q u.2) (i.N q),i.normal,real_inner_smul_right,
    real_inner_self_eq_norm_sq,norm_neg,i.unit] at hv
  have z : u.1 = 0 := by linarith
  exact ⟨u.2,by rw [i.tube_deriv i.normal_analytic,z,zero_smul,add_zero]⟩

end Persist.Bath
end PlasmaLean.Circular.Construction.Flow
