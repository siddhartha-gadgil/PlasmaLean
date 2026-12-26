/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphCascadeFrame

/-! # Sobolev propagation through the nonlinear conormal equation -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist
open Filter Topology
open Set Fields MeasureTheory
open scoped ShapeCoefficient RealInnerProductSpace

open Vacuum Fields.QSRank
namespace AmbientShift

open scoped ContDiff




open Metric


variable {U K V : Set Space} {P Q : AmbientShift} {v w z : gradientSpace U} {n : ℕ}
    {A : ShapeCoefficient}

open GraphMetric

/-- Compression of one bounded matrix field. -/
def matrix (U : Set Space) (A : ShapeCoefficient) :=
  GraphMetric.compress U (fun _ : ℝ => A) 0

/-- Divergence of a weak load on a compact window represented by Sobolev data. -/
def DivRep (V : Set Space) (n : ℕ) (f : gradientSpace U) :=
  ∃ g, WindowH V n g ∧ ∀ u : potentials, tsupport u.val ⊆ V →
    ⟪f,testMap U u⟫ = -(∫ x in V, u.val x * g x)

theorem dualRow_order {m : WithTop ℕ∞} {B : Space → Space →L[ℝ] Space}
    {Z : Space → Space} (ca : ContDiff ℝ m B) (cs : ContDiff ℝ m Z) :
    ContDiff ℝ m (dualRow B Z) := by
  let adj : (Space →L[ℝ] Space) →L[ℝ] (Space →L[ℝ] Space) :=
    ContinuousLinearMap.adjoint.toContinuousLinearEquiv.toContinuousLinearMap
  exact (adj.contDiff.comp ca).clm_apply cs

theorem scalarRate_order (P : AmbientShift) {Z : Space → Space}
    (c : ContDiff ℝ (↑n+1+1) Z) (a : VectorH V n v) (b : VectorH V n w) :
    WindowH V n (P.scalarRate Z v w) := by
  have c' : ContDiff ℝ (↑n+1) Z := c.of_le le_self_add
  have d : ContDiff ℝ (↑n+1) (fderiv ℝ P.generator) := P.generator_regular.fderiv_right (by simp)
  have e : ContDiff ℝ ∞ (fieldDiv P.generator) := by
    have h : ContDiff ℝ ∞ (fderiv ℝ P.generator) := P.generator_regular.fderiv_right (by simp)
    unfold fieldDiv divOp
    fun_prop
  have tr : ContDiff ℝ (↑n+1) (P.transportTest Z) :=
    (((e.of_le (by simp)).smul c').add
      ((c.fderiv_right le_rfl).clm_apply (P.generator_regular.of_le (by simp)))).sub
      (d.clm_apply c')
  exact (a.row_order tr).add (b.row_order c')

theorem fluxRate_order (P Q : AmbientShift) (T : Space)
    (ca : ContDiff ℝ (↑n+1+1) (⇑A)) (a : VectorH V n v) (b : VectorH V n w) (d : VectorH V n z) :
    WindowH V n (P.fluxRate Q T A (fun _ => 0) v w z) := by
  have c : ContDiff ℝ ∞ (gradient (P.frameVolume Q T)) :=
    (InnerProductSpace.toDual ℝ Space).symm.toContinuousLinearEquiv.toContinuousLinearMap.contDiff.comp
      ((P.frameVolume_regular Q T).fderiv_right (by simp))
  have y : ContDiff ℝ ∞ (fun x => cross (Q.generator x) T) :=
    (crossBilinear.contDiff.comp Q.generator_regular).clm_apply contDiff_const
  have x : ContDiff ℝ ∞ (fun p => cross T (P.generator p)) :=
    (crossBilinear T).contDiff.comp P.generator_regular
  unfold fluxRate
  simp only [mul_zero,zero_add]
  exact ((a.row_order (dualRow_order (ca.of_le le_self_add) (c.of_le (by simp)))).sub
    (P.scalarRate_order (dualRow_order ca (y.of_le (by simp))) a b)).sub
    (Q.scalarRate_order (dualRow_order ca (x.of_le (by simp))) a d)

/-- Recovery of one Cartesian order for a variable elliptic metric. -/
theorem conormal_succ (mu : MeasurableSet U) (ck : IsCompact K)
    (inv : ∀ t, P.move t '' U = U) (inq : ∀ t, Q.move t '' U = U)
    (nz : ∀ x ∈ K, ⟪P.angularNormal Q x,A x (P.angularNormal Q x)⟫ ≠ 0)
    (ca : ContDiff ℝ (↑n+1+1) (⇑A)) (rep : DivRep (U ∩ K) n (matrix U A v))
    (hw : HasDerivAt (fun t => P.pullGradient U t v) w 0)
    (hz : HasDerivAt (fun t => Q.pullGradient U t v) z 0)
    (a : VectorH (U ∩ K) n v) (b : VectorH (U ∩ K) n w) (d : VectorH (U ∩ K) n z) :
    VectorH (U ∩ K) (n+1) v := by
  have cn := P.angularNormal_smooth Q
  have cy := dualRow_order ca (cn.of_le (by simp))
  have non (x) (hx : x ∈ K) :
      ⟪P.angularNormal Q x, dualRow A (P.angularNormal Q) x⟫ ≠ 0 := by
    rw [real_inner_comm,dualRow_pair]
    exact nz x hx
  apply vectorH_frame_order mu ck (P.generator_regular.of_le (by simp))
    (Q.generator_regular.of_le (by simp)) (by simpa using cy) non
    (contraction_window mu inv ck hw b) (contraction_window mu inq ck hz d)
  have ma := matrix_row_mem cn.continuous ca.continuous v
  simp only [dualRow_pair]
  obtain ⟨g,cg,eq⟩ := rep
  refine WindowH.of_derivatives (ma.restrict inter_subset_left) (fun T => ?_)
  let F := P.fluxRate Q T A (fun _ => 0) v w z
  have mf : WindowH (U ∩ K) n F := P.fluxRate_order Q T ca a b d
  let r := P.frameVolume Q T
  have cr := P.frameVolume_regular Q T
  refine ⟨_,(cg.mul cr).add mf,?_⟩
  intro φ c k sub
  let u : potentials := ⟨φ*r,c.mul (cr.of_le (by simp)),k.mul_right⟩
  have su : tsupport u.val ⊆ U ∩ K := by
    refine Subset.trans (closure_mono ?_) sub
    intro x hx
    contrapose hx
    simp only [Function.mem_support,not_ne_iff] at hx ⊢
    simp [u,hx]
  have e := eq u su
  rw [matrix,compress_test_left] at e
  have ca1 : ContDiff ℝ 1 (⇑A) := ca.of_le (by exact_mod_cast (show 1 ≤ n+1+1 by omega))
  have res := P.flux_residual Q T mu inv inq ca1 hw hz c k (sub.trans inter_subset_left)
  rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero mu (inter_subset_left (t := K)) (fun x hx => by
    simp [(notMem_tsupport_iff_eventuallyEq.mp (mt (@sub x) hx.2)).fderiv_eq,Pi.zero_def]),
    setIntegral_eq_of_subset_of_forall_sdiff_eq_zero mu (inter_subset_left (t := K))
      (f := fun x => φ x * F x) (fun x hx => by
        simp [image_eq_zero_of_notMem_tsupport (mt (@sub x) hx.2)])] at res
  rw [res]
  change (∫ x in U, ⟪gradient u.val x,A x (v.val x)⟫) - (∫ x in U ∩ K, φ x * F x) = _
  rw [e]
  simp only [Pi.add_apply,mul_add]
  rw [integral_add ((cg.mul cr).mem.test c.continuous k) (mf.mem.test c.continuous k)]
  simp only [u,Pi.mul_apply,r,mul_assoc]
  ring

end AmbientShift
end PlasmaLean.Circular.Construction.Flow.Persist
