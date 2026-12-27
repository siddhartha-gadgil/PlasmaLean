/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelCapLaunch
public import PlasmaLean.Design.CircularMovingGraphTorusWall
public import PlasmaLean.Design.CircularMovingGraphCoilWall

/-! # Blow-up at moving points of the corrected interfaces -/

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


open Burn.Operating Bath.Burn
open Bath.Burn.Rel.Kernel



open Rel.Flight.Species Rel.Mild RelBackground MaxwellGroup
open Metric
namespace PlanarCap
variable (i : CurvedFace) (oi : i.Outward (core i.R i.z))

include oi in
theorem level (q : Plane) :
    ∃ g : Space → ℝ, ContDiffAt ℝ 1 g (i.toTestFace.map q) ∧
      HasFDerivAt g (innerSL ℝ (-i.N q)) (i.toTestFace.map q) ∧
      ∀ᶠ x in 𝓝 (i.toTestFace.map q),
        (x ∈ core i.R i.z ↔ g x < 0) ∧ (x ∈ (closure (core i.R i.z))ᶜ ↔ 0 < g x) := by
  obtain ⟨D,an,left,right,_⟩ := i.tube_inverse q
  have zero : i.tube (0,q) = i.toTestFace.map q := by simp [CurvedFace.tube,CurvedFace.ray]
  have base : D (i.toTestFace.map q) = (0,q) := by rw [← zero]; exact left.self_of_nhds
  let g := fun x => (D x).1
  have d := an.differentiableAt.hasFDerivAt.fst
  refine ⟨g,contDiffAt_fst.comp _ an.contDiffAt,?_,?_⟩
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
  filter_upwards [a.eventually (tube_sides i oi q),right] with x h hx
  rw [hx,interior_compl] at h
  exact h

variable {Ψ : Space ≃ₜ Space}
include oi in
theorem moved (r : RegularMove Ψ) (q : Plane) :
    ∃ g : Space → ℝ, HasStrictFDerivAt g (innerSL ℝ (-conormal Ψ i q)) (movedPoint Ψ i q) ∧
      ∀ᶠ x in 𝓝 (movedPoint Ψ i q),
        (x ∈ Ψ '' core i.R i.z ↔ g x < 0) ∧ (x ∈ (closure (Ψ '' core i.R i.z))ᶜ ↔ 0 < g x) := by
  obtain ⟨g,c,d,h⟩ := level i oi q
  have a := Ψ.symm.continuous.continuousAt (x:=movedPoint Ψ i q)
  rw [ContinuousAt,movedPoint,Ψ.symm_apply_apply] at a
  refine ⟨g ∘ Ψ.symm,?_,?_⟩
  · unfold movedPoint
    rw [← Ψ.symm_apply_apply (i.toTestFace.map q)] at c d
    apply (c.comp _ (r.backward.of_le (by norm_num : (1:ℕ∞ω) ≤ 15)).contDiffAt).hasStrictFDerivAt _ one_ne_zero
    have t := d.comp (Ψ (i.toTestFace.map q)) (r.backward.differentiable (by norm_num) _).hasFDerivAt
    rw [r.deriv_symm,Ψ.symm_apply_apply] at t
    convert t using 1
    ext v
    simp only [conormal,innerSL_apply_apply,inner_neg_left,
      ContinuousLinearMap.comp_apply,ContinuousLinearMap.adjoint_inner_left]
  filter_upwards [a.eventually h] with x hx
  rwa [← Ψ.image_closure,Ψ.image_eq_preimage_symm,Ψ.image_eq_preimage_symm]

open scoped Asymptotics

variable {L : ℕ → ℝ} {c d : ℕ → Space} {z w : Space}

def center (L : ℕ → ℝ) (c d : ℕ → Space) (n : ℕ) := L n • c n + d n

def zoom (L : ℕ → ℝ) (c d : ℕ → Space) (x : Space) (n : ℕ) :=
  Dilation.back (L n) (center L c d n + x)

theorem zoom_eq (p : Tendsto L atTop atTop) (x : Space) :
    ∀ᶠ n in atTop, zoom L c d x n = c n + (L n)⁻¹ • (d n+x) := by
  filter_upwards [p.eventually (eventually_gt_atTop 0)] with n hn
  simp only [zoom,Dilation.back,center,add_assoc,smul_add,inv_smul_smul₀ hn.ne']

theorem zoom_limit (p : Tendsto L atTop atTop) (a : Tendsto c atTop (𝓝 z))
    (b : Tendsto d atTop (𝓝 w)) (x : Space) : Tendsto (zoom L c d x) atTop (𝓝 z) := by
  have h := a.add ((tendsto_inv_atTop_zero.comp p).smul (b.add_const x))
  rw [zero_smul,add_zero] at h
  exact h.congr' ((zoom_eq (c:=c) (d:=d) p x).mono fun _ e => e.symm)

theorem profile {g : Space → ℝ} {f : Space →L[ℝ] ℝ} (dg : HasStrictFDerivAt g f z)
    (p : Tendsto L atTop atTop) (a : Tendsto c atTop (𝓝 z))
    (b : Tendsto d atTop (𝓝 w)) (e : ∀ᶠ n in atTop, g (c n) = 0) (x : Space) :
    Tendsto (fun n => L n * g (zoom L c d x n)) atTop (𝓝 (f (w+x))) := by
  have j := dg.isLittleO.comp_tendsto ((zoom_limit p a b x).prodMk_nhds a)
  have o : (fun n => zoom L c d x n - c n) =O[atTop] (fun n => (L n)⁻¹) := by
    apply Asymptotics.IsBigO.of_bound (‖w+x‖+1)
    filter_upwards [zoom_eq (c:=c) (d:=d) p x,(b.add_const x).norm.eventually
      (gt_mem_nhds (show ‖w+x‖ < ‖w+x‖+1 by linarith))] with n hn h
    rw [hn,add_sub_cancel_left,norm_smul,mul_comm]
    exact mul_le_mul_of_nonneg_right h.le (norm_nonneg _)
  have t := (j.trans_isBigO o).tendsto_div_nhds_zero.add
    (f.continuous.continuousAt.tendsto.comp (b.add_const x))
  rw [zero_add] at t
  apply t.congr'
  filter_upwards [zoom_eq (c:=c) (d:=d) p x,p.eventually (eventually_gt_atTop 0),e]
    with n hn hp he
  simp only [Function.comp_apply,he,sub_zero,hn,add_sub_cancel_left,map_smul,smul_eq_mul]
  field_simp
  ring

theorem nonzero_ae (v w : Space) (nv : v ≠ 0) :
    ∀ᵐ x, ⟪v,w+x⟫ ≠ 0 := by
  apply (measurePreserving_add_left volume w).quasiMeasurePreserving.ae
    (p:=fun x => ⟪v,x⟫ ≠ 0)
  rw [ae_iff]
  simp only [not_not]
  refine Measure.addHaar_submodule volume (innerSL ℝ v).ker ?_
  intro h
  have j : v ∈ (innerSL ℝ v).ker := by rw [h]; trivial
  exact nv (inner_self_eq_zero.mp (show ⟪v,v⟫ = 0 from j))

def SideLimit (L : ℕ → ℝ) (c d : ℕ → Space) (O J : Set Space) :=
  ∀ᵐ x, ∀ᶠ n in atTop, (zoom L c d x n ∈ O ↔ x ∈ J)

def insidePlane (v w : Space) := {x | 0 < ⟪v,w+x⟫}

include oi in
theorem side {O : Set Space} (r : RegularMove Ψ) (q : Plane)
    (op : IsOpen O) (dom : Ψ '' core i.R i.z = O) (p : Tendsto L atTop atTop)
    (a : Tendsto c atTop (𝓝 (movedPoint Ψ i q))) (b : Tendsto d atTop (𝓝 w))
    (h : ∀ n, c n ∈ frontier O) :
    SideLimit L c d O (insidePlane (conormal Ψ i q) w) := by
  subst O
  obtain ⟨g,dg,l⟩ := moved i oi r q
  have e : ∀ᶠ n in atTop, g (c n) = 0 := by
    filter_upwards [a.eventually l] with n hn
    have j := h n
    rw [op.frontier_eq] at j
    exact le_antisymm (le_of_not_gt fun h => (hn.2.mpr h) j.1)
      (le_of_not_gt fun h => j.2 (hn.1.mpr h))
  filter_upwards [nonzero_ae _ w (r.conormal_ne i q)] with x hx
  have t := profile dg p a b e x
  rw [innerSL_apply_apply,inner_neg_left] at t
  rcases lt_or_gt_of_ne hx with v|v
  · filter_upwards [(zoom_limit p a b x).eventually l,p.eventually (eventually_gt_atTop 0),
      t.eventually (lt_mem_nhds (neg_pos.mpr v))] with n hn hp ht
    rw [hn.1]
    exact iff_of_false (not_lt.mpr (pos_of_mul_pos_right ht hp.le).le) (not_lt.mpr v.le)
  filter_upwards [(zoom_limit p a b x).eventually l,p.eventually (eventually_gt_atTop 0),
    t.eventually (gt_mem_nhds (neg_neg_of_pos v))] with n hn hp ht
  rw [hn.1]
  exact iff_of_true (neg_of_mul_neg_right ht hp.le) v

end PlanarCap
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
