/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingAnnularPressure

/-! # Detecting a Neumann density from the exterior field on a source patch -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist.CurvedFace

open PhaseData


open CoilControl SmoothBoundary
open scoped RealInnerProductSpace

variable (i : CurvedFace)

theorem exterior_unique (oi : i.Outward (core i.R i.z))
    {Y : Space → Space} (vac : VacuumField (closure (core i.R i.z))ᶜ Y)
    (cy : Continuous Y) {O : Set Space} (op : IsOpen O) (ne : O.Nonempty)
    (sub : O ⊆ (closure (core i.R i.z))ᶜ) (zero : EqOn Y (fun _ => 0) O) :
    ∀ q, Y (i.toTestFace.map q) = 0 := by
  obtain ⟨x,hx⟩ := ne
  have eq : EqOn Y (fun _ => 0) (closure (core i.R i.z))ᶜ :=
    (vacuum_analytic vac).eqOn_of_preconnected_of_eventuallyEq (fun _ _ => analyticAt_const)
      (i.exterior_connected oi) (sub hx) (Filter.eventually_of_mem (op.mem_nhds hx) zero)
  obtain ⟨a,pa,ray⟩ := oi
  intro q
  apply eq.closure cy continuous_const
  have cont : Continuous (fun r : ℝ => i.tube (r,q)) :=
    (i.tube_analytic i.normal_analytic).continuous.comp (continuous_id.prodMk continuous_const)
  have lim : Tendsto (fun r : ℝ => i.tube (r,q)) (𝓝[>] 0) (𝓝 (i.toTestFace.map q)) := by
    simpa [tube,CurvedFace.ray] using (cont.tendsto 0).mono_left
      (nhdsWithin_le_nhds (s := Ioi 0))
  apply mem_closure_of_tendsto lim
  filter_upwards [self_mem_nhdsWithin, (eventually_lt_nhds pa).filter_mono nhdsWithin_le_nhds]
    with r hr ra
  exact (ray r ⟨hr,ra⟩ q).2

variable {K : Set Space} {Z : Type*}

def SourcePatch (frame : Z → Frame K) :=
  ∃ O : Set Space, IsOpen O ∧ O.Nonempty ∧ O ⊆ Kᶜ ∧
    ∀ y ∈ O, ∀ v : Space, (∀ z, (frame z).centre = y →
      ⟪v,cross (frame z).u (frame z).v⟫ = 0) → v = 0

structure ExteriorResponse (frame : Z → Frame K) (φ : Z → Label) : Prop where
  reg : ∀ z, ContDiff ℝ 1 (φ z) ∧ SmoothBoundary.Periodic (φ z)
  recover : ∀ q, ContDiff ℝ 1 q → SmoothBoundary.Periodic q → SmoothBoundary.cell q = 0 →
    ∃ (Y : Space → Space) (c : ℝ), c ≠ 0 ∧ Continuous Y ∧
      VacuumField (closure (core i.R i.z))ᶜ Y ∧
      (∀ y, q y = i.area y * ⟪Y (i.toTestFace.map y),i.N y⟫) ∧
      ∀ z, SmoothBoundary.cell (q * φ z) = c * ⟪Y (frame z).centre,cross (frame z).u (frame z).v⟫

theorem exterior_density (oi : i.Outward (core i.R i.z))
    (cover : closure (core i.R i.z) ⊆ K) {frame : Z → Frame K} (patch : SourcePatch frame)
    {φ : Z → Label} (h : i.ExteriorResponse frame φ)
    {q : Label} (cq : ContDiff ℝ 1 q) (pq : SmoothBoundary.Periodic q) (mq : SmoothBoundary.cell q = 0)
    (ann : ∀ z, SmoothBoundary.cell (q * φ z) = 0) : q = 0 := by
  obtain ⟨Y,c,nc,cy,vac,bd,get⟩ := h.recover q cq pq mq
  obtain ⟨O,op,ne,sub,span⟩ := patch
  have eq : EqOn Y (fun _ => 0) O := by
    intro y hy
    apply span y hy
    intro z hz
    rw [← hz]
    exact (mul_eq_zero.mp ((get z).symm.trans (ann z))).resolve_left nc
  have zero := i.exterior_unique oi vac cy op ne (sub.trans (compl_subset_compl.mpr cover)) eq
  funext y
  simp [bd y,zero]


theorem full_patch (ck : IsCompact K) (small : ∀ x ∈ K, Metric.infDist x mirrorAxis < 1)
    {frame : Z → Frame K} (full : Function.Surjective frame) : SourcePatch frame := by
  refine ⟨Kᶜ,ck.isClosed.isOpen_compl,⟨CoilControl.link 0,(link_ok small).2.2.2.1 0⟩,Subset.rfl,?_⟩
  intro y hy v test
  have get (a b : Fin 3) (ne : a ≠ b) : ⟪v,cross (coordVec a) (coordVec b)⟫ = 0 := by
    have ind : LinearIndependent ℝ ![coordVec a,coordVec b] := by
      apply Fintype.linearIndependent_iff.mpr
      intro f z i
      simp only [Fin.sum_univ_two,Matrix.cons_val_zero,Matrix.cons_val_one] at z
      fin_cases i
      · simpa [Forms.coordVec_apply,ne,ne.symm] using congrArg (fun x : Space => x a) z
      · simpa [Forms.coordVec_apply,ne,ne.symm] using congrArg (fun x : Space => x b) z
    obtain ⟨z,hz⟩ := full ⟨y,coordVec a,coordVec b,hy,ind⟩
    simpa only [hz] using test z (by rw [hz])
  ext k
  fin_cases k
  · simpa [coordVec,cross,crossProduct,PiLp.inner_apply,Fin.sum_univ_three] using get 1 2 (by decide)
  · simpa [coordVec,cross,crossProduct,PiLp.inner_apply,Fin.sum_univ_three] using get 2 0 (by decide)
  · simpa [coordVec,cross,crossProduct,PiLp.inner_apply,Fin.sum_univ_three] using get 0 1 (by decide)

end Persist.CurvedFace
end PlasmaLean.Circular.Construction.Flow
