/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphPiola

/-! # Uniform orientation of moving graphs -/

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

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  (D : X →ₗ[ℝ] (Space → Space)) {L : Set Space}

private theorem jac_off (cp : IsCompact L) (fix : ∀ t x, x ∉ L → D t x = 0)
    (t : X) (x : Space) (hx : x ∉ L) : jac D t x = ContinuousLinearMap.id ℝ Space := by
  have e : (fun y => y + D t y) =ᶠ[𝓝 x] id := by
    filter_upwards [cp.isClosed.isOpen_compl.mem_nhds hx] with y hy
    simp [fix t y hy]
  rw [jac,e.fderiv_eq,fderiv_id]

private theorem smooth_det : ContDiff ℝ ∞ (fun A : Space →L[ℝ] Space => A.det) := by
  have e (A : Space →L[ℝ] Space) : A.det =
      (LinearMap.toMatrix (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
        (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis A.toLinearMap).det :=
    (LinearMap.det_toMatrix _ _).symm
  have c (i j : Fin 3) : ContDiff ℝ ∞
      (fun A : Space →L[ℝ] Space => A (EuclideanSpace.single j 1) i) :=
    (EuclideanSpace.proj i : Space →L[ℝ] ℝ).contDiff.comp
      (contDiff_id.clm_apply contDiff_const)
  simp_rw [e,Matrix.det_fin_three]
  simp [LinearMap.toMatrix_apply]
  fun_prop

theorem graph_orientation (cp : IsCompact L)
    (sm : ContDiff ℝ 2 (fun p : X × Space => D p.1 p.2))
    (fix : ∀ t x, x ∉ L → D t x = 0) :
    ∀ᶠ t in 𝓝 (0:X), ∀ x, (jac D t x).IsInvertible ∧ 0 < (jac D t x).det := by
  have inv : (ContinuousLinearMap.id ℝ Space).IsInvertible :=
    ⟨ContinuousLinearEquiv.refl ℝ Space,rfl⟩
  have di : (ContinuousLinearMap.id ℝ Space).det = 1 := LinearMap.det_id
  have pos : ∀ᶠ A : Space →L[ℝ] Space in 𝓝 (ContinuousLinearMap.id ℝ Space), 0 < A.det :=
    smooth_det.continuous.continuousAt.eventually
      (lt_mem_nhds (show (0:ℝ) < (ContinuousLinearMap.id ℝ Space).det by rw [di]; exact zero_lt_one))
  obtain ⟨V,hV,op,hv⟩ := _root_.mem_nhds_iff.mp (inv.eventually_nhds.and pos)
  let U := (Function.uncurry (jac D)) ⁻¹' V
  have ou : IsOpen U := op.preimage (jac_smooth D sm).continuous
  have sub : ({0} : Set X) ×ˢ L ⊆ U := by
    rintro ⟨t,x⟩ ⟨rfl : t = 0,_⟩
    change jac D 0 x ∈ V
    rwa [jac_zero]
  obtain ⟨W,Z,ow,_,ww,zz,inc⟩ := generalized_tube_lemma isCompact_singleton cp ou sub
  filter_upwards [ow.mem_nhds (ww (mem_singleton _))] with t ht
  intro x
  have m : jac D t x ∈ V := by
    by_cases hx : x ∈ L
    · exact inc (show (t,x) ∈ W ×ˢ Z from ⟨ht,zz hx⟩)
    rwa [jac_off D cp fix _ _ hx]
  exact hV m

theorem graph_stack_transport (i o : CurvedFace) {s : ℕ} (hs : 19 ≤ s) (pi : ∀ a b, 0 < i.R a b)
    (po : ∀ a b, 0 < o.R a b) {K U V : Set Space}
    (dom : Stress.StackDomains i.R i.z o.R o.z U V K)
    (oi : i.Outward (core i.R i.z)) (oo : o.Outward (core o.R o.z))
    (nest : closure (core i.R i.z) ⊆ core o.R o.z)
    (inside : closure (core o.R o.z) ⊆ interior K)
    {F G H : Space → Space}
    (cf : RegularOnSupport (closure (core i.R i.z)) (interior K) F)
    (cg : RegularOnSupport (closure (core o.R o.z) \ core i.R i.z) (interior K) G)
    (ch : RegularOnSupport (core o.R o.z)ᶜ (interior K) H)
    (vf : ∀ x ∈ core i.R i.z ∩ interior K, fieldCurl F x = 0 ∧ fieldDiv F x = 0)
    (vg : ∀ x ∈ (core o.R o.z \ core i.R i.z) ∩ interior K, fieldCurl G x = 0 ∧ fieldDiv G x = 0)
    (vh : ∀ x ∈ (core o.R o.z)ᶜ ∩ interior K, fieldCurl H x = 0 ∧ fieldDiv H x = 0)
    (fi : ∀ q, F (i.toTestFace.map q) = i.X (i.toTestFace.map q))
    (gi : ∀ q, G (i.toTestFace.map q) = i.Y (i.toTestFace.map q))
    (go : ∀ q, G (o.toTestFace.map q) = o.X (o.toTestFace.map q))
    (ho : ∀ q, H (o.toTestFace.map q) = o.Y (o.toTestFace.map q)) :
    ∃ (D : SurfacePair →ₗ[ℝ] (Space → Space)) (L : Set Space),
      IsCompact L ∧ L ⊆ interior K ∧ circle 0 ∉ L ∧
      ContDiff ℝ 15 (fun p : SurfacePair × Space => D p.1 p.2) ∧
      (∀ x y, y ∉ L → D x y = 0) ∧
      ShiftEnergy i o s D L ∧
      Responds D (core i.R i.z) F (fun t => shapeWork i i.X (synthesis s t.1)) ∧
      Responds D (core o.R o.z \ core i.R i.z) G
        (fun t Y => shapeWork o o.X (synthesis s t.2) Y - shapeWork i i.Y (synthesis s t.1) Y) ∧
      Responds D (core o.R o.z)ᶜ H (fun t Y => -shapeWork o o.Y (synthesis s t.2) Y) ∧
      CollarH1 D (core i.R i.z) F i ∧
      CollarH1 D (core o.R o.z \ core i.R i.z) G i ∧
      CollarH1 D (core o.R o.z \ core i.R i.z) G o ∧
      CollarH1 D (core o.R o.z)ᶜ H o ∧
      CollarH2 D (core i.R i.z) F i 4 ∧
      CollarH2 D (core o.R o.z \ core i.R i.z) G i 4 ∧
      CollarH2 D (core o.R o.z \ core i.R i.z) G o 4 ∧
      CollarH2 D (core o.R o.z)ᶜ H o 4 ∧
      ∀ᶠ x in 𝓝 (0 : SurfacePair), (∀ (Ψ : Space ≃ₜ Space),
        (∀ y, Ψ y = y + D x y) → ∀ a b c,
        WeakCorrection D (core i.R i.z) F x a →
        WeakCorrection D (core o.R o.z \ core i.R i.z) G x b →
        WeakCorrection D (core o.R o.z)ᶜ H x c →
        ∃ (J₁ J₂ : BoundaryCurrent 9 i) (J₃ J₄ : BoundaryCurrent 9 o),
          ∀ A : Space → Space, ContDiff ℝ 2 A → HasCompactSupport A →
            (∫ x in Ψ '' core i.R i.z, ⟪fieldCurl A x,transported Ψ a.val x⟫) =
              -J₁.pair (covector Ψ A) ∧
            (∫ x in Ψ '' (core o.R o.z \ core i.R i.z), ⟪fieldCurl A x,transported Ψ b.val x⟫) =
              J₂.pair (covector Ψ A) - J₃.pair (covector Ψ A) ∧
            (∫ x in Ψ '' (core o.R o.z)ᶜ, ⟪fieldCurl A x,transported Ψ c.val x⟫) =
              J₄.pair (covector Ψ A)) ∧
        ∃ Φ : Space ≃ₜ Space, (∀ y, Φ y = y + D x y) ∧
        ContDiff ℝ 2 Φ ∧ ContDiff ℝ 2 Φ.symm ∧
        (∀ q, Φ (i.toTestFace.map q) = i.chart (synthesis s x.1) q) ∧
        (∀ q, Φ (o.toTestFace.map q) = o.chart (synthesis s x.2) q) ∧
        Φ '' core i.R i.z = core (i.movedR s x.1) (i.movedZ s x.1) ∧
        Φ '' core o.R o.z = core (o.movedR s x.2) (o.movedZ s x.2) ∧
        Stress.StackDomains (i.movedR s x.1) (i.movedZ s x.1)
          (o.movedR s x.2) (o.movedZ s x.2) (Φ '' U) (Φ '' V) K ∧
        closure (Φ '' core i.R i.z) ⊆ Φ '' core o.R o.z ∧
        closure (Φ '' core o.R o.z) ⊆ interior K := by
  obtain ⟨D,L,cp,sub,base,c,fix,shift,a,b,d,bi,bg,bg',bo,t₁,t₂,t₃,t₄,ev⟩ :=
    graph_stack_currents i o hs pi po dom oi oo nest inside cf cg ch vf vg vh fi gi go ho
  refine ⟨D,L,cp,sub,base,c,fix,shift,a,b,d,bi,bg,bg',bo,t₁,t₂,t₃,t₄,?_⟩
  filter_upwards [ev,graph_orientation D cp (c.of_le (by norm_num)) fix] with x ex ox
  refine ⟨?_,ex.2⟩
  intro Ψ e u v w hu hv hw
  have eq : ⇑Ψ = fun y => y + D x y := funext e
  have reg : ContDiff ℝ 3 Ψ := by
    rw [eq]
    exact contDiff_id.add ((c.of_le (by norm_num : (3 : WithTop ℕ∞) ≤ 15)).comp
      (contDiff_const.prodMk contDiff_id))
  apply (ex.1 u v w hu hv hw).transport dom.oi.measurableSet dom.oo.measurableSet reg
  · rw [eq]
    exact fun y => (ox y).1
  · rw [eq]
    exact fun y => (ox y).2

end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
