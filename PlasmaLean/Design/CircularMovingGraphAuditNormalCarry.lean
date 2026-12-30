/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphAuditNormalGround
public import PlasmaLean.Design.CircularMovingGraphExteriorIncrement

/-! # Transport of the core and exterior Neumann potential in normal labels -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

open PhaseData Frequency CoilControl CoilControl.SmoothBoundary
open CurvedFace
open scoped RealInnerProductSpace
open AmbientShift
open scoped ContDiff

open Metric

namespace TraceAudit

variable {i o : CurvedFace} {U V K L : Set Space} {F G H : Space → Space}
    {D : SurfacePair →ₗ[ℝ] (Space → Space)}

theorem carry (i : CurvedFace) (Φ : Space ≃ₜ Space) (base : Φ (circle 0) = circle 0) :
    Φ '' core i.R i.z = pathComponentIn (range (movedPoint Φ i))ᶜ (circle 0) := by
  have eq : Φ '' (range i.toTestFace.map)ᶜ = (range (movedPoint Φ i))ᶜ := by
    rw [image_compl_eq Φ.bijective,← range_comp]; rfl
  apply Subset.antisymm
  · rintro _ ⟨y,hy,rfl⟩
    change JoinedIn (range i.toTestFace.map)ᶜ (circle 0) y at hy
    have h := hy.map Φ.continuous.continuousOn
    rw [eq,base] at h
    exact h
  · intro y hy
    refine ⟨Φ.symm y,?_,Φ.apply_symm_apply y⟩
    change JoinedIn (range (movedPoint Φ i))ᶜ (circle 0) y at hy
    have h := hy.map Φ.symm.continuous.continuousOn
    rw [← eq,image_image,Φ.symm_apply_eq.mpr base.symm] at h
    simp at h
    exact h


theorem Deformation.graph (lift : Deformation i o K L D) (away : circle 0 ∉ L) :
    ∀ᶠ x in 𝓝 (0 : SurfacePair), ∃ Ψ : Space ≃ₜ Space,
      (∀ y, Ψ y = y + D x y) ∧ RegularMove Ψ ∧
      Ψ '' core o.R o.z = pathComponentIn (range (movedPoint Ψ o))ᶜ (circle 0) ∧
      movedPoint Ψ o = o.normalChart (synthesis 19 x.2) := by
  obtain ⟨cp,sub,c,fix,h,_,go⟩ := lift
  filter_upwards [graph_diffeo D cp fix (c.of_le (by norm_num)),
      graph_orientation D cp (c.of_le (by norm_num)) fix] with x ex ox
  obtain ⟨Ψ,mov,_,_⟩ := ex
  have eq : ⇑Ψ = fun y => y + D x y := funext mov
  refine ⟨Ψ,mov,⟨?_,?_,?_⟩,carry o Ψ (by rw [mov,fix _ _ away,add_zero]),?_⟩
  · rw [eq]
    exact contDiff_id.add (c.comp (contDiff_const.prodMk contDiff_id))
  · rw [eq]
    exact fun y => (ox y).1
  · rw [eq]
    exact fun y => (ox y).2
  · exact funext fun q => (mov _).trans (by rw [go]; rfl)

theorem Ground.exterior {A B C E : SurfacePair → VectorModes}
    (p : Ground i o D K L F G H A B C E) (base : Base i o U V K F G H)
    (lift : Deformation i o K L D) (away : circle 0 ∉ L)
    [CompactSpace ↥K] {n : ℕ} {l : ℝ} (j : Jet K n) (I : Space → Space)
    (ci : ContDiffOn ℝ 2 I (interior K))
    (vac : ∀ y ∈ interior K, fieldCurl I y = 0 ∧ fieldDiv I y = 0)
    (a : HarmonicSide (core o.R o.z)ᶜ)
    (ma : MemLp a.Y 2 (volume.restrict (core o.R o.z)ᶜ))
    (b : EqOn H (I + a.Y) (core o.R o.z)ᶜ)
    (agree : ∀ y : K, jetValue j y = l • I y) :
    ∀ᶠ x in 𝓝 (0:SurfacePair), ExteriorTrace l j (o.normalChart (synthesis 19 x.2))
      (fun q => vectorEval (s := 18) (by norm_num) q (E x)) := by
  have prim := uniform_transport_primitive D lift.compact lift.reg.continuous lift.fix
    base.dom.oo.isClosed_compl isOpen_interior (inter_subset_right.trans lift.sub)
  unfold Ground at p
  filter_upwards [p,prim] with x hx pr
  obtain ⟨Ψ,e,h,u,v,w,_,_,hw,_,S,P,Q,R,_,win,inc,sk,_,_,hr,_,_,_,t,_,_,_,r⟩ := hx
  obtain ⟨ζ,cz,kz,dz⟩ := pr Ψ e h I ci (fun y m => (vac y m).1)
  have mo : movedPoint Ψ o = o.normalChart (synthesis 19 x.2) :=
    funext fun q => (e _).trans (by rw [lift.second]; rfl)
  rw [funext r,← mo]
  exact exterior_increment base.oo base.dom.co base.dom.oo lift.compact lift.fix e h win inc sk
    (carry o Ψ (by rw [e,lift.fix _ _ away,add_zero])) a ma b agree ci (fun y m => (vac y m).2)
    hw hr t cz kz dz


end TraceAudit

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
