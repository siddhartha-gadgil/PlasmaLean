/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphMovedFrozenSides
public import PlasmaLean.Design.CircularMovingGraphMovedExtend
public import PlasmaLean.Design.CircularMovingGraphReferenceStack

/-! # Frozen magnetic variations of the realized one-sided vacuum fields -/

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

variable {Ψ : Space ≃ₜ Space}

/-- Tangent vectors on the moved chart annihilate its actual unit normal. -/
theorem RegularMove.tangent_perp (r : RegularMove Ψ) (i : CurvedFace)
    {K : Map3} (mi : ∀ q, Ψ (i.toTestFace.map q) = K q) (q : Plane) {w : Space}
    (t : ∃ v, fderiv ℝ K q v = w) : ⟪w,movedNormal Ψ i q⟫ = 0 := by
  obtain ⟨v,rfl⟩ := t
  rw [show K = Ψ ∘ i.toTestFace.map from (funext mi).symm, fderiv_comp q
    (r.smooth.differentiable (by norm_num) _) (show DifferentiableAt ℝ i.toTestFace.map q from (i.ak q trivial).differentiableAt),
    ContinuousLinearMap.comp_apply,movedNormal,real_inner_smul_right,conormal,
    ContinuousLinearMap.adjoint_inner_right,(r.invert _).inverse_apply_self,i.normal,mul_zero]

theorem side_congr {K M A : Map3} {g : Label} {D : Set Space} {F G : Space → Space}
    (side : Load.Side K M A g D F) (md : MeasurableSet D) (eq : EqOn F G D) :
    Load.Side K M A g D G := by
  have e : F =ᵐ[volume.restrict D] G :=
    (ae_restrict_mem md).mono fun x hx => eq hx
  refine ⟨side.1.ae_eq e,?_⟩
  intro u cu ku z
  rw [side.2 u cu ku z]
  congr 1
  exact setIntegral_congr_fun md (fun x hx => congrArg (fun w => ⟪w,gradient u x⟫) (eq hx))

/-- The core and both shell loads use the exact fields on the moved regions.
The displacements may differ in their tangential components at the shared face. -/
theorem moved_actual {i o : CurvedFace} {U Z Ω S : Set Space} {n : ℕ} {j : Jet S n}
    {A B D E : Map3} {l μ p q : ℝ} {V W : Space → Space} {h k : Label}
    (v : TraceVacuum l j A B D E) (reg : RegularMove Ψ)
    (ref : ReferenceStack i o l μ p q U Z Ω) (axis : circle 0 ∈ core i.R i.z)
    (mi : ∀ q, Ψ (i.toTestFace.map q) = torusMap v.R v.z q)
    (mo : ∀ q, Ψ (o.toTestFace.map q) = torusMap v.S v.w q)
    (ei : Ψ '' core i.R i.z = core v.R v.z)
    (eo : Ψ '' core o.R o.z = core v.S v.w)
    (cv : ContDiff ℝ 1 V) (cw : ContDiff ℝ 1 W)
    (pi : ∀ q, ⟪V (torusMap v.R v.z q),movedNormal Ψ i q⟫ = h q)
    (pw : ∀ q, ⟪W (torusMap v.R v.z q),movedNormal Ψ i q⟫ = h q)
    (po : ∀ q, ⟪W (torusMap v.S v.w q),movedNormal Ψ o q⟫ = k q) :
    Load.Side (torusMap v.R v.z) (torusMap v.S v.w) (v.F ∘ torusMap v.R v.z) h
      (core v.R v.z) (frozen V v.F) ∧
    Load.Side (torusMap v.R v.z) (torusMap v.S v.w) (v.G ∘ torusMap v.R v.z) h
      (core v.S v.w \ core v.R v.z) (frozen W v.G) ∧
    Load.Side (torusMap v.S v.w) (torusMap v.R v.z) (v.G ∘ torusMap v.S v.w) k
      (core v.S v.w \ core v.R v.z) (frozen W v.G) := by
  obtain ⟨F,G,cf,cg,fi,gi,go,_,_,ec,es⟩ := moved_extensions v
  have ki : movedPoint Ψ i = torusMap v.R v.z := funext mi
  have ko : movedPoint Ψ o = torusMap v.S v.w := funext mo
  have tf (z) : ⟪F (movedPoint Ψ i z),movedNormal Ψ i z⟫ = 0 := by
    rw [ki,fi,v.trace₁]
    exact reg.tangent_perp i mi z (v.tangent₁ z)
  have tg (z) : ⟪G (movedPoint Ψ i z),movedNormal Ψ i z⟫ = 0 := by
    rw [ki,gi,v.trace₂]
    exact reg.tangent_perp i mi z (v.tangent₂ z)
  have to' (z) : ⟪G (movedPoint Ψ o z),movedNormal Ψ o z⟫ = 0 := by
    rw [ko,go,v.trace₃]
    exact reg.tangent_perp o mo z (v.tangent₃ z)
  have a := reg.frozen_core i ref.oi axis ref.dom.ci cv cf tf
    (g := h) (by rwa [ki]) (torusMap v.S v.w)
  obtain ⟨b,d⟩ := reg.frozen_shell i o ref.oi ref.oo axis ref.dom.ci ref.dom.co ref.nest
    cw cg tg to' (g := h) (h := k) (by rwa [ki]) (by rwa [ko])
  have fa : F ∘ torusMap v.R v.z = v.F ∘ torusMap v.R v.z := funext fi
  have gb : G ∘ torusMap v.R v.z = v.G ∘ torusMap v.R v.z := funext gi
  have gd : G ∘ torusMap v.S v.w = v.G ∘ torusMap v.S v.w := funext go
  rw [ki,fa,ei] at a
  rw [ki,ko,gb,image_sdiff Ψ.injective,eo,ei] at b
  rw [ki,ko,gd,image_sdiff Ψ.injective,eo,ei] at d
  have md := v.dom.oo.measurableSet.diff v.dom.oi.measurableSet
  have eq := (es W).mono (show core v.S v.w \ core v.R v.z ⊆ closure (core v.S v.w) \ core v.R v.z
    from fun _ hx => ⟨subset_closure hx.1,hx.2⟩)
  exact ⟨side_congr a v.dom.oi.measurableSet ((ec V).mono subset_closure),
    side_congr b md eq,side_congr d md eq⟩

end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
