/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionHomologyOuterLaunchFourierStokesTrace

/-! # Reconstruction of the tangential shell field from its weak edge density -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist.GraphMetric
open Metric PhaseData CoilControl CoilControl.SmoothBoundary
open Fields.QSRank
open scoped RealInnerProductSpace ContDiff
open CurvedFace Frequency
namespace WallPath.Nonlinear

namespace Evolution

open Material WallVacuum

namespace Homology

open Hyperbolic Interior

namespace Outer

namespace LaunchTest

open Outer.Affine Outer.Slip




variable {i o : CurvedFace} {Ψ : Space ≃ₜ Space}
    {U J D K W : Set Space} {l μ p q b C : ℝ} {j : Jet K 0}
    {A M G F : Map3} {H : Space → Space}
    {v : TraceVacuum l j A M G F} (u : WallData v H μ p q b i o U J D W Ψ C)

private theorem recover_tangent {n a : Space} (d : ⟪a,n⟫ = 0) (k : ‖n‖ = 1) :
    Fields.cross n (Fields.cross n a) = -a := by
  apply ext_inner_right ℝ
  intro w
  have t : ⟪Fields.cross n (Fields.cross n a),w⟫ =
      ⟪a,n⟫ * ⟪n,w⟫ - ⟪n,n⟫ * ⟪a,w⟫ := by
    simp only [PiLp.inner_apply]
    simp [Fields.cross,crossProduct,Fin.sum_univ_three]
    ring
  rw [t,d,real_inner_self_eq_norm_sq,k,inner_neg_left]
  ring

include u

theorem edge_continuous : Continuous (edgeVector u) := by
  obtain ⟨Y,c,_,_,t⟩ := edge_extension u
  have g : Continuous (v.G ∘ movedPoint Ψ o) := by
    rw [show v.G ∘ movedPoint Ψ o = Y ∘ movedPoint Ψ o from (funext t).symm]
    exact c.continuous.comp (u.reg.point_smooth o).continuous
  exact (u.reg.area_smooth o).continuous.smul
    ((crossBilinear.continuous.comp (u.reg.normal_smooth o).continuous).clm_apply g)

theorem edge_single (y z : Plane) (e : o.toTestFace.map y = o.toTestFace.map z) :
    edgeVector u y = edgeVector u z := by
  rw [edgeVector,edgeVector,movedArea_descends Ψ o _ _ e,movedNormal_descends Ψ o _ _ e,
    movedPoint,movedPoint,e]

theorem edge_unique (f : Plane → Space) (c : Continuous f)
    (d : ∀ y z, o.toTestFace.map y = o.toTestFace.map z → f y = f z)
    (e : ∀ T : Plane → Space, ContDiff ℝ 2 T →
      (∀ y z, o.toTestFace.map y = o.toTestFace.map z → T y = T z) →
      (∫ z, ⟪edgeVector u z,T z⟫ ∂cellMeasure) = ∫ z, ⟪f z,T z⟫ ∂cellMeasure) :
    edgeVector u = f := by
  funext z
  apply ext_inner_right ℝ
  intro w
  let a := fun y => ⟪edgeVector u y,w⟫
  let b := fun y => ⟪f y,w⟫
  have pa : Periodic a := periodic_face o fun y z h =>
    congrArg (fun t => ⟪t,w⟫) (edge_single u y z h)
  have pb : Periodic b := periodic_face o fun y z h =>
    congrArg (fun t => ⟪t,w⟫) (d y z h)
  suffices eq : a = b from congrFun eq z
  apply representation_unique ((edge_continuous u).inner continuous_const) pa
    (c.inner continuous_const) pb
  intro h ch ph
  have eq := e (fun y => h y • w) (ch.smul contDiff_const)
    (fun y z hz => congrArg (fun t : ℝ => t • w) (o.descends ph.first ph.second _ _ hz))
  simpa only [a,b,real_inner_smul_right,mul_comm] using eq

theorem recover_edge (z : Plane) :
    v.G (movedPoint Ψ o z) =
      -(movedArea Ψ o z)⁻¹ • Fields.cross (movedNormal Ψ o z) (edgeVector u z) := by
  have h : ⟪v.G (movedPoint Ψ o z),movedNormal Ψ o z⟫ = 0 := by
    rw [u.last,v.trace₃]
    exact u.reg.tangent_perp o (K := Forms.torusMap v.S v.w) (congrFun u.last) z
      (v.tangent₃ z)
  rw [edgeVector,cross_smul_right,recover_tangent h (u.reg.normal_unit o z),
    smul_smul,neg_mul,inv_mul_cancel₀ (u.reg.area_pos o z).ne',neg_smul,one_smul,neg_neg]

theorem edge_regular (f : Plane → Space) (c : ContDiff ℝ 5 f)
    (d : ∀ y z, o.toTestFace.map y = o.toTestFace.map z → f y = f z)
    (e : ∀ T : Plane → Space, ContDiff ℝ 2 T →
      (∀ y z, o.toTestFace.map y = o.toTestFace.map z → T y = T z) →
      (∫ z, ⟪edgeVector u z,T z⟫ ∂cellMeasure) = ∫ z, ⟪f z,T z⟫ ∂cellMeasure) :
    ContDiff ℝ 5 (v.G ∘ movedPoint Ψ o) := by
  have n : ContDiff ℝ 5 (movedNormal Ψ o) := (u.reg.normal_smooth o).of_le (by norm_num)
  have a : ContDiff ℝ 5 (movedArea Ψ o) := (u.reg.area_smooth o).of_le (by norm_num)
  rw [← edge_unique u f c.continuous d e] at c
  rw [show v.G ∘ movedPoint Ψ o = _ from funext (recover_edge u)]
  exact (a.inv (fun z => (u.reg.area_pos o z).ne')).neg.smul
    ((crossBilinear.contDiff.comp n).clm_apply c)

end LaunchTest

end Outer

end Homology

end Evolution

end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
