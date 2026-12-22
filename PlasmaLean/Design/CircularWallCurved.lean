/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularWallAllowance
public import PlasmaLean.Design.CircularWallNormal
public import PlasmaLean.Design.CircularWallBendField

/-! # Oriented surface terms in straight angles -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist
open Metric

structure CurvedFace extends ClockFace where
  N : Map3
  cn : Continuous N
  unit : ∀ z, ‖N z‖ = 1
  normal : ∀ z v, inner ℝ (fderiv ℝ toTestFace.map z v) (N z) = 0
  per : ∀ d, (∀ q, toTestFace.map (q+d)=toTestFace.map q) → ∀ q, N (q+d)=N q

theorem ClockFace.curve (f : ClockFace) : ∃ i : CurvedFace, i.toClockFace = f := by
  obtain ⟨N,c,u,n,p⟩ := face_normal f
  exact ⟨⟨f,N,c,u,n,p⟩,rfl⟩

namespace CurvedFace
variable (i : CurvedFace)

def U := i.frame.choose
def V := i.frame.choose_spec.choose

theorem components :
    (∀ z, fderiv ℝ i.toTestFace.map z (i.U z) = i.X (i.toTestFace.map z)) ∧
    (∀ z, fderiv ℝ i.toTestFace.map z (i.V z) = i.Y (i.toTestFace.map z)) :=
  ⟨i.frame.choose_spec.choose_spec.2.2.1,i.frame.choose_spec.choose_spec.2.2.2.1⟩

def jump : Label := fun q =>
  bend i.toTestFace.map i.N i.U q - bend i.toTestFace.map i.N i.V q

def area := faceJac i.toTestFace.map
def density (f : Plane → ℂ) := fun q => (i.area q : ℂ) * f q
def term (f : Plane → ℂ) := surfaceTerm (fun q => i.area q*i.jump q) f

theorem allowance : ∃ J : ℝ, 0 < J ∧ ∀ f, Continuous (i.density f) →
    -J*i.mass (i.density f) ≤ i.term f := by
  have aux (Z : Space → Space) (a : AnalyticOnNhd ℝ (Z ∘ i.toTestFace.map) univ)
      (u : Plane → Plane) (du : ∀ z, fderiv ℝ i.toTestFace.map z (u z) = Z (i.toTestFace.map z)) :
      Continuous (bend i.toTestFace.map i.N u) ∧
      ∀ d, (∀ q, i.toTestFace.map (q+d)=i.toTestFace.map q) →
        ∀ q, bend i.toTestFace.map i.N u (q+d) = bend i.toTestFace.map i.N u q := by
    obtain ⟨v,_,dv,c,p⟩ := field_bend i.ak i.emb.immersion a (fun q => ⟨_,du q⟩) i.cn
    have e : v = u := funext fun q => i.emb.immersion q ((dv q).trans (du q).symm)
    subst v
    exact ⟨c,fun d h => p d h (fun q => congrArg Z (h q)) (i.per d h)⟩
  obtain ⟨cu,pu⟩ := aux i.X i.ax i.U i.components.1
  obtain ⟨cv,pv⟩ := aux i.Y i.ay i.V i.components.2
  have cp : Continuous (fun q => i.jump q / i.area q) :=
    (cu.sub cv).div (jac_cont i.toClockFace) (fun q => (jac_positive i.toClockFace q).ne')
  obtain ⟨J,pj,b⟩ := surface_allowance i.toClockFace cp (by
    intro d h q
    unfold jump area
    rw [pu d h,pv d h,jac_per h])
  refine ⟨J,pj,fun f cf => ?_⟩
  unfold term area
  rw [← surface_density (jac_positive i.toClockFace)]
  exact b _ cf

end CurvedFace

end Persist

end PlasmaLean.Circular.Construction.Flow
