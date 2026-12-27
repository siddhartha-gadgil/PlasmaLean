/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallCurvatureNear
public import PlasmaLean.Design.CircularMovingGraphWallCurvatureCurl

/-! # Curvature control by tangential derivatives of the physical traces -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton
open PhaseData Stress Metric Persist
namespace Persist.GraphMetric
open CoilControl SmoothBoundary Frequency CurvedFace
open scoped RealInnerProductSpace


def FaceBound (i : CurvedFace) (l m : ℝ) (K A B : Map3) : Prop :=
  ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ m = a+b ∧ TraceCurvature i K (l • A) a ∧
    TraceCurvature i K (l • B) b

theorem face_bound (i : CurvedFace) (l : ℝ) :
    ∃ m : ℝ, 0 < m ∧ ∀ F : SurfacePair →ₗ[ℝ] (Space → Space),
      ContDiff ℝ 15 (fun p : SurfacePair × Space => F p.1 p.2) →
      ∀ A B : VectorModes, evaluated A = i.X ∘ i.toTestFace.map →
      evaluated B = i.Y ∘ i.toTestFace.map →
      ∀ᶠ z in 𝓝 ((0,A,B) : SurfacePair × VectorModes × VectorModes),
        FaceBound i l m (wallChart F i z.1) (evaluated z.2.1) (evaluated z.2.2) := by
  obtain ⟨a,pa,x⟩ := curvature_near i l i.ax.contDiff
  obtain ⟨b,pb,y⟩ := curvature_near i l i.ay.contDiff
  refine ⟨a+b,add_pos pa pb,?_⟩
  intro F c A B ax by'
  have ca : Continuous (fun z : SurfacePair × VectorModes × VectorModes => (z.1,z.2.1)) :=
    continuous_fst.prodMk continuous_snd.fst
  have cb : Continuous (fun z : SurfacePair × VectorModes × VectorModes => (z.1,z.2.2)) :=
    continuous_fst.prodMk continuous_snd.snd
  filter_upwards [(ca.tendsto (0,A,B)).eventually (x F c A ax),
    (cb.tendsto (0,A,B)).eventually (y F c B by')] with z h k
  exact ⟨a,b,pa,pb,rfl,h,k⟩

variable {i o : CurvedFace} {l m n : ℝ}

def CurvatureBound (i o : CurvedFace) (l m n : ℝ)
    (F : SurfacePair →ₗ[ℝ] (Space → Space)) (z : TraceTuple) : Prop :=
  ∀ {S : Set Space} {r : ℕ} {j : Jet S r}
    (v : TraceVacuum l j (evaluated z.2.1) (evaluated z.2.2.1)
      (evaluated z.2.2.2.1) (evaluated z.2.2.2.2))
    {Ω : Set Space} {H : Space → Space}, VacuumField Ω H → S ⊆ Ω → j = jet S r H →
    ∀ {Ψ : Space ≃ₜ Space}, RegularMove Ψ → (∀ y, Ψ y = y + F z.1 y) →
    (∀ q, Ψ (i.toTestFace.map q) = torusMap v.R v.z q) →
    (∀ q, Ψ (o.toTestFace.map q) = torusMap v.S v.w q) →
    Ψ '' core i.R i.z = core v.R v.z → Ψ '' core o.R o.z = core v.S v.w →
    (∀ f : Label, Continuous f → -(m * weightedRow i f f) ≤
      Load.potential (normalJump (torusMap v.R v.z) (movedNormal Ψ i) v.F v.G) f) ∧
    (∀ f : Label, Continuous f → -(n * weightedRow o f f) ≤
      Load.potential (normalJump (torusMap v.S v.w) (movedNormal Ψ o) v.G (H+v.correction.Y)) f)

theorem curvature_of_faces (oi : i.Outward (core i.R i.z)) (oo : o.Outward (core o.R o.z))
    (nest : closure (core i.R i.z) ⊆ core o.R o.z)
    {F : SurfacePair →ₗ[ℝ] (Space → Space)} {z : TraceTuple}
    (h : FaceBound i l m (wallChart F i z.1) (evaluated z.2.1) (evaluated z.2.2.1))
    (k : FaceBound o l n (wallChart F o z.1) (evaluated z.2.2.2.1) (evaluated z.2.2.2.2)) :
    CurvatureBound i o l m n F z := by
  intro S r j v Ω H vac sub ej Ψ reg mov mi mo ei eo
  obtain ⟨a,b,pa,pb,rfl,ha,hb⟩ := h
  obtain ⟨c,d,pc,pd,rfl,hc,hd⟩ := k
  obtain ⟨za,zb,zc,zd⟩ := trace_curls v oi oo nest mi mo ei eo vac sub
  have ki : ContDiff ℝ 3 (torusMap v.R v.z) := by
    rw [← show movedPoint Ψ i = torusMap v.R v.z from funext mi]
    exact (reg.point_smooth i).of_le (by norm_num)
  have ko : ContDiff ℝ 3 (torusMap v.S v.w) := by
    rw [← show movedPoint Ψ o = torusMap v.S v.w from funext mo]
    exact (reg.point_smooth o).of_le (by norm_num)
  have ext (q) : (H + v.correction.Y) (torusMap v.S v.w q) = l • evaluated z.2.2.2.2 q := by
    have t := v.trace₄ q
    have ev (x : ↥S) : jetValue j x = H x := by rw [ej,jetValue_vacuum vac sub]
    rw [ev] at t
    exact t
  rw [show wallChart F i z.1 = torusMap v.R v.z from funext fun q =>
    (mov _).symm.trans (mi q)] at ha hb
  rw [show wallChart F o z.1 = torusMap v.S v.w from funext fun q =>
    (mov _).symm.trans (mo q)] at hc hd
  rw [← show v.F ∘ torusMap v.R v.z = l • evaluated z.2.1 from funext v.trace₁] at ha
  rw [← show v.G ∘ torusMap v.R v.z = l • evaluated z.2.2.1 from funext v.trace₂] at hb
  rw [← show v.G ∘ torusMap v.S v.w = l • evaluated z.2.2.2.1 from funext v.trace₃] at hc
  rw [← show (H+v.correction.Y) ∘ torusMap v.S v.w = l • evaluated z.2.2.2.2 from funext ext] at hd
  exact ⟨curvature_potential pa pb ha hb ki v.dom.inner.immersion
    (reg.normal_smooth i).continuous (reg.normal_unit i)
    v.coreVac.isOpen v.shellVac.isOpen v.coreVac.contDiffOn v.shellVac.contDiffOn
    v.dom.inside za zb (fun q => by rw [v.trace₁]; exact v.tangent₁ q)
    (fun q => by rw [v.trace₂]; exact v.tangent₂ q),
    curvature_potential pc pd hc hd ko v.dom.outer.immersion
    (reg.normal_smooth o).continuous (reg.normal_unit o)
    v.shellVac.isOpen vac.isOpen v.shellVac.contDiffOn
    ((vac.contDiffOn.of_le (by norm_num)).add v.correction.cy.contDiffOn)
    (fun _ p => ⟨(v.dom.outside p).1,sub (v.dom.outside p).2⟩) zc zd
    (fun q => by rw [v.trace₃]; exact v.tangent₃ q)
    (fun q => by rw [ext]; exact v.tangent₄ q)⟩

end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
