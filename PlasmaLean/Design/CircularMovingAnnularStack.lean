/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingNeumannPressure
public import PlasmaLean.Design.CircularMovingAnnularDipole
public import PlasmaLean.Design.CircularMovingFaceStack

/-! # General pressure controls on an annular stack -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist.CurvedFace

variable (i : CurvedFace)

open CoilControl
open scoped RealInnerProductSpace

open PhaseData

variable {T X₁ X₂ Y₁ Y₂ : Type*}
  [NormedAddCommGroup T] [NormedSpace ℝ T]
  [NormedAddCommGroup X₁] [NormedSpace ℝ X₁] [NormedAddCommGroup X₂] [NormedSpace ℝ X₂]
  [NormedAddCommGroup Y₁] [NormedSpace ℝ Y₁] [NormedAddCommGroup Y₂] [NormedSpace ℝ Y₂]

/-- A kernel vector only needs the control with the prescribed trace. -/
theorem kernel_control {L : X₁ × X₂ →L[ℝ] Y₁ × Y₂} {R : T →L[ℝ] Y₁ × Y₂}
    {B : (X₁ × X₂) →ₗ[ℝ] (Y₁ × Y₂) →ₗ[ℝ] ℝ} {val₂ : X₂ → Label}
    (reg₂ : ∀ x, L x = 0 → ContDiff ℝ 2 (val₂ x.2) ∧
      (∀ s t, val₂ x.2 (s+2*π,t) = val₂ x.2 (s,t)) ∧ ∀ s t, val₂ x.2 (s,t+2*π) = val₂ x.2 (s,t))
    (control : ∀ x, L x = 0 → ∀ φ : Space → ℝ, ContDiff ℝ 1 φ →
      φ ∘ i.toTestFace.map = (fun z => fderiv ℝ (i.fluxWeight*val₂ x.2) z (i.ω,1)) →
      ∃ t, i.pressureResponse (val₂ x.2) (gradient φ) = B x (R t)) :
    ∀ x, L x = 0 → ∃ (D : Space → Space) (t : T),
      (∀ q, torusForm D i.R i.z q =
        fderiv ℝ (fun z => fderiv ℝ (i.fluxWeight*val₂ x.2) z (i.ω,1)) q) ∧
      i.pressureResponse (val₂ x.2) D = B x (R t) := by
  intro x hx
  obtain ⟨cg,ga,gu⟩ := reg₂ x hx
  obtain ⟨φ,c,e,pull⟩ := i.response_potential cg ga gu
  obtain ⟨t,h⟩ := control x hx φ c e
  exact ⟨gradient φ,t,pull,h⟩

/-- Both faces are straight for their respective exterior fields. The chart K
on the outer torus instead straightens the intermediate field. -/
theorem annular_stack (o : CurvedFace) {V : Set Space} {K G : Map3}
    {ν β μ : ℝ} (a : MarkedSeed K G ν β) (irr : Irrational ν)
    (oi : i.Outward (core i.R i.z)) (oo : o.Outward (core o.R o.z))
    (nest : closure (core i.R i.z) ⊆ core o.R o.z)
    (ran : range o.toTestFace.map = range K)
    (op : IsOpen V) (sub : closure (i.annulus o) ⊆ V)
    {L : X₁ × X₂ →L[ℝ] Y₁ × Y₂} {P : ℝ →L[ℝ] Y₁ × Y₂}
    {R : T →L[ℝ] Y₁ × Y₂} {m : Y₁ × Y₂}
    (B : (X₁ × X₂) →ₗ[ℝ] (Y₁ × Y₂) →ₗ[ℝ] ℝ)
    (symm : ∀ x g, B x (L g) = B g (L x))
    (sep : ∀ y, (∀ x, B x y = 0) → y = 0) (inj : Function.Injective B)
    (index_zero : Module.finrank ℝ L.ker = Module.finrank ℝ ((Y₁ × Y₂) ⧸ L.range))
    (val₁ : X₁ → Label) (val₂ : X₂ → Label)
    (faithful₁ : ∀ x, val₁ x = 0 → x = 0) (faithful₂ : ∀ x, val₂ x = 0 → x = 0)
    (reg₁ : ∀ x, ContDiff ℝ 2 (val₁ x) ∧
      (∀ s t, val₁ x (s+2*π,t) = val₁ x (s,t)) ∧ ∀ s t, val₁ x (s,t+2*π) = val₁ x (s,t))
    (reg₂ : ∀ x, L x = 0 → ContDiff ℝ 2 (val₂ x.2) ∧
      (∀ s t, val₂ x.2 (s+2*π,t) = val₂ x.2 (s,t)) ∧ ∀ s t, val₂ x.2 (s,t+2*π) = val₂ x.2 (s,t))
    (row : Y₂ → Label) (zero : row 0 = 0)
    (pos : ∀ a u, 0 < i.R a u) {f : Space → ℝ}
    (reg : ∀ q, ContDiffAt ℝ 1 f (i.toTestFace.map q))
    (lon : ∀ x, i.pressureResponse (val₁ x) (longitudeField + gradient f) = B (x,0) (P 1))
    (middle : ∀ x, ∃ (D : Space → Space) (φ : Space → ℝ),
      VacuumField (i.annulus o) D ∧ ContDiffOn ℝ 2 D V ∧ (∀ q, DifferentiableAt ℝ φ (K q)) ∧
      (∀ q, D (K q) = gradient φ (K q)) ∧ (∀ q, ⟪D (o.toTestFace.map q),o.N q⟫ = 0) ∧
      (∀ q, ⟪D (K q),G q⟫ = row (L (x,0)).2 q) ∧
      ∀ q, fderiv ℝ (i.fluxWeight*val₁ x) q (i.ω,1) =
        i.area q * ⟪D (i.toTestFace.map q),i.N q⟫)
    (test : ∀ x, L x = 0 → ∃ (D : Space → Space) (t : T),
      (∀ q, torusForm D o.R o.z q =
        fderiv ℝ (fun z => fderiv ℝ (o.fluxWeight*val₂ x.2) z (o.ω,1)) q) ∧
      o.pressureResponse (val₂ x.2) D = B x (R t))
    (link : ∀ x, L x = 0 → ∃ φ : Space → ℝ, (∀ q, ContDiffAt ℝ 1 φ (o.toTestFace.map q)) ∧
      o.pressureResponse (val₂ x.2) (linkField μ 1 + gradient φ) = B x m) :
    ∃ U ⊆ V, Nonempty (StackData (i.annulus o) U i.toTestFace.map K i.ω ν o.R o.z μ L P R m o.ω) := by
  obtain ⟨U,uv,inside,variation⟩ := i.annular_marked o oi oo nest a ran op sub
  have labels (q : Plane) : ∃ z, o.toTestFace.map z = K q := by
    change K q ∈ range o.toTestFace.map
    rw [ran]
    exact mem_range_self q
  choose Z hZ using labels
  obtain ⟨cv,va,vu,pull⟩ := i.longitude_correction pos reg
  refine ⟨U,uv,i.stack_data o a irr inside B symm sep inj index_zero val₁ val₂
    faithful₁ faithful₂ reg₁ reg₂ row zero (N := o.N ∘ Z) (fun q => o.unit _)
    (fun q w => o.transport_normal (fun z => (a.ak z trivial).differentiableAt) ran (hZ q) w)
    cv va vu pull lon ?_ test link⟩
  intro x
  obtain ⟨D,φ,vac,cd,d,pot,fix,rest⟩ := middle x
  refine ⟨D,φ,variation D vac cd,d,pot,fun q => ?_,rest⟩
  simpa only [Function.comp_apply,hZ] using fix (Z q)

end Persist.CurvedFace
end PlasmaLean.Circular.Construction.Flow
