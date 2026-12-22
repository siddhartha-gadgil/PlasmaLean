/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingFaceLongitude
public import PlasmaLean.Design.CircularStackSmoothDipole

/-! # Converting physical pressure variations into the dipole pairing -/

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

variable {Z X₁ X₂ Y₁ Y₂ : Type*}
  [NormedAddCommGroup X₁] [NormedSpace ℝ X₁] [NormedAddCommGroup X₂] [NormedSpace ℝ X₂]
  [NormedAddCommGroup Y₁] [NormedSpace ℝ Y₁] [NormedAddCommGroup Y₂] [NormedSpace ℝ Y₂]

/-- Both faces are straight for their respective exterior fields. The chart K
on the outer torus instead straightens the intermediate field. -/
theorem dipole_stack_data (o : CurvedFace) {Ω U : Set Space} {K G : Map3}
    {ν β μ : ℝ} (a : MarkedSeed K G ν β) (irr : Irrational ν)
    (inside : range i.toTestFace.map ⊆ closure Ω)
    {L : X₁ × X₂ →L[ℝ] Y₁ × Y₂} {P : ℝ →L[ℝ] Y₁ × Y₂}
    {p : Z → Y₁ × Y₂} {ψ : Z → Label} {m : Y₁ × Y₂}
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
    {N : Map3} (unit : ∀ q, ‖N q‖ = 1) (normal : ∀ q w, ⟪fderiv ℝ K q w,N q⟫ = 0)
    (pos : ∀ a u, 0 < i.R a u) {f : Space → ℝ}
    (reg : ∀ q, ContDiffAt ℝ 1 f (i.toTestFace.map q))
    (lon : ∀ x, i.pressureResponse (val₁ x) (longitudeField + gradient f) = B (x,0) (P 1))
    (middle : ∀ x, ∃ (D : Space → Space) (φ : Space → ℝ),
      AnnularVariation Ω U K D ∧ (∀ q, DifferentiableAt ℝ φ (K q)) ∧
      (∀ q, D (K q) = gradient φ (K q)) ∧ (∀ q, ⟪D (K q),N q⟫ = 0) ∧
      (∀ q, ⟪D (K q),G q⟫ = row (L (x,0)).2 q) ∧
      ∀ q, fderiv ℝ (i.fluxWeight*val₁ x) q (i.ω,1) =
        i.area q * ⟪D (i.toTestFace.map q),i.N q⟫)
    (test : ∀ z, ∃ D : Space → Space,
      (∀ q, torusForm D o.R o.z q = fderiv ℝ (ψ z) q) ∧
      ∀ x, L x = 0 → B x (P 1) = 0 → o.pressureResponse (val₂ x.2) D = B x (p z))
    (link : ∀ x, L x = 0 → ∃ φ : Space → ℝ, (∀ q, ContDiffAt ℝ 1 φ (o.toTestFace.map q)) ∧
      o.pressureResponse (val₂ x.2) (linkField μ 1 + gradient φ) = B x m) :
    Nonempty (DipoleStack Ω U i.toTestFace.map K i.ω ν o.R o.z μ L P p ψ m o.ω) := by
  obtain ⟨cv,va,vu,pull⟩ := i.longitude_correction pos reg
  choose D φ data using middle
  refine ⟨⟨i.irr,irr,B,symm,sep,inj,index_zero,val₁,val₂,faithful₁,faithful₂,
    fun y q => a.clock q * row y q,?_,?_,?_⟩⟩
  · funext q
    simp [zero]
  · intro x
    have m₀ := data x
    have var := m₀.1
    have d := m₀.2.1
    have pot := m₀.2.2.1
    have fix := m₀.2.2.2.1
    have pressure := m₀.2.2.2.2.1
    have neu := m₀.2.2.2.2.2
    have h := reg₁ x
    rw [← lon]
    exact i.middle_trace (row := row) a h.1 h.2.1 h.2.2 var inside d pot unit normal fix pressure neu cv va vu pull
  · intro x hx hl
    obtain ⟨cg,ga,gu⟩ := reg₂ x hx
    obtain ⟨φ,sm,eq⟩ := link x hx
    obtain ⟨cw,wa,wu⟩ := o.weighted cg ga gu
    refine ⟨o.fluxWeight*val₂ x.2,o.fluxWeight,φ ∘ o.toTestFace.map,fun _ => rfl,
      o.fluxWeight_pos,cw,wa,wu,?_,?_,?_,?_,?_⟩
    · exact contDiff_iff_contDiffAt.mpr fun q => (sm q).comp q (o.ak q trivial).contDiffAt
    · intro x y
      exact congrArg φ (by simpa [TestFace.map] using o.emb.periodicTorus.torusMap_add_θ (x,y))
    · intro x y
      exact congrArg φ (by simpa [TestFace.map] using o.emb.periodicTorus.torusMap_add_φ (x,y))
    · intro z
      obtain ⟨B',pb,eb⟩ := test z
      exact (o.response_test _ _ B' pb).trans (eb x hx hl)
    · refine (o.response_link (val₂ x.2) _ μ _ ?_).trans eq
      intro q
      have diff : ∀ p ∈ range o.toTestFace.map, DifferentiableAt ℝ φ p := by
        rintro _ ⟨p,rfl⟩
        exact (sm p).differentiableAt one_ne_zero
      rw [← o.pull_gradient φ diff q]
      apply ContinuousLinearMap.ext
      intro v
      simp only [torusForm,ContinuousLinearMap.comp_apply,Pi.add_apply,add_apply,innerSL_apply_apply,
        inner_add_left]

end Persist.CurvedFace
end PlasmaLean.Circular.Construction.Flow
