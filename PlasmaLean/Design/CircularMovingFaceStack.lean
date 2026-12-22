/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingFaceMiddle
public import PlasmaLean.Design.CircularMovingFaceOuter

/-! # Converting physical pressure variations into the stack pairing -/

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

theorem thin_of_cover (pos : ∀ a u, 0 < i.R a u) {O : Set Space}
    (sub : range i.toTestFace.map ⊆ O) (thin : ∀ x ∈ O, Metric.infDist x mirrorAxis < 1) :
    CoilControl.Thin i.R i.z :=
  thin_of_radius pos fun q => thin _ (sub (mem_range_self q))

variable {T X₁ X₂ Y₁ Y₂ : Type*}
  [NormedAddCommGroup T] [NormedSpace ℝ T]
  [NormedAddCommGroup X₁] [NormedSpace ℝ X₁] [NormedAddCommGroup X₂] [NormedSpace ℝ X₂]
  [NormedAddCommGroup Y₁] [NormedSpace ℝ Y₁] [NormedAddCommGroup Y₂] [NormedSpace ℝ Y₂]

/-- Both faces are straight for their respective exterior fields. The chart K
on the outer torus instead straightens the intermediate field. -/
theorem stack_data (o : CurvedFace) {Ω U : Set Space} {K G : Map3}
    {ν β μ : ℝ} (a : MarkedSeed K G ν β) (irr : Irrational ν)
    (inside : range i.toTestFace.map ⊆ closure Ω)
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
    {N : Map3} (unit : ∀ q, ‖N q‖ = 1) (normal : ∀ q w, ⟪fderiv ℝ K q w,N q⟫ = 0)
    {v : Label} (cv : ContDiff ℝ 1 v)
    (va : ∀ x y, v (x+2*π,y) = v (x,y)) (vu : ∀ x y, v (x,y+2*π) = v (x,y))
    {C : Space → Space} (pull : ∀ q, torusForm C i.R i.z q = longitudeControl v q)
    (lon : ∀ x, i.pressureResponse (val₁ x) C = B (x,0) (P 1))
    (middle : ∀ x, ∃ (D : Space → Space) (φ : Space → ℝ),
      AnnularVariation Ω U K D ∧ (∀ q, DifferentiableAt ℝ φ (K q)) ∧
      (∀ q, D (K q) = gradient φ (K q)) ∧ (∀ q, ⟪D (K q),N q⟫ = 0) ∧
      (∀ q, ⟪D (K q),G q⟫ = row (L (x,0)).2 q) ∧
      ∀ q, fderiv ℝ (i.fluxWeight*val₁ x) q (i.ω,1) =
        i.area q * ⟪D (i.toTestFace.map q),i.N q⟫)
    (test : ∀ x, L x = 0 → ∃ (D : Space → Space) (t : T),
      (∀ q, torusForm D o.R o.z q =
        fderiv ℝ (fun z => fderiv ℝ (o.fluxWeight*val₂ x.2) z (o.ω,1)) q) ∧
      o.pressureResponse (val₂ x.2) D = B x (R t))
    (link : ∀ x, L x = 0 → ∃ φ : Space → ℝ, (∀ q, ContDiffAt ℝ 1 φ (o.toTestFace.map q)) ∧
      o.pressureResponse (val₂ x.2) (linkField μ 1 + gradient φ) = B x m) :
    Nonempty (StackData Ω U i.toTestFace.map K i.ω ν o.R o.z μ L P R m o.ω) := by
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
  · intro x hx
    obtain ⟨cg,ga,gu⟩ := reg₂ x hx
    exact o.outer_tests μ cg ga gu (test x hx) (link x hx)

end Persist.CurvedFace
end PlasmaLean.Circular.Construction.Flow
