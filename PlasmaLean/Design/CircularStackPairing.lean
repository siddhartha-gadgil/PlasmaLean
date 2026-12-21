/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularStackMiddle
public import PlasmaLean.Design.CircularStackDual

/-! # Reduction of two pressure rows to external surface detection -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.CoilControl
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval

open Forms

variable {T X₁ X₂ Y₁ Y₂ : Type*}
  [NormedAddCommGroup T] [NormedSpace ℝ T]
  [NormedAddCommGroup X₁] [NormedSpace ℝ X₁] [NormedAddCommGroup X₂] [NormedSpace ℝ X₂]
  [NormedAddCommGroup Y₁] [NormedSpace ℝ Y₁] [NormedAddCommGroup Y₂] [NormedSpace ℝ Y₂]

/-- The two shape components are paired against the two pressure rows.
Index zero and the Neumann and pressure identities are analytic inputs.
The last condition describes the physical external responses before normalization. -/
structure StackData (Ω U : Set Space) (S₁ S₂ : AnglePoint → Space)
    (σ ν : ℝ) (r z : ℝ → ℝ → ℝ) (μ : ℝ)
    (L : X₁ × X₂ →L[ℝ] Y₁ × Y₂) (P : ℝ →L[ℝ] Y₁ × Y₂)
    (R : T →L[ℝ] Y₁ × Y₂) (m : Y₁ × Y₂) (ω : ℝ) where
  hi : Irrational σ
  ho : Irrational ν
  B : (X₁ × X₂) →ₗ[ℝ] (Y₁ × Y₂) →ₗ[ℝ] ℝ
  symm : ∀ x g, B x (L g) = B g (L x)
  sep : ∀ y, (∀ x, B x y = 0) → y = 0
  inj : Function.Injective B
  index_zero : Module.finrank ℝ L.ker = Module.finrank ℝ ((Y₁ × Y₂) ⧸ L.range)
  val₁ : X₁ → AnglePoint → ℝ
  val₂ : X₂ → AnglePoint → ℝ
  faithful₁ : ∀ x, val₁ x = 0 → x = 0
  faithful₂ : ∀ x, val₂ x = 0 → x = 0
  row : Y₂ → AnglePoint → ℝ
  row_zero : row 0 = 0
  middle : ∀ x, MiddleTrace Ω U S₁ S₂ σ ν row (L (x,0)).2 (val₁ x) (B (x,0) (P 1))
  outer : ∀ a, L a = 0 →
    ∃ (w ρ v : ℝ × ℝ → ℝ) (test : T),
      (∀ z, w z = ρ z * val₂ a.2 z) ∧ (∀ z, 0 < ρ z) ∧
      ContDiff ℝ 2 w ∧ (∀ x y, w (x+2*π,y) = w (x,y)) ∧ (∀ x y, w (x,y+2*π) = w (x,y)) ∧
      ContDiff ℝ 1 v ∧ (∀ x y, v (x+2*π,y) = v (x,y)) ∧ (∀ x y, v (x,y+2*π) = v (x,y)) ∧
      (let u := fun z => fderiv ℝ w z (ω,1)
       (∫ x in (0:ℝ)..2*π, ∫ y in (0:ℝ)..2*π, w (x,y) * fderiv ℝ u (x,y) (ω,1)) =
        B a (R test)) ∧
      (∫ x in (0:ℝ)..2*π, ∫ y in (0:ℝ)..2*π,
        w (x,y) * (torusForm (linkField μ 1) r z (x,y) (ω,1) + fderiv ℝ v (x,y) (ω,1))) = B a m


theorem StackData.pairing {Ω U : Set Space} {S₁ S₂ : AnglePoint → Space}
    {σ ν μ ω : ℝ} {r z : ℝ → ℝ → ℝ}
    {L : X₁ × X₂ →L[ℝ] Y₁ × Y₂} {P : ℝ →L[ℝ] Y₁ × Y₂}
    {R : T →L[ℝ] Y₁ × Y₂} {m : Y₁ × Y₂}
    (fred : L.IsFredholm) (d : StackData Ω U S₁ S₂ σ ν r z μ L P R m ω) :
    SurfacePairing r z μ (L.coprod P) R m ω := by
  intro ℓ ann
  have shape : ∀ y ∈ L.range, ℓ y = 0 := by
    rintro _ ⟨x,rfl⟩
    exact ann _ ⟨(x,0),by simp⟩
  obtain ⟨⟨a,b⟩,rep⟩ := kernel_representation fred d.index_zero d.B d.symm d.inj ℓ shape
  obtain ⟨ker,lon⟩ := kernel_pair L P (fun x y => d.B x y) d.symm d.sep ann rep
  obtain ⟨w,ρ,v,t,hg,pos,cw,pa,pu,cv,va,vu,test,pair⟩ := d.outer (a,b) ker
  refine ⟨w,ρ,d.val₂ b,v,t,?_,hg,pos,cw,pa,pu,cv,va,vu,
    test.trans (rep _).symm,pair.trans (rep _).symm⟩
  intro h
  obtain rfl := d.faithful₂ b h
  have za := (d.middle a).kill d.hi d.ho d.row_zero (congrArg Prod.snd ker)
    ((rep _).symm.trans lon)
  obtain rfl := d.faithful₁ a za
  exact ContinuousLinearMap.ext fun y => (rep y).trans (by rw [show ((0,0) : X₁ × X₂) = 0 from rfl,map_zero]; rfl)

end PlasmaLean.Circular.CoilControl
