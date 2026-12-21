/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularCoilWeak
public import PlasmaLean.Design.CircularCoilRealization

/-! # Detecting every pressure obstruction by a potential test and a period -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.CoilControl
open Set Filter Topology MeasureTheory Real

variable {T X H Y : Type*}
  [NormedAddCommGroup T] [NormedSpace ℝ T]
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup H] [NormedSpace ℝ H]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- Only the test in the winding direction of the weighted cokernel density is
needed. The meridian response can include any exact periodic correction.
The two pairing identities include any common nonzero physical factor in g. -/
def PressurePairing (L : X →L[ℝ] Y) (R : T →L[ℝ] Y) (m : Y) (ω : ℝ) : Prop :=
  ∀ ℓ : Y →L[ℝ] ℝ, (∀ y ∈ L.range, ℓ y = 0) →
    ∃ (w ρ g v : ℝ × ℝ → ℝ) (test : T),
      (g = 0 → ℓ = 0) ∧ (∀ z, w z = ρ z * g z) ∧ (∀ z, 0 < ρ z) ∧
      ContDiff ℝ 2 w ∧ (∀ x y, w (x+2*π,y) = w (x,y)) ∧ (∀ x y, w (x,y+2*π) = w (x,y)) ∧
      ContDiff ℝ 1 v ∧ (∀ x y, v (x+2*π,y) = v (x,y)) ∧ (∀ x y, v (x,y+2*π) = v (x,y)) ∧
      (let u := fun z => fderiv ℝ w z (ω,1)
       (∫ x in (0:ℝ)..2*π, ∫ y in (0:ℝ)..2*π, w (x,y) * fderiv ℝ u (x,y) (ω,1)) =
        ℓ (R test)) ∧
      (∫ x in (0:ℝ)..2*π, ∫ y in (0:ℝ)..2*π,
        w (x,y) * (1 + fderiv ℝ v (x,y) (ω,1))) = ℓ m

theorem detect {ω : ℝ} {L : X →L[ℝ] Y} {D : H →L[ℝ] Y} {R : T →L[ℝ] Y}
    {m : Y} {S : Set H}
    (irr : Irrational ω) (data : PressurePairing L R m ω)
    (resp : ∀ u, R u ∈ closure (Submodule.span ℝ (D '' S) : Set Y))
    (mer : m ∈ closure (Submodule.span ℝ (D '' S) : Set Y))
    (ℓ : Y →L[ℝ] ℝ) (shape : ∀ y ∈ L.range, ℓ y = 0) (loops : ∀ v ∈ S, ℓ (D v) = 0) :
    ℓ = 0 := by
  have kill : closure (Submodule.span ℝ (D '' S) : Set Y) ⊆ (ℓ.ker : Set Y) := by
    apply closure_minimal _ ℓ.isClosed_ker
    apply Submodule.span_le.mpr
    rintro _ ⟨v,hv,rfl⟩
    exact loops v hv
  obtain ⟨w,ρ,g,v,t,nz,weight,pos,cw,pa,pu,cv,va,vu,test,pair⟩ := data ℓ shape
  have inv := single_test (ω := ω) cw pa pu (test.trans (kill (resp t)))
  exact nz (meridian_kills irr (cw.differentiable (by norm_num)) pa pu inv weight pos
    cv va vu (pair.trans (kill mer)))

end PlasmaLean.Circular.CoilControl
