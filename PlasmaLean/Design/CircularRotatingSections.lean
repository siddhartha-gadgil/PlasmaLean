/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularExactRotation
public import PlasmaLean.Design.CircularPolarEmbedding

/-! # Arbitrarily small magnetic section curves carrying a rigid rotation -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Set Harmonic Axis Filter MeasureTheory Control
open scoped Topology


open CircleEquation
variable {p : Poly} {g : Flow p (2*π)} {A B τ : ℝ}

/-- The invariant curves carry an explicit rotation with a divisor bound.
The parametrization is one-to-one modulo its period. -/
def RotatingSections (F : Flow p (2*π)) (τ : ℝ) : Prop :=
  ∀ U ∈ 𝓝 (0:Plane), ∃ K ⊆ U, SectionRegion K ∧
    ∃ (s r : ℝ) (Z : ℝ → Plane), s ≠ 0 ∧ GoodFrequency τ s r ∧
      Continuous Z ∧ Function.Periodic Z (2*π) ∧
      (∀ x y, Z x = Z y → ∃ n : ℤ, x = y + n • (2*π)) ∧
      frontier K = range Z ∧ ∀ t, F.returnMap (Z t) = Z (t+shift τ s r)

theorem RotatingSections.invariant (h : g.RotatingSections τ) :
    ∀ U ∈ 𝓝 (0:Plane), ∃ K ⊆ U, SectionRegion K ∧ g.returnMap '' frontier K = frontier K := by
  intro U hu
  obtain ⟨K,sub,hk,s,r,Z,_,_,_,_,_,fr,rot⟩ := h U hu
  refine ⟨K,sub,hk,?_⟩
  rw [fr]
  apply Set.Subset.antisymm
  · rintro _ ⟨_,⟨t,rfl⟩,rfl⟩
    exact ⟨_,(rot t).symm⟩
  · rintro _ ⟨t,rfl⟩
    exact ⟨_,⟨t-shift τ s r,rfl⟩,by rw [rot,sub_add_cancel]⟩

theorem MagneticTwist.rotating_sections (h : g.MagneticTwist A B τ)
    (hh : IsHarmonic p) (hp : Seed.Fits p) (hA : 0 < A) (hB : 0 < B)
    (ha : (5/2+3)*B/omega=A) (hb : (3-5/2)*A/omega=B) (hd : A^2-B^2=4*(5/2)/omega)
    (ht : τ ≠ 0) : g.RotatingSections τ := by
  intro U hu
  obtain ⟨n,ε,he,solve⟩ := circle_theorem ht
  obtain ⟨e,E,src,h0,all⟩ := h.small_twist hh hp hA hB ha hb hd zero_lt_one 5
  have ab := axes_product hA hB ha hb hd
  have small := small_graphs hA hB ab e src h0 hu
  obtain ⟨s,⟨⟨solver,graphs⟩,sm,rep,hit⟩,⟨r,hf⟩,hs⟩ :=
    (((solve.and small).and (all n ε he)).and ((good_frequency ht).and
      (eventually_mem_nhdsWithin))).exists
  obtain ⟨H,V,f,cv,per,pv,cf,pf,bd,fx,rot⟩ := (solver r hf _ sm).rotation hf hit
  obtain ⟨K,sub,hk,fr⟩ := graphs f cf pf bd
  have act (t : ℝ) : r+V t ∈ Icc 1 5 := fx t ▸ bd (H t)
  have tgt (t : ℝ) := (rep (H t,r+V t) (act t)).1
  let Z := fun t => e.symm (s • polarPoint A B (H t,r+V t))
  obtain ⟨cz,pz,inj⟩ := polar_embedding hA hB ab hs cv per pv
    (fun t => lt_of_lt_of_le zero_lt_one (act t).1) tgt
  refine ⟨K,sub,hk,s,r,Z,hs,hf,cz,pz,inj,?_,?_⟩
  · rw [fr]
    apply Set.Subset.antisymm
    · rintro _ ⟨x,rfl⟩
      obtain ⟨t,rfl⟩ := H.surjective x
      exact ⟨t,by simp only [Z,fx]⟩
    · rintro _ ⟨t,rfl⟩
      exact ⟨H t,by simp only [Z,fx]⟩
  intro t
  obtain ⟨_,source,_,ret⟩ := rep (H t,r+V t) (act t)
  rw [rot t] at ret
  exact (e.left_inv source).symm.trans (congrArg e.symm ret)

end PlasmaLean.Circular.Construction.Flow
