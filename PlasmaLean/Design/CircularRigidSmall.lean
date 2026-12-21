/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularRigidWitness

/-! # Remembering a twist chart for arbitrarily small Diophantine tori -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

variable {p : Poly} {F : Flow p (2*π)} {A B τ : ℝ}

theorem MagneticTwist.small_section (tw : F.MagneticTwist A B τ)
    (hh : IsHarmonic p) (hp : Seed.Fits p) (hA : 0 < A) (hB : 0 < B)
    (ha : (5/2+3)*B/omega=A) (hb : (3-5/2)*A/omega=B) (hd : A^2-B^2=4*(5/2)/omega)
    (ht : τ ≠ 0) {ε : ℝ} (he : 0 < ε) {V : Set Plane} (hv : V ∈ 𝓝 0) :
    ∃ (R z : ℝ → ℝ → ℝ) (ι γ : ℝ), IrrationalTorus p R z ι ∧
      (∀ x, torusRadius R z x ∈ Ioo 0 ε) ∧ 0 < γ ∧ γ ≤ 1 ∧
      ι ∈ CoilControl.retained (2*γ) 1 ∧ ∃ d : SectionWitness F R z ι, ∀ x, d.Z x ∈ V := by
  have c : Continuous (fun s : ℝ => s^2 * |τ|) := by fun_prop
  have tiny : ∀ᶠ s : ℝ in 𝓝 0, s^2 * |τ| < 1/4 :=
    (c.tendsto 0).eventually (gt_mem_nhds (by norm_num))
  have rot := tw.lifted_sections hh hp hA hB ha hb hd ht
    (S := {s | NearShift τ s ∧ s^2 * |τ| < 1/4})
    ((twist_near (τ := τ)).and (tiny.filter_mono nhdsWithin_le_nhds))
  obtain ⟨R,z,ι,h,⟨s,r,k,Z,hs,hf,⟨⟨near,scale⟩,⟨l⟩⟩,eq,d,per,sm,sub,x,y⟩,rad⟩ :=
    F.small_torus_with hh hp ht rot he hv
  obtain ⟨γ,pg,lg,raw⟩ := hf.retained_shift ht hs
  have ok : ι ∈ CoilControl.retained (2*γ) 1 := by
    rw [eq]
    exact retained_relabel raw k
  exact ⟨R,z,ι,γ,h,rad,pg,lg,ok,⟨Z,shift τ s r,k,hf.irrational_shift ht hs,
    eq,d,sm,per,l.asChart hA hB ht hs near hf,l.lift hA hB ht hs near hf,
    ⟨A,B,τ,s,r,l,hA,hB,ht,hs,scale,hf,rfl,rfl,rfl,rfl,rfl⟩,x,y⟩,sub⟩

end PlasmaLean.Circular.Construction.Flow
