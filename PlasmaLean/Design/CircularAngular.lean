/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularNormalize
public import PlasmaLean.Design.CircularThirdExpansion

/-! # A nonzero mean angular coefficient for an individual magnetic return -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Set Harmonic Axis Filter MeasureTheory Control
open scoped Topology

variable {p : Poly}

theorem normalizes_exists (g : Flow p (2*π)) (hh : IsHarmonic p) (hp : Seed.Fits p) :
    ∃ Q C, g.Normalizes Q 0 C ∧ Continuous C := by
  obtain ⟨W,V,hw,cv,h⟩ := g.third_expansion hh hp
  exact g.normalize hw cv h

/-- A single value is attained and every allowed normalization gives it. -/
def HasAngularMean (g : Flow p (2*π)) (A B m : ℝ) : Prop :=
  (∃ Q C, g.Normalizes Q 0 C ∧ Continuous C) ∧
  ∀ Q H C, g.Normalizes Q H C → Continuous C → angularMean A B C = m

theorem exact_slope : magneticSlope (5/2) omega = 300*π/11 := by
  unfold magneticSlope
  rw [omega_sq]
  ring

/-- One of two choices gives a uniform separation from zero for all higher
programs, including those chosen after the amplitude has been fixed. -/
theorem separated (g : Flow p (2*π)) (hh : IsHarmonic p) (hp : Seed.Fits p)
    (A B : ℝ) (ha : (5/2+3)*B/omega=A) (hb : (3-5/2)*A/omega=B)
    (hd : A^2-B^2=4*(5/2)/omega) (c : Program) :
    ∃ k m : ℝ, (k = 0 ∨ k = 1) ∧ 150*π/11 ≤ |m| ∧
      ∀ (b : Program) (f : Flow (p + Control.tail k b) (2*π)), f.HasAngularMean A B m := by
  have ih (k : ℝ) (b : Program) := harmonic_add hh (tail_harmonic k b)
  have iq (k : ℝ) (b : Program) : Seed.Fits (p + Control.tail k b) :=
    preserve hp (higher_add (high_fourth k) (high_addition 4 (by norm_num) b))
  obtain ⟨r⟩ := flow_exists (ih 0 c) (iq 0 c) (show 0 ≤ 2*π by positivity)
  obtain ⟨Q,C,hs,cc⟩ := r.normalizes_exists (ih 0 c) (iq 0 c)
  let m := angularMean A B C
  have pick : ∃ k : ℝ, (k = 0 ∨ k = 1) ∧ 150*π/11 ≤ |m + k*(300*π/11)| := by
    by_cases h : 150*π/11 ≤ |m|
    · exact ⟨0,Or.inl rfl,by simpa using h⟩
    refine ⟨1,Or.inr rfl,le_trans ?_ (le_abs_self _)⟩
    linarith [neg_le_abs m]
  obtain ⟨k,hk,hm⟩ := pick
  refine ⟨k,_,hk,hm,?_⟩
  intro b f
  refine ⟨f.normalizes_exists (ih k b) (iq k b),?_⟩
  intro R J D hj cd
  have e := g.normalized_slope hh hp k 0 b c f r A B ha hb hd hs hj cc cd
  rw [exact_slope,sub_zero] at e
  unfold m
  exact (sub_eq_iff_eq_add.mp e).trans (add_comm ..)

end PlasmaLean.Circular.Construction.Flow

namespace PlasmaLean.Circular.Construction
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Set Harmonic Axis Filter Control
open scoped Topology

/-- The maximum, two mirrors, and nonzero angular coefficient belong to
the same field. The requested quartic bounce integral remains freely
prescribable. The action threshold is fixed throughout. -/
theorem angular_construction :
    ∃ θ ∈ Ioo 0 π, ∃ s ∈ Ioo (-θ) θ, ∃ A B m : ℝ,
    0 < A ∧ 0 < B ∧ (5/2+3)*B/omega=A ∧ (3-5/2)*A/omega=B ∧
    A^2-B^2=4*(5/2)/omega ∧ 150*π/11 ≤ |m| ∧
    ∃ (p : Poly) (k : ℝ), (k = 0 ∨ k = 1) ∧ ∀ y : ℝ, ∃ b : Program,
      quartic θ s b = y ∧
      let q := p + Control.tail k b
      IsHarmonic q ∧ Seed.Fits q ∧ VacuumField domain (target q) ∧
      (∃ f : Flow q π, (∀ᶠ z in 𝓝[≠] (0:Plane), f.labelAction θ z < f.labelAction θ 0) ∧
        ∀ᶠ z in 𝓝 (0:Plane), ∃ l r, f.Mirrors θ z.1 z.2 1 l r) ∧
      Nonempty (Flow q (2*π)) ∧ ∀ F : Flow q (2*π), F.HasAngularMean A B m := by
  obtain ⟨θ,ht,s,hs,onto,_,_,_,_,p,hh,hp,g,h⟩ := magnetic_family
  obtain ⟨A,B,hA,hB,ha,hb,hd⟩ := magnetic_axes
  obtain ⟨c,_⟩ := onto 0
  obtain ⟨k,m,hk,hm,all⟩ := g.separated hh hp A B ha hb hd c
  refine ⟨θ,ht,s,hs,A,B,m,hA,hB,ha,hb,hd,hm,p,k,hk,?_⟩
  intro y
  obtain ⟨b,hy⟩ := onto y
  obtain ⟨ih,iq,hv,peak,F,_⟩ := h k b
  exact ⟨b,hy,ih,iq,hv,peak,⟨F⟩,all b⟩

end PlasmaLean.Circular.Construction
