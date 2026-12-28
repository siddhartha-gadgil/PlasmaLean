/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteChart

/-! # Small normal graphs with enough control to absorb cubic errors -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist
open Metric

open PhaseData
open CoilControl CoilControl.SmoothBoundary
open Fields.QSRank
open scoped RealInnerProductSpace
namespace GraphMetric

open CurvedFace Frequency
open scoped ContDiff

namespace WallPath
namespace Nonlinear

variable {i o : CurvedFace} {Ψ : Space ≃ₜ Space}
    {U J D K W : Set Space} {l μ p q b C : ℝ} {j : Jet K 0}
    {A M G F : Map3} {H : Space → Space}
    {v : TraceVacuum l j A M G F} (u : WallData v H μ p q b i o U J D W Ψ C)
variable {V X Y Z : Space → Space} {f g : Label}

variable {γ h L : ℝ}

open FiniteLift

/-- A common graph lift for both pressure surfaces. -/
structure Motion (i o : CurvedFace) (Ψ : Space ≃ₜ Space) (W : Set Space)
    (f g : Label) (V : Space → Space) (Φ : Space ≃ₜ Space) : Prop where
  smooth : ContDiff ℝ 2 V
  wall : WallMotion i o Ψ W f g V V V
  inner : ∀ x, V (movedPoint Ψ i x) = f x • movedNormal Ψ i x
  outer : ∀ x, V (movedPoint Ψ o x) = g x • movedNormal Ψ o x
  map : Chart W V Φ

include u in
theorem lifts (c : Compatible v H W μ p q L) :
    ∃ δ > (0:ℝ), ∀ f g : Label, FiniteLift.Regular f → FiniteLift.Regular g →
      size 7 f + size 7 g ≤ δ →
      ∃ V Φ, Motion i o Ψ W f g V Φ ∧
      ∃ h : ℝ, Size V h ∧ h ≤ 1 ∧ 2*(2+L)*h ≤ 1/4 ∧
        weight v W * (cubic L*h^3) ≤ (weightedRow i f f + weightedRow o g g)/2 := by
  obtain ⟨d,pd,t⟩ := charts
  obtain ⟨A,a,pair⟩ := FiniteLift.pair u
  have pe := weight_nonneg v W
  have k := c.1
  have non := cubic_nonneg k
  obtain ⟨x,px,dx⟩ := exists_pos_mul_lt (lt_min pd one_pos) A
  obtain ⟨y,py,dy⟩ := exists_pos_mul_lt (by norm_num : (0:ℝ) < 1/4) (2*(2+L)*A)
  obtain ⟨z,pz,dz⟩ := exists_pos_mul_lt (by norm_num : (0:ℝ) < 1/2)
    (weight v W * cubic L * A)
  refine ⟨min x (min y z),lt_min px (lt_min py pz),?_⟩
  intro f g cf cg small
  obtain ⟨i₁,i₂,i₃⟩ := (show size 7 f + size 7 g ≤ x ∧ size 7 f + size 7 g ≤ y ∧
    size 7 f + size 7 g ≤ z by simpa [le_min_iff] using small)
  obtain ⟨V,h,cv,_,w,fi,fo,_,sz,r,m⟩ := pair f g cf cg
  have sh : Size V h := fun u =>
    ⟨(le_add_of_nonneg_right (norm_nonneg _)).trans (sz u),
      (le_add_of_nonneg_left (norm_nonneg _)).trans (sz u)⟩
  obtain ⟨l,l'⟩ := le_min_iff.mp (r.trans ((mul_le_mul_of_nonneg_left i₁ a.le).trans dx.le))
  obtain ⟨Φ,chart⟩ := t l cv sh w.supp
  refine ⟨V,Φ,⟨cv,w,fi,fo,chart⟩,h,sh,l',?_,?_⟩
  · refine (mul_le_mul_of_nonneg_left (r.trans (mul_le_mul_of_nonneg_left i₂ a.le))
      (show 0 ≤ 2*(2+L) by positivity)).trans ?_
    linarith only [dy]
  have t := mul_le_mul_of_nonneg_left m (mul_nonneg pe non)
  have b := (mul_le_mul_of_nonneg_left i₃ (show 0 ≤ weight v W * cubic L * A by positivity)
    ).trans dz.le
  have q := add_nonneg (weightedRow_nonneg i f) (weightedRow_nonneg o g)
  linarith only [t,mul_le_mul_of_nonneg_right b q]

end Nonlinear
end WallPath
end GraphMetric
end Persist
end PlasmaLean.Circular.Construction.Flow
