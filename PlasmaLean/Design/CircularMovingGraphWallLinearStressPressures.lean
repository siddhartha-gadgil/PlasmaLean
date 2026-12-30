/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphWallLinearStressLabel
public import PlasmaLean.Design.CircularMovingGraphWallLinearStressKernel

/-! # Four boundary pressures of order minus one-half -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist.GraphMetric
open PhaseData Frequency CoilControl CoilControl.SmoothBoundary CurvedFace
open scoped RealInnerProductSpace ContDiff
open Fields.QSRank
namespace WallLinear
open WallClose

namespace Stress
open Audit

variable {i o : CurvedFace} {Ψ : Space ≃ₜ Space}
    {U V D K W : Set Space} {l μ p q b C : ℝ} {j : Jet K 0}
    {A B G F : Map3} {H : Space → Space}
    {v : TraceVacuum l j A B G F}
    (u : WallData v H μ p q b i o U V D W Ψ C)

variable {ρ σ γ : ℝ}
    (s : ShiftCompletion (mass i o Ψ v ρ σ) (action u γ) 1)

/-- Common order minus one-half pressures on smooth spatial tests. Each bounded
linear functional acts on the full weighted half-order Fourier coordinates.
The first and last jump terms are the physical work per reference angular cell. -/
def Pressures (i o : CurvedFace) (Ψ : Space ≃ₜ Space) (W : Set Space) (r : Charges) : Prop :=
  ∃ P Q R S : Heights →L[ℝ] ℝ, ∀ Y : Space → Space, ContDiff ℝ 1 Y →
    ∃ f g : Heights, Reads i (Audit.component Ψ i Y) f ∧ Reads o (Audit.component Ψ o Y) g ∧
      r.inner Y = P f ∧ r.middle Y = R g - Q f ∧
      (tsupport Y ⊆ W → r.gap Y = -S g) ∧
      P f - Q f + r.first (Audit.component Ψ i Y) = 0 ∧
      R g - S g + r.last (Audit.component Ψ o Y) = 0

/-- Annular tests suffice once the pressure jump loads have been extended. -/
def Decomposition (i o : CurvedFace) (Ψ : Space ≃ₜ Space) (r : Charges)
    (Q R L M : Heights →L[ℝ] ℝ) : Prop :=
  ∀ Y : Space → Space, ContDiff ℝ 1 Y →
    ∃ f g : Heights, Reads i (Audit.component Ψ i Y) f ∧ Reads o (Audit.component Ψ o Y) g ∧
      r.middle Y = R g - Q f ∧ r.first (Audit.component Ψ i Y) = L f ∧
      r.last (Audit.component Ψ o Y) = M g

include u in
/-- Test the inner sheet by setting the outer displacement identically zero,
then solve the second balance by a common ambient test. -/
theorem reconstruct {r : Charges} {Q R L M : Heights →L[ℝ] ℝ}
    (m : Decomposition i o Ψ r Q R L M) (b : Balanced i o Ψ W r) (z : r.gap 0 = 0) :
    Pressures i o Ψ W r := by
  refine ⟨Q-L,Q,R,R+M,fun Y c => ?_⟩
  obtain ⟨f,g,ef,eg,y,a,d⟩ := m Y c
  obtain ⟨Z,cz,l,o'⟩ := isolate u c
  obtain ⟨h,k,eh,ek,t,_,w⟩ := m Z cz
  rw [l] at eh
  rw [o'] at ek w
  have p : WallMotion i o Ψ W (Audit.component Ψ i Y) 0 Y Z 0 :=
    ⟨c,cz,contDiff_const,by simp,fun _ => rfl,congrFun l,congrFun o',by simp⟩
  have g₁ := b p
  rw [t,eh.unique ef,ek.unique (reads_zero o),map_zero,zero_sub,z,a,w,
    ek.unique (reads_zero o),map_zero] at g₁
  have hi : r.inner Y = Q f - L f := by linarith only [g₁]
  refine ⟨f,g,ef,eg,hi,y,fun s => ?_,?_,?_⟩
  · have q : WallMotion i o Ψ W (Audit.component Ψ i Y) (Audit.component Ψ o Y) Y Y Y :=
      ⟨c,c,c,s,fun _ => rfl,fun _ => rfl,fun _ => rfl,fun _ => rfl⟩
    have g₂ := b q
    rw [hi,y,a,d] at g₂
    change r.gap Y = -(R g + M g)
    linarith only [g₂]
  · change Q f - L f - Q f + _ = 0
    rw [a]
    ring
  change R g - (R g + M g) + _ = 0
  rw [d]
  ring

end Stress
end WallLinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
