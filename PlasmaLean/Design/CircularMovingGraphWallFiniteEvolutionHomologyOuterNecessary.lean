/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionHomologyOuterRequirement
public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionHomologyOuterLoadSign

/-! # A necessary sign for the transverse stretch on any departing interface -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist.GraphMetric
open Metric PhaseData CoilControl CoilControl.SmoothBoundary
open Fields.QSRank
open scoped RealInnerProductSpace ContDiff
open CurvedFace Frequency
namespace WallPath.Nonlinear

namespace Evolution

open Material WallVacuum

namespace Homology

open Hyperbolic Interior

namespace Outer

namespace Affine

variable {i o : CurvedFace} {Ψ : Space ≃ₜ Space}
    {U J D K W : Set Space} {l μ p q b C : ℝ} {j : Jet K 0}
    {A M G F : Map3} {H : Space → Space}
    {v : TraceVacuum l j A M G F} (u : WallData v H μ p q b i o U J D W Ψ C)
variable {ρ σ γ t s : ℝ} {I : Set ℝ} {Y : Space → Space}

variable {m : Paths} {R : ℝ → Space ≃ₜ Space} {δ L r N : ℝ}
    {V X Z : Space → Space} {Ω : Set Space} {x : Space}

variable {φ : Space → ℝ} {f : ℝ → ℝ × Space}
variable {d : ℝ × Space}


variable (pm : 0 ≤ μ) (pq : q ≤ p) (p₀ : 0 ≤ q)
    (w : Solution v H W μ p q ρ σ γ m I) (hn : IsPreconnected I) (z : 0 ∈ I)
    (h : ∀ t ∈ I, ∃ d, Labels v m t d)
include u pm pq p₀ w hn z h

theorem necessary (ht : t ∈ I) (b : Labels v m t d) (n : d ≠ 0) :
    ∃ s ∈ Ioo (0:ℝ) 1, s*t ∈ I ∧ ∃ e, Labels v m (s*t) e ∧ 0 < 1+e.1 ∧
      0 < t * supply Ψ o v μ q γ m (s*t) e ∧
      ∃ y, let x := Forms.torusMap v.S v.w y
           0 < (Material.J m.shell (s*t) x - (1+e.1)^3) *
             (t * ⟪Material.velocity m.shell (s*t) x,movedNormal Ψ o y⟫) := by
  obtain ⟨δ,a,L,l,r⟩ := requirement u pm pq p₀ w hn z h
  obtain ⟨s,c,j,e,i,g,k⟩ := r t ht d b n
  have p : 0 < 2*t * supply Ψ o v μ q γ m (s*t) e :=
    (mul_pos l (pow_pos (lt_min a (norm_pos_iff.mpr n)) 2)).trans_le k
  rw [mul_assoc] at p
  have q := pos_of_mul_pos_right p (by norm_num)
  exact ⟨s,c,j,e,i,g,q,pointwise u pm p₀ w j g q⟩

/-- The shell may have an arbitrary transverse shear. Only departure
from the volume ratio of a homothety can power the outer motion. -/
theorem rigid
    (k : ∀ s ∈ I, ∀ e, Labels v m s e → 0 < 1+e.1 → ∀ y,
      let x := Forms.torusMap v.S v.w y
      (Material.J m.shell s x - (1+e.1)^3) *
        (s * ⟪Material.velocity m.shell s x,movedNormal Ψ o y⟫) ≤ 0)
    (ht : t ∈ I) (b : Labels v m t d) : d = 0 := by
  by_contra n
  obtain ⟨s,c,j,e,i,g,_,y,o⟩ := necessary u pm pq p₀ w hn z h ht b n
  have q := k _ j _ i g y
  dsimp only at q o
  apply q.not_gt
  convert mul_pos c.1 o using 1
  ring

omit h in
theorem rigid_jacobian
    (k : ∀ s ∈ I, ∃ e, Labels v m s e ∧
      ∀ x ∈ range (Forms.torusMap v.S v.w), Material.J m.shell s x = (1+e.1)^3)
    (ht : t ∈ I) (b : Labels v m t d) : d = 0 := by
  obtain ⟨f,_,_,j⟩ := recover w
  have H' (s) (hs : s ∈ I) : ∃ e, Labels v m s e := by
    obtain ⟨e,c,_⟩ := k _ hs
    exact ⟨e,c⟩
  refine rigid u pm pq p₀ w hn z H' ?_ ht b
  intro s hs e l _ y
  obtain ⟨d,g,n⟩ := k _ hs
  dsimp only
  rw [← j _ _ l,j _ _ g,n _ (mem_range_self y),sub_self,zero_mul]

end Affine

end Outer

end Homology

end Evolution

end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
