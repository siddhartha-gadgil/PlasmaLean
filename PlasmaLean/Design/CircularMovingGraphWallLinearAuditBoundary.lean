/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphWallLinearAuditTruncation

/-! # Bounded lifts of simultaneous height truncations -/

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

namespace Audit

variable {i o : CurvedFace} {Ψ : Space ≃ₜ Space}
    {U V D K W : Set Space} {l μ p q b C : ℝ} {j : Jet K 0}
    {A B G F : Map3} {H : Space → Space}
    {v : TraceVacuum l j A B G F}
    (u : WallData v H μ p q b i o U V D W Ψ C)

variable {ρ σ γ : ℝ}
    (s : ShiftCompletion (mass i o Ψ v ρ σ) (action u γ) 1)

theorem truncated_lift (r : RegularMove Ψ) (i o : CurvedFace)
    (op : IsOpen W) (sub : range (movedPoint Ψ i) ⊆ W)
    (d : Disjoint (range (movedPoint Ψ i)) (range (movedPoint Ψ o))) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ f : Surface, Half i f → ∀ S : Finset FaceMode,
      ∃ Z : Space → Space, ContDiff ℝ 1 Z ∧ tsupport Z ⊆ W ∧
        component Ψ i Z = WallL2.truncate i f S ∧ component Ψ o Z = 0 ∧
        motionEnergy Z ≤ L*i.loadHalf f := by
  obtain ⟨A,p,w⟩ := separated_lift r o i op sub d
  refine ⟨A*2,by positivity,?_⟩
  intro f h S
  obtain ⟨Z,c,z,a,b,e⟩ := w (WallL2.modes S) (loadCoeff (WallL2.weighted i f))
  rw [mul_assoc]
  exact ⟨Z,c,z,a.trans (truncation_eq _ _ _),b,e.trans
    (mul_le_mul_of_nonneg_left (mode_cost h _) p)⟩

private theorem add_cost {E : Type} [NormedAddCommGroup E] {x y : E} {A B C p q : ℝ}
    (a : ‖x‖^2 ≤ A*(B*p)) (b : ‖y‖^2 ≤ A*(C*q)) (pa : 0 ≤ A)
    (pb : 0 ≤ B) (pc : 0 ≤ C) (hp : 0 ≤ p) (hq : 0 ≤ q) :
    ‖x+y‖^2 ≤ (2*A*(B+C))*(p+q) := by
  apply (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le x y) 2).trans
  linarith only [a,b,sq_nonneg (‖x‖-‖y‖),mul_nonneg (mul_nonneg pa pb) hq,
    mul_nonneg (mul_nonneg pa pc) hp]

theorem finite_bound (pm : 0 < μ) (pp : 0 < p) (pq : 0 < q) (pg : 0 < γ)
    (hr : 0 < ρ) (hs : 0 < σ) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ f g : Surface, Half i f → Half o g → ∀ S : Finset FaceMode,
      ∃ a : Motion i o Ψ, first a = WallL2.truncate i f S ∧ last a = WallL2.truncate o g S ∧
        ‖s.i a‖^2 ≤ L*(i.loadHalf f + o.loadHalf g) := by
  obtain ⟨L,pL,h⟩ := common_upper u s pm pp pq pg hr hs
  obtain ⟨ci,co,sep⟩ := face_separation u
  obtain ⟨A,pA,a⟩ := truncated_lift u.reg i o u.wall.op ci sep
  obtain ⟨B,pB,b⟩ := truncated_lift u.reg o i u.wall.op co sep.symm
  refine ⟨2*L*(A+B),by positivity,?_⟩
  intro f g r t S
  obtain ⟨Z,c,z,l,m,e⟩ := a f r S
  obtain ⟨Y,d,y,n,k,w⟩ := b g t S
  refine ⟨common i o Ψ c + common i o Ψ d,?_,?_,?_⟩
  · change component Ψ i Z + component Ψ i Y = _
    rw [l,k,add_zero]
  · change component Ψ o Z + component Ψ o Y = _
    rw [n,m,zero_add]
  rw [map_add]
  exact add_cost ((h c z).trans (mul_le_mul_of_nonneg_left e pL))
    ((h d y).trans (mul_le_mul_of_nonneg_left w pL)) pL pA pB
    (i.loadHalf_nonneg _) (o.loadHalf_nonneg _)

end Audit
end WallLinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
