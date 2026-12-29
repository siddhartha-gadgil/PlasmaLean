/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionDriftMagneticPatch

/-! # Paired shell regions with quantitative density and magnetic rates -/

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

namespace Evolution

open Material WallVacuum

namespace Drift
open Interior

variable {Ω D E : Set Space} {P : ℝ → Space ≃ₜ Space} {I : Set ℝ}
    {μ p ρ γ t : ℝ} {B : Space → Space} {x : Space}
    {N : ℝ → Space → ℝ} {U G : ℝ → Space → Space}

variable {φ : Space → ℝ} {c : Space} {T : ℝ}

variable {h β : ℝ}

def CoupledChanges (P : ℝ → Space ≃ₜ Space) (B : Space → Space)
    (b β T : ℝ) (Ω : Set Space) : Prop :=
  ∃ x y : Space, ∃ r > (0:ℝ), ball x r ⊆ Ω ∧ ball y r ⊆ Ω ∧
    Disjoint (ball x r) (ball y r) ∧ Changing P B b β (Icc 0 T) (ball x r) ∧
      Changing P B (-b) β (Icc 0 T) (ball y r)

theorem Changing.increase {b s : ℝ} (p : 0 < b) (a : Changing P B b β I D)
    (ht : t ∈ I) (hs : s ∈ I) (st : s < t) (hx : x ∈ D) :
    b/2 * (t-s) < density (P t) (P t x) - density (P s) (P s x) := by
  have k := (a t ht s hs st x hx).1
  rw [abs_of_pos p] at k
  nlinarith only [(abs_le.mp k).1,mul_pos p (sub_pos.mpr st)]

theorem Changing.decrease {b s : ℝ} (p : 0 < b) (a : Changing P B (-b) β I D)
    (ht : t ∈ I) (hs : s ∈ I) (st : s < t) (hx : x ∈ D) :
    b/2 * (t-s) < density (P s) (P s x) - density (P t) (P t x) := by
  have k := (a t ht s hs st x hx).1
  rw [abs_neg,abs_of_pos p] at k
  nlinarith only [(abs_le.mp k).2,mul_pos p (sub_pos.mpr st)]

theorem CoupledChanges.opposite {b : ℝ} (q : CoupledChanges P B b β T D) (p : 0 < b) :
    OppositeRates P D T (b/2) := by
  obtain ⟨x,y,r,o,h,k,j,f,g⟩ := q
  exact ⟨x,y,r,o,h,k,j,fun _ ht _ hs st _ hx => f.increase p ht hs st hx,
    fun _ ht _ hs st _ hy => g.decrease p ht hs st hy⟩

theorem Collar.changes (a : Collar φ D E B h β) (o : IsOpen E) (u : Side (E \ D) B)
    (hc : c ≠ 0) (r : Regular P) (e : P 0 = Homeomorph.refl _)
    (w : Material.velocity P 0 = ramp φ c) (pt : 0 < T)
    (j : ∀ t ∈ Icc 0 T, ∀ x, 0 < J P t x) :
    ∃ τ ∈ Ioc 0 T, CoupledChanges P B (‖c‖/h) β τ (E \ closure D) := by
  have p := div_pos (norm_pos_iff.mpr hc) a.pos
  obtain ⟨x,ix,b,k⟩ := a.ray hc
  obtain ⟨y,iy,d,g⟩ := a.ray (neg_ne_zero.mpr hc)
  have m : fieldDiv (ramp φ c) y = -(-(‖c‖/h)) := by
    rw [a.toCut.div_ramp,map_neg,norm_neg] at g
    rw [a.toCut.div_ramp,← g,neg_neg]
  obtain ⟨τ,q,R,rR,ex,f⟩ := changing_ball a.toCut a.field o u b ix r e w pt j k p.ne'
  have s := Icc_subset_Icc_right (b := 0) q.2
  obtain ⟨σ,l,S,sS,ey,g⟩ := changing_ball a.toCut a.field o u d.neg iy r e w q.1
    (fun t ht => j t (s ht)) m (neg_ne_zero.mpr p.ne')
  have h₁ := f.restrict (Icc_subset_Icc_right (b := 0) l.2) (ball_subset_ball (min_le_left R S))
  have h₂ := g.restrict Subset.rfl (ball_subset_ball (min_le_right R S))
  refine ⟨σ,⟨l.1,l.2.trans q.2⟩,x,y,min R S,lt_min rR sS,
    (ball_subset_ball (min_le_left _ _)).trans ex,
    (ball_subset_ball (min_le_right _ _)).trans ey,?_,h₁,h₂⟩
  apply Set.disjoint_left.mpr
  intro z zx zy
  have v := right_mem_Icc.mpr l.1.le
  have a := left_mem_Icc.mpr l.1.le
  linarith only [h₁.increase p v a l.1 zx,h₂.decrease p v a l.1 zy,mul_pos p l.1]

end Drift

end Evolution
end Nonlinear
end WallPath
end GraphMetric
end Persist
end PlasmaLean.Circular.Construction.Flow
