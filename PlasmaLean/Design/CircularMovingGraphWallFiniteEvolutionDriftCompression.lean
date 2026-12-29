/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionDriftSlope

/-! # Simultaneous compression and expansion in the translating shell -/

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

variable {R : ℝ}

/-- Every label of the first ball gains relative density and every
label of the second loses it, over every nondegenerate subinterval. -/
def OppositeRates (P : ℝ → Space ≃ₜ Space) (Ω : Set Space) (T k : ℝ) :=
  ∃ x y : Space, ∃ r > (0:ℝ), ball x r ⊆ Ω ∧ ball y r ⊆ Ω ∧
    Disjoint (ball x r) (ball y r) ∧
    (∀ t ∈ Icc 0 T, ∀ s ∈ Icc 0 T, s < t → ∀ z ∈ ball x r,
      k * (t-s) < density (P t) (P t z) - density (P s) (P s z)) ∧
    (∀ t ∈ Icc 0 T, ∀ s ∈ Icc 0 T, s < t → ∀ z ∈ ball y r,
      k * (t-s) < density (P s) (P s z) - density (P t) (P t z))

theorem opposite (a : Regular P) (e : P 0 = Homeomorph.refl _) (pt : 0 < T)
    (o : IsOpen Ω) {x y : Space} (mx : x ∈ Ω) (my : y ∈ Ω) {b : ℝ} (p : 0 < b)
    (hx : fieldDiv (Material.velocity P 0) x = -b)
    (hy : fieldDiv (Material.velocity P 0) y = b) :
    ∃ τ ∈ Ioc 0 T, OppositeRates P Ω τ (b/2) := by
  obtain ⟨τ,l,r,pr,ix,f⟩ := density_secants a e o mx pt (by positivity : 0 < b/4)
  obtain ⟨w,m,q,pq,iy,g⟩ := density_secants a e o my l.1 (by positivity : 0 < b/4)
  have u (t) (ht : t ∈ Icc 0 w) (s) (hs : s ∈ Icc 0 w) (j : s < t)
      (z) (hz : z ∈ ball x (min r q)) :
      b/2 * (t-s) < density (P t) (P t z) - density (P s) (P s z) := by
    have n := f t (Icc_subset_Icc_right m.2 ht) s (Icc_subset_Icc_right m.2 hs) z
      (ball_subset_ball (min_le_left _ _) hz)
    rw [hx,neg_neg,abs_of_pos (sub_pos.mpr j)] at n
    nlinarith only [(abs_le.mp n).1,mul_pos p (sub_pos.mpr j)]
  have v (t) (ht : t ∈ Icc 0 w) (s) (hs : s ∈ Icc 0 w) (j : s < t)
      (z) (hz : z ∈ ball y (min r q)) :
      b/2 * (t-s) < density (P s) (P s z) - density (P t) (P t z) := by
    have n := g t ht s hs z (ball_subset_ball (min_le_right _ _) hz)
    rw [hy,abs_of_pos (sub_pos.mpr j)] at n
    nlinarith only [(abs_le.mp n).2,mul_pos p (sub_pos.mpr j)]
  refine ⟨w,⟨m.1,m.2.trans l.2⟩,x,y,min r q,lt_min pr pq,
    (ball_subset_ball (min_le_left _ _)).trans ix,
    (ball_subset_ball (min_le_right _ _)).trans iy,?_,u,v⟩
  apply Set.disjoint_left.mpr
  intro z hx hy
  have l := right_mem_Icc.mpr m.1.le
  have k := left_mem_Icc.mpr m.1.le
  linarith only [u w l 0 k m.1 z hx,v w l 0 k m.1 z hy,mul_pos p m.1]

/-- The rate depends only on the speed and an enclosing radius, not
the derivatives of the cutoff. Ball sizes and duration may depend
on the realized solution. -/
theorem Cut.compression (d : Cut φ D E) (hx : x ∈ closure D) (hc : c ≠ 0)
    (op : IsOpen E) (o : 0 < R) (m : E ⊆ ball x R)
    (a : Regular P) (e : P 0 = Homeomorph.refl _) (w : Material.velocity P 0 = ramp φ c)
    (pt : 0 < T) : ∃ τ ∈ Ioc 0 T, OppositeRates P (E \ closure D) τ (‖c‖ / (2*R)) := by
  obtain ⟨⟨y,q,_,u⟩,z,r,_,v⟩ := d.divergence hx hc o m
  rw [show ‖c‖ / (2*R) = ‖c‖/R/2 by ring]
  exact opposite a e pt (op.sdiff isClosed_closure) q r
    (div_pos (norm_pos_iff.mpr hc) o) (by rw [w,u]) (by rw [w,v])

end Drift

end Evolution
end Nonlinear
end WallPath
end GraphMetric
end Persist
end PlasmaLean.Circular.Construction.Flow
