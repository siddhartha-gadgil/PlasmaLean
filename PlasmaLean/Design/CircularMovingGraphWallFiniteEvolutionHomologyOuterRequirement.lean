/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionHomologyOuterMean

/-! # A nonzero surface motion requires signed pressure work -/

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

/-- Every nonzero displacement requires positive work earlier along
the path. The same lower bound, truncated at a fixed radius, applies
to excursions of arbitrary size and to paths with repeated reversals. -/
theorem requirement :
    ∃ δ > (0:ℝ), ∃ L > (0:ℝ), ∀ t ∈ I, ∀ d, Labels v m t d → d ≠ 0 →
      ∃ s ∈ Ioo (0:ℝ) 1, s*t ∈ I ∧ ∃ e, Labels v m (s*t) e ∧ 0 < 1+e.1 ∧
        L * (min δ ‖d‖)^2 ≤ 2*t * supply Ψ o v μ q γ m (s*t) e := by
  obtain ⟨g,c,b,i⟩ := recover w
  obtain ⟨R,φ,f,N,a,η,pη,j⟩ := comparison v.dom.co u.wall.op u.gap c b
  obtain ⟨κ,pκ,L,l,y⟩ := lower u a pm pq p₀ w.adiabatic
  let δ := min (η/2) (κ/2)
  have k : 0 < δ := lt_min (half_pos pη) (half_pos pκ)
  refine ⟨δ,k,L,l,?_⟩
  intro t ht d hd nd
  have p : 0 < min δ ‖d‖ := lt_min k (norm_pos_iff.mpr nd)
  have r : Continuous (fun s : ℝ => ‖g (s*t)‖) :=
    (c.continuous.comp (continuous_id.mul continuous_const)).norm
  obtain ⟨x,hx,e,m₀⟩ := first_reach r (by simp [b]) p
    (by rw [one_mul,i _ _ hd]; exact min_le_right _ _)
  have qe (s) (hs : s ∈ Icc 0 x) : f (s*t) = g (s*t) :=
    j _ (((m₀ _ hs).trans (min_le_left _ _)).trans_lt
      ((min_le_left _ _).trans_lt (half_lt_self pη)))
  have B (s) (hs : s ∈ Icc 0 x) : s*t ∈ I ∧ Labels v m (s*t) (f (s*t)) := by
    have h₀ := segment_mem hn z ht (show s ∈ Icc (0:ℝ) 1 from ⟨hs.1,hs.2.trans hx.2⟩)
    obtain ⟨d,u⟩ := h _ h₀
    rw [qe _ hs,i _ _ u]
    exact ⟨h₀,u⟩
  have A : ‖f (x*t)‖ = min δ ‖d‖ := (congrArg norm (qe _ (right_mem_Icc.mpr hx.1.le))).trans e
  have C : ‖f (x*t)‖ < κ := A.trans_lt ((min_le_left _ _).trans_lt
    ((min_le_right _ _).trans_lt (half_lt_self pκ)))
  obtain ⟨s,hs,D⟩ := mean u a w hx.1 B (norm_pos_iff.mp (A.trans_gt p)) (y _ C)
  rw [A] at D
  obtain ⟨hs₀,f₀⟩ := B _ (Ioo_subset_Icc_self hs)
  have E : 0 < 2*t * supply Ψ o v μ q γ m (s*t) (f (s*t)) :=
    pos_of_mul_pos_left ((mul_pos l (pow_pos p 2)).trans_le D) hx.1.le
  exact ⟨s,⟨hs.1,hs.2.trans_le hx.2⟩,hs₀,_,f₀,a.scale _,D.trans
    (mul_le_of_le_one_right E.le hx.2)⟩

end Affine

end Outer

end Homology

end Evolution

end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
