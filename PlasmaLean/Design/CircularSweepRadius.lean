/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularSixOrdered

/-! # Positive cylindrical radius on the full launch strip -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist
open Set Filter Topology Fields Real Axis

open PolynomialField Vacuum Design.RationalStellarator Rotation
open Harmonic Control Forms Contract CircleEquation

variable {p : Poly} {F : Flow p (2*π)} {R z : ℝ → ℝ → ℝ} {ι : ℝ}

theorem chart_positive (d : SectionWitness F R z ι) {q : Plane} (hq : q ∈ strip d) :
    0 < 1+(d.chart.C q).1 := by
  obtain ⟨A,B,τ,s,r,l,_,_,_,_,_,_,_,lo,hi,_,coord⟩ := d.polar
  change q.2 ∈ Ioo d.chart.lo d.chart.hi at hq
  rw [lo,hi] at hq
  rw [coord]
  have launch := (l.regular q (Ioo_subset_Icc_self hq)).2.2.2.2.self_of_nhds
  have pos := (launch.2 0 ⟨(neg_neg_of_pos two_pi_pos).le,two_pi_pos.le⟩).2.1
  rwa [launch.1] at pos

theorem sweep_radius (d : SectionWitness F R z ι) (_h : IrrationalTorus p R z ι)
    {f : ℝ → ℝ} {r : ℝ} (_af : AnalyticOnNhd ℝ f univ) (_pf : Function.Periodic f (2*π))
    (_eq : range (fun x => d.chart.C (x,f x)) = range d.Z) (pr : 0 < r)
    (ins : band f r ⊆ strip d) :
    ∃ s : ℝ, 0 < s ∧ ∀ q ∈ band f s, 0 < 1+(d.chart.C q).1 :=
  ⟨r,pr,fun _ hq => chart_positive d (ins hq)⟩

end PlasmaLean.Circular.Construction.Flow.Persist
