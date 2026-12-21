/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularSweepConstruction

/-! # A lift of the original launch curve with its prescribed phase -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist
open Metric

variable {p : Poly} {F : Flow p (2*π)} {R z : ℝ → ℝ → ℝ} {ι : ℝ}
  {V : Set Space} {B : Space → Space} {σ c ω : ℝ} {S : Set Plane}
  {Y : ℝ → Plane} (d : SectionWitness F R z ι)

theorem base_curve {f : ℝ → ℝ} {r : ℝ} (pf : Function.Periodic f (2*π))
    (eq : range (fun x => d.chart.C (x,f x)) = range d.Z)
    (pr : 0 < r) (sub : band f r ⊆ strip d) :
    ∃ Y : ℝ → Plane, AnalyticOnNhd ℝ Y univ ∧
      (∀ t, Y (t+2*π) = Y t + ((2*π,0):Plane)) ∧ (∀ t, Y t ∈ band f r) ∧
      ∀ t, d.chart.C (Y t) = d.Z t := by
  obtain ⟨τ,s,u,E,g,α,ins,_,phase,an⟩ := phased d
  refine ⟨fun t => g.X (t-α),fun t _ => (an _ trivial).comp
    (analyticAt_id.sub analyticAt_const),?_,?_,fun t => by rw [phase,sub_add_cancel]⟩
  · intro t
    dsimp only
    rw [add_sub_right_comm]
    simp [InvariantGraph.X,g.degree,g.periodic (t-α)]
  · intro t
    have h := (profile d pr pf eq sub).2 _ (ins (t-α)) ⟨_,(phase _).symm⟩
    change |(g.X (t-α)).2-f (g.X (t-α)).1| < r
    rwa [h,sub_self,abs_zero]

end Persist

end PlasmaLean.Circular.Construction.Flow
