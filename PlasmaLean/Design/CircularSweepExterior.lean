/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularSweepHigh
public import PlasmaLean.Design.CircularSweepSide
public import PlasmaLean.Design.CircularSweepRay

/-! # Detecting an exterior side without a choice of chart orientation -/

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

open PhaseData
variable {p : Poly} {F : Flow p (2*π)} {R z : ℝ → ℝ → ℝ} {ι : ℝ}
  {V : Set Space} {B : Space → Space} {σ c ω : ℝ} {S : Set Plane}
  {Y : ℝ → Plane} (d : SectionWitness F R z ι)

def Exterior (f : ℝ → ℝ) (r τ : ℝ) :=
  ∀ q ∈ band f r, 0 < τ*(q.2-f q.1) → point (0,d.chart.C q) ∉ closure (core R z)

theorem exterior_side {f : ℝ → ℝ} {r a ε : ℝ}
    (h : IrrationalTorus p R z ι) (c : ConfiningCore B R z a ε)
    (inside : ∀ t, d.Z t ∈ F.LaunchDomain)
    (cf : Continuous f) (pf : Function.Periodic f (2*π))
    (eq : range (fun x => d.chart.C (x,f x)) = range d.Z)
    (pr : 0 < r) (sub : band f r ⊆ strip d) :
    ∃ τ : ℝ, |τ| = 1 ∧ Exterior d f r τ := by
  obtain ⟨q,mq,big,ne⟩ := high_chart d inside cf eq pr sub
  obtain ⟨τ,sg,side⟩ : ∃ τ : ℝ, |τ| = 1 ∧ 0 < τ*(q.2-f q.1) := by
    rcases ne.lt_or_gt with lt|gt
    · exact ⟨-1,by norm_num,by linarith⟩
    · exact ⟨1,abs_one,by linarith⟩
  let U := {y : Plane | y ∈ band f r ∧ 0 < τ*(y.2-f y.1)}
  let G := fun y => point (0,d.chart.C y)
  obtain ⟨_,_,_,_,chart⟩ := signed_chart d
  have cg : ContinuousOn G U := fun y hy => (point_smooth.continuous.continuousAt.comp
    (f := fun v => ((0:ℝ),d.chart.C v)) (continuousAt_const.prodMk
      (chart _ (sub hy.1)).1.continuousAt)).continuousWithinAt
  have path := (side_connected cf sg pr).image' cg
  have dis : Disjoint (G '' U) (range (torusMap R z)) := by
    rw [Set.disjoint_left]
    rintro _ ⟨y,hy,rfl⟩ hit
    obtain ⟨t,e⟩ := section_mem h (chart_positive d (sub hy.1)) hit
    have mem : d.chart.C y ∈ range d.Z :=
      (slice_range d inside).subset ⟨t,e.symm⟩
    have ht := hy.2
    rw [(profile d pr pf eq sub).2 y (sub hy.1) mem,sub_self,mul_zero] at ht
    exact lt_irrefl _ ht
  have out := outside_core (h.2.1 1 one_pos).isCompact_range_torusMap.isClosed path dis
    (mem_image_of_mem G (show q ∈ U from ⟨mq,side⟩)) (exterior_ray h c (chart_positive d (sub mq)) big)
  exact ⟨τ,sg,fun y hy pos => Set.disjoint_left.mp out (mem_image_of_mem G ⟨hy,pos⟩)⟩

end Persist

end PlasmaLean.Circular.Construction.Flow
