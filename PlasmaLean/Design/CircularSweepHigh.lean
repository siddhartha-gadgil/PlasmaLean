/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularSweepConserved

/-! # A point above the whole meridional section in the launch chart -/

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

theorem high_chart {f : ℝ → ℝ} {r : ℝ}
    (inside : ∀ t, d.Z t ∈ F.LaunchDomain)
    (cf : Continuous f) (eq : range (fun x => d.chart.C (x,f x)) = range d.Z)
    (pr : 0 < r) (sub : band f r ⊆ strip d) :
    ∃ q ∈ band f r, (∀ t, z t 0 < (d.chart.C q).2) ∧ q.2 ≠ f q.1 := by
  obtain ⟨u,hu,top⟩ := (curve_compact d).exists_isMaxOn (range_nonempty _) continuous_snd.continuousOn
  obtain ⟨v,hv⟩ := eq.symm.subset hu
  have mem : (v,f v) ∈ band f r := by simpa [band] using pr
  obtain ⟨_,_,_,_,chart⟩ := signed_chart d
  obtain ⟨a,nz,_⟩ := chart _ (sub mem)
  obtain ⟨D,ad,l,right⟩ := inverse_chart a nz
  have m : D (d.chart.C (v,f v)) ∈ band f r := by rw [l.self_of_nhds]; exact mem
  have nb := ad.continuousAt.eventually ((band_open cf r).eventually_mem m)
  change d.chart.C (v,f v) = u at hv
  rw [hv] at nb right
  let w := fun y : ℝ => (u.1,y)
  have lim : Tendsto w (𝓝[>] u.2) (𝓝 u) :=
    (show Continuous w by unfold w; fun_prop).continuousWithinAt
  obtain ⟨y,⟨dy,ey⟩,hy⟩ := ((lim.eventually (nb.and right)).and self_mem_nhdsWithin).exists
  refine ⟨_,dy,?_,?_⟩
  · intro t
    rw [ey]
    exact (top ((slice_range d inside).subset (mem_range_self t))).trans_lt hy
  intro bad
  have hq : d.chart.C (D (w y)) ∈ range (fun x => d.chart.C (x,f x)) :=
    ⟨_,congrArg d.chart.C (Prod.ext rfl bad.symm)⟩
  rw [ey] at hq
  exact (not_lt_of_ge (top (eq.subset hq))) hy

end Persist

end PlasmaLean.Circular.Construction.Flow
