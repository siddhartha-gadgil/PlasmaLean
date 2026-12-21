/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularPersistNeighborhood

/-! # Strict twist on one open neighborhood covering the whole outer section -/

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
  {V : Set Space} (d : SectionWitness F R z ι)

def UniformTwist (V : Set Space) :=
  ∃ (S : Set Plane) (σ c δ : ℝ), IsOpen S ∧ range d.Z ⊆ d.chart.C '' S ∧
    |σ| = 1 ∧ 0 < c ∧ 0 < δ ∧
    (∀ q ∈ S, c < σ * deriv (fun t => (d.chart.R (q.1,t)).1) q.2) ∧
    ∀ B : Space → Space, VacuumField V B →
      (∀ x ∈ V, dist (B x) (target p x) < δ ∧
        dist (fderiv ℝ B x) (fderiv ℝ (target p) x) < δ) →
      (∀ x, lifted d (back B (2*π)) (x + ((2*π,0) : Plane)) =
        lifted d (back B (2*π)) x + ((2*π,0) : Plane)) ∧
      ∀ q ∈ S, Travels V B (2*π) (d.chart.C q) ∧ Twists d (back B (2*π)) σ c q

theorem uniform_twist (h : IrrationalTorus p R z ι) (inside : ∀ x, d.Z x ∈ F.LaunchDomain)
    (vac : VacuumField domain (target p)) (ov : IsOpen V) (cov : range (torusMap R z) ⊆ V) :
    UniformTwist d V := by
  obtain ⟨K,cp,eq,ins⟩ := compact_graph d
  obtain ⟨σ,c,sg,pc,ok⟩ := signed_chart d
  let P := fun (B : Space → Space) (q : Plane) =>
    Travels V B (2*π) (d.chart.C q) ∧ Twists d (back B (2*π)) σ c q
  have ev : ∀ q ∈ K, ∀ᶠ w in fields (target p) V ×ˢ 𝓝 q, P w.1 w.2 := by
    intro q hq
    obtain ⟨i,j⟩ := ins q hq
    obtain ⟨a,_,r,t⟩ := ok q i
    obtain ⟨b,det,_⟩ := ok _ j
    have m : d.chart.C q ∈ range d.Z := eq ▸ mem_image_of_mem _ hq
    filter_upwards [local_transfer d h inside vac ov cov i j m a b det r t] with w hw
    exact ⟨hw.2.1,glue d hw.1 (ok _ hw.1).2.2.1.continuousAt hw.2.2⟩
  obtain ⟨S,o,sub,e⟩ := neighborhood cp ev
  obtain ⟨δ,pδ,good⟩ := fields_mem e
  refine ⟨S ∩ strip d,σ,c,δ,o.inter (strip_open d),?_,sg,pc,pδ,
    fun q hq => (ok q hq.2).2.2.2,fun B v close =>
      ⟨lifted_degree d _,fun q hq => good B v close q hq.1⟩⟩
  rw [← eq]
  exact image_mono fun q hq => ⟨sub hq,(ins q hq).1⟩

end Persist

end PlasmaLean.Circular.Construction.Flow
