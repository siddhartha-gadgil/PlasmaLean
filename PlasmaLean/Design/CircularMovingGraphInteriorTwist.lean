/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularPersistExact

/-! # Stable area preserving dynamics around strictly interior sections -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

open PhaseData Stress Metric Persist

namespace Persist

/-- Every small enough vacuum perturbation on a compactly contained collar
induces an analytic area preserving twist map on the same section band. -/
theorem interior_twist {p : Poly} {F : Flow p (2*π)} {R z : ℝ → ℝ → ℝ} {ι : ℝ}
    (d : SectionWitness F R z ι) (o : IrrationalTorus p R z ι)
    (inside : ∀ t, d.Z t ∈ F.LaunchDomain) (vac : VacuumField domain (target p))
    {V : Set Space} (ov : IsOpen V) (sub : range (torusMap R z) ⊆ V) :
    ∃ δ : ℝ, 0 < δ ∧ cthickening δ (range (torusMap R z)) ⊆ V ∧
      let U := thickening δ (range (torusMap R z))
      ∃ ρ : ℝ, 0 < ρ ∧ cthickening ρ (range d.Z) ⊆ F.LaunchDomain ∧
        Stable (target p) (2*π) U (cthickening ρ (range d.Z)) ∧
        ∃ (f : ℝ → ℝ) (r σ c ε : ℝ), AnalyticOnNhd ℝ f univ ∧ Function.Periodic f (2*π) ∧
          range (fun x => d.chart.C (x,f x)) = range d.Z ∧ 0 < r ∧
          band f r ⊆ strip d ∧ |σ| = 1 ∧ 0 < c ∧ 0 < ε ∧
          (∀ q ∈ band f r, c < σ * deriv (fun t => (d.chart.R (q.1,t)).1) q.2) ∧
          Annular d (band f r) σ c U ε := by
  obtain ⟨δ,pδ,sk⟩ := o.2.2.2.2.1.periodicTorus.isCompact_range_torusMap.exists_cthickening_subset_open
    (ov.inter vac.isOpen) (subset_inter sub (fun _ h => o.in_domain h))
  let U := thickening δ (range (torusMap R z))
  have op : IsOpen U := isOpen_thickening
  have inc : range (torusMap R z) ⊆ U := self_subset_thickening pδ _
  obtain ⟨ρ,pr,ms,stable⟩ := section_stable d o inside vac op inc
  obtain ⟨S,σ,c,b,os,cov,sg,pc,pb,seed,tw⟩ := uniform_twist d o inside vac op inc
  have ins : S ⊆ strip d := by
    intro q hq
    exact ((tw (target p) (vac.mono op (fun _ hx => (sk (thickening_subset_cthickening _ _ hx)).2))
      (fun _ _ => by simp [pb])).2 q hq).2.1
  obtain ⟨f,r,cf,pf,eq,rad,h⟩ := annular_cover d os ins cov
  have inB : band f r ⊆ strip d := by
    intro y hy
    obtain ⟨q,hq,k,rfl⟩ := h hy
    simpa [strip] using ins hq
  refine ⟨δ,pδ,sk.trans inter_subset_left,ρ,pr,ms,stable,f,r,σ,c,b/2,(profile d rad pf eq inB).1,pf,eq,rad,inB,sg,
    pc,half_pos pb,?_,on_band d (band_open cf r) h (apply_twist d tw op (Subset.refl _) (half_lt_self pb))⟩
  intro y hy
  obtain ⟨q,hq,k,rfl⟩ := h hy
  exact seed_translate d (seed q hq) k

end Persist
end PlasmaLean.Circular.Construction.Flow
