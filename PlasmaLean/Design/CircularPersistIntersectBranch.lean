/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularPersistData

/-! # Complex trial data for normalized pressure traces -/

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
  {B : Plane → Space} {t x r b : ℝ} {g : Plane → ℝ} {V : Set Space} {W : Space → Space}

def IntersectingBranch (d : SectionWitness F R z ι) (f : ℝ → ℝ) (ρ σ c : ℝ) (V : Set Space)
    (N : ℝ) :=
  MarkedBranch d f ρ σ c V N ∧
  ∀ (t x r b : ℝ) (a : WindingTrace (torusMap R z) (target p ∘ torusMap R z) t x r b),
    |x-ι| < 1/4 → 0 < r → ∀ W : Space → Space, VacuumField V W →
    (∀ m ∈ V, ‖W m - target p m‖ ≤ N ∧ ‖fderiv ℝ W m - fderiv ℝ (target p) m‖ ≤ N) →
    (∀ q, W (torusMap R z q) = a.X q) → ∃ L : ℝ ≃o ℝ,
      AnalyticOnNhd ℝ (fun u => L u) univ ∧ AnalyticOnNhd ℝ (fun u => L.symm u) univ ∧
      (∀ u, L (u+2*π) = L u + 2*π) ∧ (∀ u, deriv (fun y => L y) u ∈ Icc (1/4:ℝ) 3) ∧
      PreparedGraph (band f ρ) (lifted d (back W (2*π))) (area d W) L (f ∘ L) (offset d x) ∧
      IntersectionData (lifted d (back W (2*π))) L (f ∘ L)

theorem intersect_branch (d : SectionWitness F R z ι) {f : ℝ → ℝ} {ρ σ c N : ℝ}
    (af : AnalyticOnNhd ℝ f univ) (pf : Function.Periodic f (2*π)) (pr : 0 < ρ)
    (ins : band f ρ ⊆ strip d) (sg : |σ| = 1) (pc : 0 < c) (ann : MarkedBranch d f ρ σ c V N) :
    IntersectingBranch d f ρ σ c V N := by
  refine ⟨ann,?_⟩
  intro t x r b a close pos W vac bd val
  obtain ⟨L,al,ai,deg,low,rot⟩ := ann.2 t x r b a close pos W vac bd val
  obtain ⟨ret,tw⟩ := ann.1.1.1 W vac bd
  have ar := ann.1.1.2 W vac bd
  refine ⟨L,al,ai,deg,low,prepare_graph (band_open af.continuous ρ) ?_
    (fun q hq => (tw q hq).2.2.2.1) ar ret ?_ ?_ ?_ rot low sg pc
    (fun q hq => (tw q hq).2.2.2.2),?_⟩
  · intro y
    simp [band,pf y.1]
  · intro y _
    exact (al y trivial).prod ((af (L y) trivial).comp (al y trivial))
  · intro y
    simp [deg,pf (L y)]
  · intro y
    simp [band,pr]
  · refine intersection_data af pf pr (fun q hq => (tw q hq).2.2.2.1) ret ar ?_
      al deg low L.surjective (fun _ => rfl) rot
    intro q hq
    have h := ins hq
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,lo,hi,_⟩ := d.polar
    simp only [strip,lo,hi,mem_ofPred_eq,mem_Ioo] at h
    constructor <;> linarith [h.1,h.2]

end Persist

end PlasmaLean.Circular.Construction.Flow
