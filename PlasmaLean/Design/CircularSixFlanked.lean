/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularSixFlanks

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

def FlankedBranch (d : SectionWitness F R z ι) (f : ℝ → ℝ) (ρ σ c : ℝ) (V : Set Space)
    (N : ℝ) :=
  PersistentBranch d f ρ σ c V N ∧
  ∀ (t x r b : ℝ) (a : WindingTrace (torusMap R z) (target p ∘ torusMap R z) t x r b),
    |x-ι| < 1/4 → 0 < r → ∀ W : Space → Space, VacuumField V W →
    (∀ m ∈ V, ‖W m - target p m‖ ≤ N ∧ ‖fderiv ℝ W m - fderiv ℝ (target p) m‖ ≤ N) →
    (∀ q, W (torusMap R z q) = a.X q) → ∃ L : ℝ ≃o ℝ,
      AnalyticOnNhd ℝ (fun u => L u) univ ∧ AnalyticOnNhd ℝ (fun u => L.symm u) univ ∧
      (∀ u, L (u+2*π) = L u + 2*π) ∧ (∀ u, deriv (fun y => L y) u ∈ Icc (1/4:ℝ) 3) ∧
      ∀ η : ℝ, 0 < η → η ≤ 1 → offset d x/(2*π) ∈ CoilControl.retained η 3 →
        Flanks (lifted d (back W (2*π))) f L (offset d x) σ ρ

theorem flanked_branch (d : SectionWitness F R z ι) {f : ℝ → ℝ} {ρ σ c N : ℝ}
    (af : AnalyticOnNhd ℝ f univ) (pf : Function.Periodic f (2*π))
    (sg : |σ| = 1) (pc : 0 < c) (pr : 0 < ρ)
    (ann : PersistentBranch d f ρ σ c V N) : FlankedBranch d f ρ σ c V N := by
  refine ⟨ann,?_⟩
  intro t x r b a close pos W vac bd val
  obtain ⟨L,al,ai,deg,low,prep,hit⟩ := ann.1.2 t x r b a close pos W vac bd val
  obtain ⟨_,tw⟩ := ann.1.1.1.1.1 W vac bd
  refine ⟨L,al,ai,deg,low,fun _ pe le hf => flanks af pf al deg low sg pc pr
    (fun q hq => (tw q hq).2.2.2.1.differentiableAt)
    (fun q hq => (tw q hq).2.2.2.2) prep hit pe le hf⟩

end Persist

end PlasmaLean.Circular.Construction.Flow
