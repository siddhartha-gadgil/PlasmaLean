/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularPersistEmbedding

/-! # Analytic inverse on the image and preservation of a positive area form -/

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


variable {B : Space → Space} {S : Set Plane} {σ c : ℝ}

def Preserves (S : Set Plane) (T : Plane → Plane) (ρ : Plane → ℝ) :=
  Function.Periodic ρ ((2*π,0) : Plane) ∧ InjOn T S ∧ IsOpen (T '' S) ∧
  AnalyticOnNhd ℝ (Function.invFunOn T S) (T '' S) ∧
  (∀ x ∈ S ∪ T '' S, RegularArea ρ x) ∧
  ∀ x ∈ S, ρ (T x) * (fderiv ℝ T x).det = ρ x ∧ 0 < (fderiv ℝ T x).det

theorem preserves (vac : VacuumField V B) (op : IsOpen S)
    (ok : ∀ q ∈ S, Travels V B (2*π) (d.chart.C q) ∧ Twists d (back B (2*π)) σ c q) :
    Preserves S (lifted d (back B (2*π))) (area d B) := by
  have inj := inject_lift d vac ok
  have law := area_law d vac op ok
  refine ⟨area_periodic d B,inj,open_lift d vac op ok,?_,?_,fun x hx => (law x hx).2.2⟩
  · rintro _ ⟨x,hx,rfl⟩
    obtain ⟨g,a,h,k⟩ := inverse_chart (ok x hx).2.2.2.1 (law x hx).2.2.2.ne'
    have m := op.mem_nhds hx
    rw [← h.self_of_nhds] at m
    apply a.congr
    filter_upwards [k,a.continuousAt.tendsto.eventually m] with y e my
    exact (inj.leftInvOn_invFunOn my).symm.trans (congrArg _ e)
  · rintro x (hx|⟨y,hy,rfl⟩)
    · exact (law x hx).1
    · exact (law y hy).2.1

end Persist

end PlasmaLean.Circular.Construction.Flow
