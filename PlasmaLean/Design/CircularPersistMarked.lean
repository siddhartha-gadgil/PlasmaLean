/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularPersistBound
public import PlasmaLean.Design.CircularPersistProfile
public import PlasmaLean.Design.CircularPersistCompose

/-! # Exact rotation of the analytic lifted graph with the seed marking -/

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

def Marked (d : SectionWitness F R z ι) (f : ℝ → ℝ) (W : Space → Space) (x : ℝ) :=
  ∃ L : ℝ ≃o ℝ, AnalyticOnNhd ℝ (fun u => L u) univ ∧
    AnalyticOnNhd ℝ (fun u => L.symm u) univ ∧ (∀ u, L (u+2*π) = L u + 2*π) ∧
    (∀ u, deriv (fun y => L y) u ∈ Icc (1/4:ℝ) 3) ∧
    ∀ u, lifted d (back W (2*π)) (L u,f (L u)) =
      (L (u+offset d x),f (L (u+offset d x)))

theorem marked (d : SectionWitness F R z ι) (inside : ∀ u, d.Z u ∈ F.LaunchDomain)
    (h : IrrationalTorus p R z ι) (ak : AnalyticOnNhd ℝ (torusMap R z) univ)
    (a : WindingTrace (torusMap R z) B t x r b) (pr : 0 < r)
    (vac : VacuumField V W) (cov : range (torusMap R z) ⊆ V)
    (val : ∀ q, W (torusMap R z q) = a.X q)
    {f : ℝ → ℝ} {ρ σ c : ℝ} (rad : 0 < ρ) (pf : Function.Periodic f (2*π))
    (eq : range (fun u => d.chart.C (u,f u)) = range d.Z) (ins : band f ρ ⊆ strip d)
    (tw : ∀ q ∈ band f ρ, Twists d (back W (2*π)) σ c q)
    (close : |x-ι| < 1/4) : Marked d f W x := by
  obtain ⟨τ,s,m,E,j,α,st,step,chart,an⟩ := phased d
  obtain ⟨l,al,dl,bd,rot⟩ := reversed_step d inside h ak a pr vac cov val α
  obtain ⟨L,el,al',ai,deg,b⟩ := compose_angle j an al dl bd
  let T := lifted d (back W (2*π))
  let Y := fun u => j.X (l u)
  have fst (u) : (Y u).1 = L u := (el u).symm
  have graph := (profile d rad pf eq ins).2
  have cy (u) : d.chart.C (Y u) = d.Z (l u + α) := chart _
  have gy (u) : Y u = (L u,f (L u)) :=
    Prod.ext (fst u) ((graph _ (st _) ⟨_,(cy u).symm⟩).trans (congrArg f (fst u)))
  have ty (u) := tw (Y u) (by simp [gy,band,rad])
  have ec (u) : d.chart.C (T (Y u)) = d.chart.C (Y (u+offset d x)) := by
    rw [show d.chart.C (T (Y u)) = back W (2*π) (d.chart.C (Y u)) from (ty u).2.1.2.1,
      cy,cy,rot]
  have cont : Continuous (fun u => (T (Y u)).1) := by
    apply continuous_iff_continuousAt.mpr
    intro u
    have cu : ContinuousAt Y u := (an _ trivial).continuousAt.comp (al _ trivial).continuousAt
    exact ((ty u).2.2.1.continuousAt.comp (f := Y) cu).fst
  have exact_angle : ∀ u, (T (Y u)).1 = L (u+offset d x) := by
    apply lift_agrees L.continuous cont deg
    · intro u
      obtain ⟨k,hk⟩ := chart_deck d (ty u).2.1.1 (st _) (ec u)
      exact ⟨k,by unfold T; rw [hk,el]; simp [InvariantGraph.X]⟩
    · intro u
      rw [el]
      exact lift_bound d close j step (ty u).2.1.2.2
  refine ⟨L,al',ai,deg,b,?_⟩
  intro u
  rw [← gy u]
  have im : d.chart.C (T (Y u)) ∈ range d.Z := ⟨_,((ec u).trans (cy _)).symm⟩
  exact Prod.ext (exact_angle u) ((graph _ (ty u).2.1.1 im).trans (congrArg f (exact_angle u)))

end Persist

end PlasmaLean.Circular.Construction.Flow
