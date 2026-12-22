/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingCenterCurve
public import PlasmaLean.Design.CircularMovingCenterFormula

/-! # Uniform analytic continuation of the reversed central label -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist
open Metric PhaseData Stress

variable {p : Poly} {F : Flow p (2*π)} {R z : ℝ → ℝ → ℝ} {ι : ℝ}
  {V : Set Space} {B : Space → Space} {σ c τ β x : ℝ}
  {f : ℝ → ℝ} {r : ℝ} {H : ℝ ≃o ℝ} {d : SectionWitness F R z ι}

open CoilControl

open RotationSeries

open PlasmaLean.Circular.Construction.Flow.Cauchy





theorem center_control (d : SectionWitness F R z ι) {s : ℝ} (ps : 0 < s) :
    ∃ b M : ℝ, 0 < b ∧ 0 < M ∧
    ∀ {V : Set Space} {B : Space → Space} {σ τ β x r : ℝ} {f : ℝ → ℝ} {H : ℝ ≃o ℝ}
      {G : Map3} {t r₀ : ℝ} (a : WindingTrace (torusMap R z) G t x r₀ β),
    InverseControl a.A s → (∀ u, d.Z u ∈ F.LaunchDomain) →
    IrrationalTorus p R z ι → AnalyticOnNhd ℝ (torusMap R z) univ → 0 < r₀ →
    VacuumField V B → range (torusMap R z) ⊆ V → (∀ q, B (torusMap R z q) = a.X q) →
    Irrational (offset d x / (2*π)) → MovingBranch d V B f H r σ τ x β →
    0 < r → band f r ⊆ strip d →
    ∃ X : ℂ → Angles, (∀ u : ℝ, X u = center H (f ∘ H) u) ∧
        (∀ z, X (z+2*π) = X z + ((2*π,0):Angles)) ∧
        ∀ z : ℂ, |z.im| < b → AnalyticAt ℂ X z ∧ ‖deriv X z‖ ≤ M := by
  obtain ⟨_,_,_,_,j,α,ins,_,chart,an⟩ := phased d
  have deg (t) : j.X (t+2*π) = j.X t + ((2*π,0):Plane) := by
    simp [InvariantGraph.X,j.degree,j.periodic t,Prod.mk_add_mk]
  obtain ⟨b,M,pb,pm,go⟩ := curve_control an deg ps
  refine ⟨b,M,pb,pm,?_⟩
  intro V B σ τ β x r f H G t r₀ a inv inside h ak pr vac cov val irr br rad sub
  obtain ⟨g,ag,right,left⟩ := labels a
  obtain ⟨θ,c,eq⟩ := center_formula d inside h ak a pr vac cov val ag right left irr br
    rad sub an.continuous ins chart
  have per := (reverse_label a ag right left α).2.1
  have ee (u : ℝ) : -g (-(u+2*π)+θ,0)-α = -g (-u+θ,0)-α+2*π := by
    convert per (u-θ) using 1 <;> ring_nf
  obtain ⟨X,re,px,bd⟩ := go (c := c) inv right ee
  exact ⟨X,fun u => (re u).trans (congrArg embedPoint (eq u).symm),px,bd⟩

end Persist
end PlasmaLean.Circular.Construction.Flow
