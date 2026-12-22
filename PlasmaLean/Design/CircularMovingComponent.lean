/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingBundle
public import PlasmaLean.Design.CircularMovingSweepPeriodMetric

/-! # The angular components of the field one-form on the complex sweep -/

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


variable {W : Set ℝ} {U S : Set Angles} {Y : ℝ → ℂ → Angles}
  {γ b D δ : ℝ}

def angularComponent (F : Label) (v : Plane) : Label := fun p => fderiv ℝ F p v

theorem component_regular {K G : Map3} (h : MarkedSeed K G x β) (v : Plane) :
    AnalyticOnNhd ℝ (angularComponent h.F v) univ ∧
    (∀ u t, angularComponent h.F v (u+2*π,t) = angularComponent h.F v (u,t)) ∧
    (∀ u t, angularComponent h.F v (u,t+2*π) = angularComponent h.F v (u,t)) := by
  have eq (a : Plane) (c : ℝ) (e : ∀ p, h.F (p+a) = h.F p+c) (z : Plane) :
      angularComponent h.F v (z+a) = angularComponent h.F v z := by
    unfold angularComponent
    rw [← fderiv_comp_add_right,funext e,fderiv_add_const]
  refine ⟨fun z hz => ((h.af z hz).fderiv.contDiffAt.clm_apply contDiffAt_const).analyticAt,?_,?_⟩
  · intro u t
    simpa using eq (2*π,0) (2*π*β) (by rintro ⟨l,j⟩; simp [h.fx]) (u,t)
  intro u t
  simpa using eq (0,2*π) (2*π*h.c) (by rintro ⟨l,j⟩; simp [h.fu]) (u,t)

theorem extend_component {K G : ℝ → Map3} {J : ℝ → Label} {L : ℝ → Angular}
    (v : Plane) (seed : ∀ y ∈ W, ∃ h : MarkedSeed (K y) (G y) y β, J y = h.F)
    (lip : SweepLip W S L) (ak : ∀ y ∈ W, AnalyticOnNhd ℂ (L y) S)
    (eq : ∀ y ∈ W, ∀ p ∈ box, L y (embedPoint p) = (fderiv ℝ (J y) p v : ℂ))
    {s : ℝ} (ps : 0 < s) (inc : ∀ p ∈ box, ball (embedPoint p) s ⊆ S) :
    let P := fun y => complexify (angularComponent (J y) v)
    SweepLip W (Newton.strip s) P ∧
      ∀ y ∈ W, (∀ p, P y (embedPoint p) = (fderiv ℝ (J y) p v : ℂ)) ∧
        (∀ a t, P y (a+2*π,t) = P y (a,t) ∧ P y (a,t+2*π) = P y (a,t)) ∧
        AnalyticOnNhd ℂ (P y) (Newton.strip s) := by
  apply lip.extend (h := fun y => angularComponent (J y) v) ps inc ak _ _ _ eq
  all_goals
    intro y hy
    obtain ⟨a,e⟩ := seed y hy
    rw [e]
    have good := component_regular a v
    first | exact good.1 | exact good.2.1 | exact good.2.2

end Persist
end PlasmaLean.Circular.Construction.Flow
