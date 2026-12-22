/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingFlowMatch

/-! # Uniform short-time charts for physical fields -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist
open Metric PlasmaLean.Circular.Construction.Flow.Cauchy




open Travel

def ShortFlow (V : Space → Space) (p : Input) (r M : ℝ) :=
  ∃ G : Point × ℂ → Point, AnalyticOnNhd ℂ G (ball (emb p,0) r) ∧
    (∀ z ∈ ball (emb p,0) r, ‖G z - emb p‖ ≤ M) ∧
    ∀ {a b : ℝ}, |b-a| < r → ∀ {y : ℝ → Plane},
      (∀ t ∈ uIcc a b, (t,y t) ∈ ball p r) →
      (∀ t ∈ uIcc a b, HasDerivAt y (speedOf V t (y t)) t) →
      G (emb (a,y a),↑(b-a)) = emb (b,y b)

theorem short_flow {K : Set Input} {W : Space → Space} {S : Set Space} {δ : ℝ}
    (cp : IsCompact K) (pd : 0 < δ) (w : VacuumField (thickening δ S) W)
    (inc : MapsTo point K (thickening (δ/2) S))
    (pos : ∀ p ∈ K, 0 < angular p.1 (W (point p))) :
    ∃ r M ε : ℝ, 0 < r ∧ 0 < M ∧ 0 < ε ∧ ∀ V, VacuumField (thickening δ S) V →
      (∀ y ∈ thickening δ S, ‖V y - W y‖ ≤ ε) → ∀ p ∈ K, ShortFlow V p r M := by
  obtain ⟨r,M,ε,pr,_,pe,out⟩ := common_flow cp pd w inc pos
  refine ⟨stepRadius r M,2*stepBound r M,ε,stepRadius_pos pr M,by unfold stepBound; positivity,
    pe,?_⟩
  intro V v bd p hp
  obtain ⟨F,af,bf,eq⟩ := out V v bd p hp
  obtain ⟨an,sol⟩ := step_control pr af bf
  exact ⟨step F (emb p),an,fun z hz => (sol z hz).1,
    fun {_ _} ti {_} near dy => step_match pr af bf eq ti near dy⟩

end Persist
end PlasmaLean.Circular.Construction.Flow
