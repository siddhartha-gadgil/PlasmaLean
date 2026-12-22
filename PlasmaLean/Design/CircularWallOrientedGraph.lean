/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularWallOriented
public import PlasmaLean.Design.CircularWallGraphPair

/-! # Outward graph pairing on the actual exterior sheet -/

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

open PhaseData Stress
open scoped Classical

def OrientedStack (R z S w : ℝ → ℝ → ℝ) (F G : Space → Space) (L μ p q H x b : ℝ) :=
    let K := torusMap S w
    ∃ (δ : ℝ) (W : Space → Space), 0 < δ ∧
      let U := thickening δ (range K)
      VacuumField U (L • W) ∧
      (∀ φ, meridional K (L • W) φ = L*(2*π*b)) ∧
      (∃ t r : ℝ, 0 < r ∧ L^2*t = μ*(q-H) ∧
        ∃ tr : WindingTrace K (G ∘ K) t x r b, ∀ y, W (K y) = tr.X y) ∧
      Equilibrium (core S w ∪ U) μ
        ((core R z).piecewise (fun _ => p) ((core S w).piecewise (fun _ => q) (fun _ => H)))
        ((core R z).piecewise F ((core S w).piecewise (L • G) (L • W))) ∧
      ∃ t r : ℝ, 0 < r ∧ L^2*t = μ*(q-H) ∧
      ∃ i : CurvedFace, i.X = G ∧ i.Y = W ∧ i.ω = x ∧ i.lower = r ∧
        range i.toTestFace.map = range K ∧
        ((∀ a u, 0 < S a u) → ∀ a u, 0 < i.R a u) ∧
        i.Outward (core S w) ∧ i.GraphPair (L • W) U ∧
        ∃ a : WindingTrace i.toTestFace.map (G ∘ i.toTestFace.map) t x r b,
          ∀ y, W (i.toTestFace.map y) = a.X y

theorem CurvedStack.oriented_graph {R z S w : ℝ → ℝ → ℝ} {V : Set Space}
    {F G : Space → Space} {L μ p q H x b : ℝ}
    (s : CurvedStack R z S w V F G L μ p q H x b)
    (ak : AnalyticOnNhd ℝ (torusMap S w) univ) (pl : 0 < L) (ne : (core R z).Nonempty) :
    OrientedStack R z S w F G L μ p q H x b := by
  obtain ⟨δ,W,pd,vac,per,trace,eq,t,r,pr,jump,i,hx,hy,hw,hl,ran,rad,a,val⟩ := s.matched_radius ak pl
  obtain ⟨_,_,_,dom,_⟩ := s
  obtain ⟨j,hj,side⟩ := i.oriented dom.outer ran (ne.mono dom.nested) dom.co
  have mp : j.toTestFace = i.toTestFace := congrArg ClockFace.toTestFace hj
  refine ⟨δ,W,pd,vac,per,trace,eq,t,r,pr,jump,j,?_,?_,?_,?_,?_,?_,side,?_,?_⟩
  · exact (congrArg TestFace.X mp).trans hx
  · exact (congrArg TestFace.Y mp).trans hy
  · exact (congrArg TestFace.ω mp).trans hw
  · exact (congrArg ClockFace.lower hj).trans hl
  · rwa [mp]
  · rwa [mp]
  · have sub : range j.toTestFace.map ⊆ thickening δ (range (torusMap S w)) := by
      rw [mp,ran]
      exact self_subset_thickening pd _
    obtain ⟨d,hd,go⟩ := j.graph_chart vac.isOpen sub
    refine ⟨d,hd,?_⟩
    intro f hf P
    obtain ⟨inj,nz,mt,jp,near⟩ := go f hf
    refine ⟨inj,mt,nz,?_⟩
    intro Q ang cq close nq B J cb cj
    have shifted : ∃ u : WindingTrace j.toTestFace.map (G ∘ j.toTestFace.map) t x r b,
        ∀ y, W (j.toTestFace.map y) = u.X y := by rw [mp]; exact ⟨a,val⟩
    obtain ⟨u,vu⟩ := shifted
    exact pullbacks u j.ak L (fun y => congrArg (L • ·) (vu y)) vac jp
      (near Q ang cq close) mt inj nz nq cb cj
  · rw [mp]
    exact ⟨a,val⟩

end Persist

end PlasmaLean.Circular.Construction.Flow
