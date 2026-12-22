/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularWallMatched
public import PlasmaLean.Design.CircularWallGraphChart
public import PlasmaLean.Design.CircularWallPullbacks

/-! # Vacuum pairing for a variable height chart in straight angles -/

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

open Stress PhaseData
open scoped Classical

def CurvedFace.GraphPair (i : CurvedFace) (Y : Space → Space) (Ω : Set Space) :=
  ∃ d : ℝ, 0 < d ∧ ∀ b : Label, Height b d →
    let P := i.tube ∘ stretch b
    InjOn P (openCell 1) ∧ MapsTo P (cutBox 1) Ω ∧
    (∀ p ∈ cutBox 1, 0 < boxJac cartEquiv P p) ∧
    ∀ Q : BoxPoint → Space, Angles Q → (∀ p ∈ cutBox 1, ContDiffAt ℝ 1 Q p) →
      (∀ p ∈ cutBox 1, dist (Q p) (P p) ≤ d) →
      (∀ p ∈ cutBox 1, boxJac cartEquiv Q p ≠ 0) →
      ∀ (B : Space → Space) (J : Space → ℝ),
        ContinuousOn B (P '' cutBox 1) → ContinuousOn J (P '' cutBox 1) →
        PullbackPair P Q Y B J

theorem CurvedStack.graph_pair {R z S w : ℝ → ℝ → ℝ} {V : Set Space}
    {F G : Space → Space} {L μ p q H x b : ℝ}
    (s : CurvedStack R z S w V F G L μ p q H x b)
    (ak : AnalyticOnNhd ℝ (torusMap S w) univ) (pl : 0 < L) :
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
        i.GraphPair (L • W) U ∧
        ∃ a : WindingTrace i.toTestFace.map (G ∘ i.toTestFace.map) t x r b,
          ∀ y, W (i.toTestFace.map y) = a.X y := by
  obtain ⟨δ,W,pd,vac,per,trace,eq,t,r,pr,jump,i,hx,hy,hw,hl,ran,a,val⟩ := s.matched ak pl
  refine ⟨δ,W,pd,vac,per,trace,eq,t,r,pr,jump,i,hx,hy,hw,hl,ran,?_,a,val⟩
  have sub : range i.toTestFace.map ⊆ thickening δ (range (torusMap S w)) := by
    rw [ran]
    exact self_subset_thickening pd _
  obtain ⟨d,hd,go⟩ := i.graph_chart vac.isOpen sub
  refine ⟨d,hd,?_⟩
  intro f hf P
  obtain ⟨inj,nz,mp,jp,near⟩ := go f hf
  refine ⟨inj,mp,nz,?_⟩
  intro Q ang cq close nq B J cb cj
  exact pullbacks a i.ak L (fun y => congrArg (L • ·) (val y)) vac jp
    (near Q ang cq close) mp inj nz nq cb cj

end Persist

end PlasmaLean.Circular.Construction.Flow
