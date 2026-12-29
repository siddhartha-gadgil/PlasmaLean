/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelEinsteinAnchorChart

/-! # Recovering a separated exterior trace on the physical torus -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
namespace Anchor

open Set Filter Topology Fields MeasureTheory Real Metric
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl PlasmaLean.Circular.CoilControl.Newton
open scoped RealInnerProductSpace Interval

variable {K B J Y : Map3} {ψ : Label} {t m M x y β b r E : ℝ}

theorem Chart.trace (h : Chart K B J Y ψ) (seed : MarkedSeed K B x β)
    (g : TiltGraph ((induced J Y).H t) ((induced J Y).V t) (1/2) 2 y 0)
    (wind : (induced J Y).Winding t y r 0 g)
    (af : AnalyticOnNhd ℝ g.F univ) (aa : AnalyticOnNhd ℝ g.A univ)
    (jac : ∀ z, fderiv ℝ (g.A ∘ relabel ψ) z (1,0) ∈ Icc (1/2) 2) :
    ∃ tr : WindingTrace K B t y r 0, tr.F = g.F ∘ relabel ψ ∧ tr.A = g.A ∘ relabel ψ := by
  let F := g.F ∘ relabel ψ
  let A := g.A ∘ relabel ψ
  have aF : AnalyticOnNhd ℝ F univ := fun z _ => (af _ trivial).comp (h.rel z)
  have aA : AnalyticOnNhd ℝ A univ := fun z _ => (aa _ trivial).comp (h.rel z)
  have fx (v w) : F (v+2*π,w) = F (v,w) := by simp [F,relabel,h.ax,g.fa]
  have fu (v w) : F (v,w+2*π) = F (v,w) + 2*π*g.c := by simp [F,relabel,h.au,g.fu]
  obtain ⟨px,pu⟩ := surfaceGrad_periodic seed.kx seed.ku fx fu
  refine ⟨⟨F,A,surfaceGrad K F,g.c,aF,aA,gradient_analytic seed.ak aF seed.imm,
    fun v w => by simp [fx],fu,fun v w => by simp [A,relabel,h.ax,g.pa],
    fun v w => by simp [A,relabel,h.au,g.pu],jac,px,pu,fun z =>
      (surfaceGrad_spec (seed.imm z)).2,?_,?_⟩,rfl,rfl⟩
  · intro z
    unfold F
    rw [h.gradient seed.imm af,← induced_energy (B := Y) g.F (h.imm _),← h.field]
    simpa [MetricData.level,induced,real_inner_self_eq_norm_sq,TiltGraph.mom] using
      (wind (relabel ψ z)).1
  intro z
  let v := components (induced J Y) g.F (relabel ψ z)
  obtain ⟨⟨u,w⟩,e⟩ := h.onto z v
  have wv : w = v.2 := (h.clock z (u,w)).symm.trans (congrArg Prod.snd e)
  refine ⟨u,w,?_,?_,?_⟩
  · rw [wv]
    exact (wind (relabel ψ z)).2.1
  · unfold F
    rw [h.gradient seed.imm af,h.derivative,e]
    exact induced_gradient J Y g.F _
  unfold A
  rw [fderiv_comp z (aa _ trivial).differentiableAt (h.rel z).differentiableAt,
    ContinuousLinearMap.comp_apply,e,wv]
  exact (wind (relabel ψ z)).2.2

theorem Chart.separated (h : Chart K B J Y ψ) (seed : MarkedSeed K B x β)
    (S : MetricSheet t m M b) (eq : S.g = induced J Y)
    (ok : Margin ψ x y E) (solution : Lifted S.absolute y 0 E) :
    ∃ tr : WindingTrace K B t y S.r 0, ∃ c : ℝ, 0 < c ∧
      ∀ z (l : ℝ), c ≤ ‖tr.X z - l • B z‖ := by
  obtain ⟨g,ins,af,aa,corr⟩ := solution
  have safe : ∀ z, (z,g.mom z) ∈ S.g.safe t S.r := by rw [← S.safe]; exact ins
  have pos : ∀ z, 0 < S.g.c z := by rw [eq]; exact (induced_pos (B := Y) h.imm).1
  obtain ⟨jac,ne⟩ := ok.transfer aa corr
  have wind := MetricData.winding pos S.pos g safe
  have ex : ∃ G : TiltGraph (S.g.H t) (S.g.V t) (1/2) 2 y 0,
      S.g.Winding t y S.r 0 G ∧ AnalyticOnNhd ℝ G.F univ ∧ AnalyticOnNhd ℝ G.A univ ∧
      (∀ z, fderiv ℝ (G.A ∘ relabel ψ) z (1,0) ∈ Icc (1/2) 2) ∧
      ∀ z, fderiv ℝ (G.A ∘ relabel ψ) z (x,1) ≠ y := ⟨g,wind,af,aa,jac,ne⟩
  rw [eq] at ex
  obtain ⟨G,w,F,A,j,n⟩ := ex
  obtain ⟨tr,_,lab⟩ := h.trace seed G w F A j
  exact ⟨tr,moving_angle seed tr S.pos (by rw [lab]; exact n)⟩


end Anchor
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
