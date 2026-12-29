/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionInteriorDriftJetControl

/-! # A single modulus for moving-interface solutions on a fixed device -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist.GraphMetric
open Metric PhaseData CoilControl CoilControl.SmoothBoundary
open Fields.QSRank
open scoped RealInnerProductSpace ContDiff
open CurvedFace Frequency
namespace WallPath.Nonlinear

namespace Evolution

open Material WallVacuum

namespace Drift

open Hyperbolic Interior
variable {i o : CurvedFace} {Ψ : Space ≃ₜ Space}
    {U J D K W : Set Space} {l μ p q b C : ℝ} {j : Jet K 0}
    {A M G F : Map3} {H : Space → Space}
    {v : TraceVacuum l j A M G F} (u : WallData v H μ p q b i o U J D W Ψ C)
variable {ρ σ γ t s : ℝ} {I : Set ℝ} {Y : Space → Space}


variable {φ : Space → ℝ} {T L τ ε : ℝ} {c : Space}
  {Z : Space → ℝ → Profile MHD.Index} {P : Space → ℝ → Space ≃ₜ Space}

include u

/-- A single speed tolerance suffices for uniform control of the path
and the Eulerian derivatives of both physical plasma fields. -/
theorem MovingFamily.paired_limit (d : Cut φ (core v.R v.z) (core v.S v.w))
    (h : MovingFamily v H W μ p q ρ σ γ φ L τ Z P) (pL : 0 < L)
    (e : EquilibriumLimit φ v.G Z τ) (ε : ℝ) (pε : 0 < ε) :
    ∃ δ > (0:ℝ), ∀ c ∈ closedBall (0:Space) δ, c ∈ closedBall (0:Space) L ∧
      Paired (core v.R v.z) v.G (P c) (Icc 0 τ) ε := by
  obtain ⟨η,pη,j⟩ := background_modulus d (v.dom.oo.sdiff isClosed_closure)
    (shell_side u) d.shell_band (half_pos pε)
  obtain ⟨b,pb,r⟩ := h.rest u d pL e ε pε
  obtain ⟨a,pa,l⟩ := h.rest u d pL e η pη
  obtain ⟨y,py,z⟩ := e _ (half_pos pε)
  let δ := min b (min a (min (y/2) (ε/2)))
  have pδ : 0 < δ := by unfold δ; positivity
  refine ⟨δ,pδ,?_⟩
  intro c hc
  obtain ⟨m,n⟩ := r c (closedBall_subset_closedBall (min_le_left _ _) hc)
  have q : δ ≤ min a (min (y/2) (ε/2)) := min_le_right _ _
  have g := (l c (closedBall_subset_closedBall (q.trans (min_le_left _ _)) hc)).2
  have f := (mem_closedBall_zero_iff.mp hc).trans (q.trans (min_le_right _ _))
  have y' := (f.trans (min_le_left _ _)).trans_lt (half_lt_self py)
  have e' := (f.trans (min_le_right _ _)).trans_lt (half_lt_self pε)
  refine ⟨m,h.paired d m e' n (z c y') ?_⟩
  intro i w hw t ht x hx
  have t' := (h.run c m).slice t ht
  have k := testing_sub _ (t'.image_transition (mem_image_of_mem _ hx))
  have x' : x ∈ band φ (1/8) (7/8) :=
    ⟨by linarith only [hx.1],by linarith only [hx.2]⟩
  exact j i w hw t _ (in_buffer k) _ (in_buffer x') (g.displacement t ht x)

/-- Simultaneous control at fixed densities and on the original
device. Every velocity in the prescribed ball has the same positive
lifetime. Shrinking the speed gives uniform convergence through four
spatial derivatives at paired points of the moving plasma. -/
theorem uniform_device (pm : 0 < μ) (pq : 0 < q) (pr : 0 < ρ) (ps : 0 < σ) (pg : 1 < γ)
    (L : ℝ) (pL : 0 < L) :
    ∃ φ τ Z P, Cut φ (core v.R v.z) (core v.S v.w) ∧
      MovingFamily v H W μ p q ρ σ γ φ L τ Z P ∧ EquilibriumLimit φ v.G Z τ ∧
      ∀ ε > (0:ℝ), ∃ δ > (0:ℝ), ∀ c ∈ closedBall (0:Space) δ, c ∈ closedBall (0:Space) L ∧
        Paired (core v.R v.z) v.G (P c) (Icc 0 τ) ε := by
  obtain ⟨φ,d⟩ := exists_cut v.dom.ci v.dom.oo v.nested
  obtain ⟨τ,Z,P,h,e,_⟩ := uniform_solution u pm pq pr ps pg d L pL
  exact ⟨φ,τ,Z,P,d,h,e,h.paired_limit u d pL e⟩

end Drift

end Evolution

end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
