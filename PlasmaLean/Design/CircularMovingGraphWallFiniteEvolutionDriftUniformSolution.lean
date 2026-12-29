/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionDriftUniformState
public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionInteriorDriftUniform

/-! # A uniform moving-interface family with material convergence to equilibrium -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist
open Metric

open PhaseData
open CoilControl CoilControl.SmoothBoundary
open Fields.QSRank
open scoped RealInnerProductSpace
namespace GraphMetric

open CurvedFace Frequency
open scoped ContDiff

namespace WallPath
namespace Nonlinear

namespace Evolution

open Material WallVacuum

variable {i o : CurvedFace} {Ψ : Space ≃ₜ Space}
    {U J D K W : Set Space} {l μ p q b C : ℝ} {j : Jet K 0}
    {A M G F : Map3} {H : Space → Space}
    {v : TraceVacuum l j A M G F} (u : WallData v H μ p q b i o U J D W Ψ C)
variable {ρ σ γ t s : ℝ} {I : Set ℝ} {Y : Space → Space}

namespace Drift

open Hyperbolic Interior

variable {φ : Space → ℝ} {T L τ : ℝ}
  {Z : Space → ℝ → Profile MHD.Index} {P : Space → ℝ → Space ≃ₜ Space}

theorem EquilibriumLimit.mono {B : Space → Space} (e : EquilibriumLimit φ B Z T)
    (w : τ ≤ T) : EquilibriumLimit φ B Z τ := by
  intro ε p
  obtain ⟨δ,q,b⟩ := e ε p
  exact ⟨δ,q,fun c hc i u hu t ht => b c hc i u hu t (Icc_subset_Icc (neg_le_neg w) w ht)⟩

include u

theorem MovingFamily.rest (d : Cut φ (core v.R v.z) (core v.S v.w))
    (h : MovingFamily v H W μ p q ρ σ γ φ L τ Z P) (pL : 0 < L)
    (e : EquilibriumLimit φ v.G Z τ) (ε : ℝ) (pε : 0 < ε) :
    ∃ δ > (0:ℝ), ∀ c ∈ closedBall (0:Space) δ, c ∈ closedBall (0:Space) L ∧
      RestBound (core v.R v.z) v.G (P c) (Icc 0 τ) ε := by
  obtain ⟨r,pr,b⟩ := d.velocity_window h.positive (middle_side u) pε
  obtain ⟨s,ps,f⟩ := e r pr
  refine ⟨min L (min r (s/2)),lt_min pL (lt_min pr (half_pos ps)),?_⟩
  intro c hc
  rw [Metric.mem_closedBall,dist_zero_right] at hc
  obtain ⟨a,k,w⟩ := (show ‖c‖ ≤ L ∧ ‖c‖ ≤ r ∧ ‖c‖ ≤ s/2 by simpa only [le_min_iff] using hc)
  have m : c ∈ closedBall (0:Space) L := by rwa [Metric.mem_closedBall,dist_zero_right]
  refine ⟨m,b (h.run _ m) ?_ k⟩
  intro t ht x hx i
  have q : t ∈ Icc (-τ) τ := ⟨(neg_nonpos.mpr h.positive.le).trans ht.1,ht.2⟩
  exact (f c (w.trans_lt (half_lt_self ps)) i [] (by simp) t q x hx).le

/-- All translation directions share the same time interval for bounded
speeds. As the launch speed tends to zero, velocity, displacement,
density and magnetic field converge uniformly at all material labels
and all times. The shell layer also has spatial convergence through
order four in Eulerian coordinates. -/
theorem uniform_solution (pm : 0 < μ) (pq : 0 < q) (pr : 0 < ρ) (ps : 0 < σ) (pg : 1 < γ)
    {φ : Space → ℝ} (d : Cut φ (core v.R v.z) (core v.S v.w)) (L : ℝ) (pL : 0 < L) :
    ∃ τ Z P, MovingFamily v H W μ p q ρ σ γ φ L τ Z P ∧ EquilibriumLimit φ v.G Z τ ∧
      ∀ ε > (0:ℝ), ∃ δ > (0:ℝ), ∀ c ∈ closedBall (0:Space) δ, c ∈ closedBall (0:Space) L ∧
        RestBound (core v.R v.z) v.G (P c) (Icc 0 τ) ε := by
  have gas : MHD.Gas μ q σ γ := ⟨pm,pq,ps,pg⟩
  obtain ⟨T,o,M,m,Z,h,e⟩ := uniform_layer L pL gas d.smooth d.compact
    (v.dom.oo.sdiff isClosed_closure) (shell_side u) d.shell_band
  obtain ⟨τ,w,P,a⟩ := uniform_join u pr ps pg d o m h
  have b := e.mono (w.2.trans (half_lt_self o).le)
  exact ⟨τ,Z,P,a,b,MovingFamily.rest u d a pL b⟩

end Drift

end Evolution
end Nonlinear
end WallPath
end GraphMetric
end Persist
end PlasmaLean.Circular.Construction.Flow
