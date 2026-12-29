/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionInteriorDriftJetOpen

/-! # Moving interfaces with genuine spatial smoothness and stability -/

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

/-- A single actual solution family has a fixed lifetime and density,
velocity and magnetic fields of class C⁴ in each open moving plasma
cell. The modulus compares Eulerian derivatives evaluated at paired
labels, and simultaneously controls displacements and particle speeds. -/
theorem uniform_smooth_device (pm : 0 < μ) (pq : 0 < q) (pr : 0 < ρ) (ps : 0 < σ)
    (pg : 1 < γ) (L : ℝ) (pL : 0 < L) :
    ∃ φ τ Z P, Cut φ (core v.R v.z) (core v.S v.w) ∧
      MovingFamily v H W μ p q ρ σ γ φ L τ Z P ∧ EquilibriumLimit φ v.G Z τ ∧
      (∀ c ∈ closedBall (0:Space) L,
        OpenRegular (core v.R v.z) (core v.S v.w) v.F v.G (P c) (Icc 0 τ)) ∧
      ∀ ε > (0:ℝ), ∃ δ > (0:ℝ), ∀ c ∈ closedBall (0:Space) δ, c ∈ closedBall (0:Space) L ∧
        Paired (core v.R v.z) v.G (P c) (Icc 0 τ) ε := by
  obtain ⟨φ,d⟩ := exists_cut v.dom.ci v.dom.oo v.nested
  have gas : MHD.Gas μ q σ γ := ⟨pm,pq,ps,pg⟩
  obtain ⟨T,t,M,m,Z,h,e,r⟩ := uniform_layer_four L pL gas d.smooth d.compact
    (v.dom.oo.sdiff isClosed_closure) (shell_side u) d.shell_band
  obtain ⟨τ,w,P,a⟩ := uniform_join u pr ps pg d t m h
  have b := w.2.trans (half_lt_self t).le
  have p := e.mono b
  refine ⟨φ,τ,Z,P,d,a,p,?_,a.paired_limit u d pL p⟩
  intro c hc
  exact a.regular u d hc (fun s hs => r c s ⟨(neg_nonpos.mpr t.le).trans hs.1,hs.2.trans b⟩)

end Drift

end Evolution

end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
