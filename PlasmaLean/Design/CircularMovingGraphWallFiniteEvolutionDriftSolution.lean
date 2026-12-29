/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionDriftJoin
public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionDriftMotion
public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionInteriorDriftMHD

/-! # Galilean motion of the inner plasma sheet at fixed reference densities -/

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


include u

/-- Any separating coordinate and any constant core velocity give
a genuine solution for a positive time. Its inner sheets at distinct
times have Hausdorff distance equal to speed times elapsed time by
`motion`. No input flow, solution of a free boundary PDE, or sign
condition on a normal derivative is required. -/
theorem solution (pm : 0 < μ) (pq : 0 < q) (pr : 0 < ρ) (ps : 0 < σ) (pg : 1 < γ)
    {φ : Space → ℝ} (d : Cut φ (core v.R v.z) (core v.S v.w)) (c : Space) :
    ∃ τ > (0:ℝ), ∃ P : ℝ → Space ≃ₜ Space,
      Solution v H W μ p q ρ σ γ (paths P) (Icc 0 τ) ∧
      (∀ x, Material.velocity P 0 x = Real.smoothTransition (3*φ x-1) • c) ∧
      ∀ t ∈ Icc 0 τ, Slice φ c P t := by
  have gas : Interior.MHD.Gas μ q σ γ := ⟨pm,pq,ps,pg⟩
  obtain ⟨T,o,n,X,L,h,_,z⟩ := layer c gas d.smooth d.compact
    (v.dom.oo.sdiff isClosed_closure) (shell_side u) d.shell_band
  obtain ⟨τ,w,P,a,e,r⟩ := from_layer u pr ps pg d o h
  exact ⟨τ,w,P,a,fun x => (e x).trans (joined_launch z x),r⟩

end Drift

end Evolution
end Nonlinear
end WallPath
end GraphMetric
end Persist
end PlasmaLean.Circular.Construction.Flow
