/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionInteriorLocality

/-! # A compact compressive solution supported in any chosen patch -/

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
namespace Interior

variable {Ω D K : Set Space} {P : ℝ → Space ≃ₜ Space} {I : Set ℝ}
    {μ p ρ γ t : ℝ} {B V : Space → Space} {x : Space}

theorem local_motion (gas : MHD.Gas μ p ρ γ) (s : Side D B)
    (o : IsOpen Ω) (i : Ω ⊆ D) (h : x ∈ Ω) {ε : ℝ} (pε : 0 < ε) :
    ∃ T > (0:ℝ), ∃ P : ℝ → Space ≃ₜ Space, Cell Ω B P μ p ρ γ (Icc 0 T) ∧
      ContDiff ℝ ∞ (Material.velocity P 0) ∧ tsupport (Material.velocity P 0) ⊆ Ω ∧
      Material.velocity P 0 x ≠ 0 ∧ fieldDiv (Material.velocity P 0) x ≠ 0 ∧
      cost D μ ρ (Material.velocity P 0) < ε := by
  have g := side_restrict s o i
  obtain ⟨R,r,V,m,c,_,l,a,d,e,j,f,k⟩ := MHD.data gas o g h pε
  obtain ⟨T,t,P,b,y⟩ := MHD.realization gas o g r m l (Hyperbolic.solve j f k)
  have z : tsupport V ⊆ Ω :=
    l.trans ((ball_subset_ball (by linarith : R ≤ 5*R)).trans (ball_subset_closedBall.trans m))
  rw [MHD.cost_global z] at e
  refine ⟨T,t,P,b,?_⟩
  rw [y,MHD.cost_global (z.trans i)]
  exact ⟨c,z,a,d,e⟩

end Interior
end Evolution
end Nonlinear
end WallPath
end GraphMetric
end Persist
end PlasmaLean.Circular.Construction.Flow
