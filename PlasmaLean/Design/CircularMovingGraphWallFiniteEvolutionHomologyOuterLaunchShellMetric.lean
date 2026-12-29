/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionHomologyOuterLaunchShellHodge

/-! # Smooth magnetic transport for a field frozen under angular relabelings -/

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

namespace Homology

open Hyperbolic Interior

namespace Outer

namespace LaunchTest

open Outer.Affine Outer.Slip

variable {D K W : Set Space} {B Z : Space → Space} {R : ℝ → Space ≃ₜ Space}
open scoped ShapeCoefficient

namespace Sweep
variable (a : Sweep D W R)
include a


theorem metric :
    ∃ M : ℝ → Op D, ContDiffAt ℝ 13 M 0 ∧ M 0 = ContinuousLinearMap.id ℝ _ ∧
      ∀ᶠ t in 𝓝 (0:ℝ), Acts D (gram R t) (M t) := by
  obtain ⟨A,d,e⟩ := a.family.coefficients matrixGram (fun j _ => gram_regular j)
  let M := fun t => Persist.multiplier D (A (t,0))
  have v : ContDiffAt ℝ 13 (fun t => A (t,0)) (0:ℝ) :=
    d.comp (f:=fun t => (t,0)) 0 (contDiffAt_id.prodMk contDiffAt_const)
  have s : ContDiffAt ℝ 13 M 0 := (Persist.multiplier D).contDiff.contDiffAt.comp _ v
  have l : Tendsto (fun t : ℝ => (t,(0:ℝ))) (𝓝 0) (𝓝 (0:Plane)) :=
    tendsto_id.prodMk_nhds tendsto_const_nhds
  have h : ∀ᶠ t in 𝓝 (0:ℝ), Acts D (gram R t) (M t) := by
    filter_upwards [l.eventually e] with t ht z
    filter_upwards [multiplier_apply (A (t,0)) z] with x hx
    rw [hx,ht x]
    rfl
  refine ⟨M,s,?_,h⟩
  ext1 z
  apply Lp.ext
  filter_upwards [h.self_of_nhds z] with x hx
  rw [hx,gram_zero a.initial]
  rfl

variable (b : Side D B) (j : NoThrough D K B)
include b j

/-- The magnetic field may be only C¹ up to the boundary. Its flux
pullback along the symmetry action nevertheless has thirteen strong
parameter derivatives in the energy norm. -/
theorem transported : ContDiffAt ℝ 13 (a.pulled b) 0 := by
  obtain ⟨M,c,z,h⟩ := a.metric
  apply period_criterion (d:=∫ x in D, ⟪B x,B x⟫) c z
  filter_upwards [h] with t ht r
  rw [pulled,pulled,ht.toLp_pair,← a.periods b j r t]
  exact setIntegral_congr_fun b.md (fun x _ => gram_eq R t x _ _)

end Sweep

end LaunchTest

end Outer

end Homology

end Evolution

end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
