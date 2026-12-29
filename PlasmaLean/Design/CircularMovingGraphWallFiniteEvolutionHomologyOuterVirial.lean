/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionHomologyOuterLower

/-! # Radial virtual work of the two comparison plasmas -/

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

variable {R : ℝ → Space ≃ₜ Space} {D E W : Set Space}
    {s t r δ L M μ p q γ : ℝ} {V X B : Space → Space} {x : Space}


namespace Ray

variable (a : Ray E W R V δ M)
include a

theorem radial_work (hs : s ∈ Ioo (-δ) δ) (o : IsOpen E) (d : D ⊆ E)
    (b : MeasurableSet D) (B : Space → Space) (μ p : ℝ) :
    (∫ y in R s '' D, spatialWork B R μ p 0 (4/3) s (spatialVelocity R s) y) =
      (1+s)⁻¹ ^ 2 * ∫ x in D, first id B (μ*p) x := by
  have j : Oriented R s D := fun x _ => by
    rw [Material.J,Material.F,(a.charts s hs).jac]
    exact (a.charts s hs).pos x
  have l := piola_spatial b a.regular j B μ p 0 (4/3)
    (fun x _ => a.smooth.differentiable (by norm_num) x)
  rw [spatialVelocity,a.rate hs,← l,← integral_const_mul]
  apply setIntegral_congr_fun b
  intro x hx
  have f : ⇑(R s) =ᶠ[𝓝 x] fun y => (1+s) • y + 0 := by
    filter_upwards [o.mem_nhds (d hx)] with y hy
    exact (a.applied hs (subset_closure hy)).trans (add_zero _).symm
  have v : V =ᶠ[𝓝 x] id := by
    filter_upwards [o.mem_nhds (d hx)] with y hy
    exact a.identity (subset_closure hy)
  rw [piolaWork,mul_zero,zero_mul,add_zero,v.fderiv_eq,Jump.pressure (a.scale _ hs) f]
  rw [Jump.defect,pressure_scale (a.scale _ hs),sub_self,mul_zero,mul_zero,zero_mul,sub_zero]

end Ray

end Outer

end Homology

end Evolution

end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
