/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionHomologyOuterLaunchKernel

/-! # Joint chart regularity in the uniform coefficient norm -/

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

variable {D W : Set Space} {B V X Y Z : Space → Space} {x : Space} {R Q : ℝ → Space ≃ₜ Space}
    {s t μ p q γ : ℝ} {L K : Matrix}
open scoped ShapeCoefficient


open scoped UniformOperator BoundedContinuousFunction

/-- The two parameters will be a material displacement and a tangential
relabeling. The gap and the admissible tests are independent of both. -/
structure ChartFamily (W : Set Space) (P : Plane → Space ≃ₜ Space) : Prop where
  compact : IsCompact (closure W)
  initial : P 0 = Homeomorph.refl _
  reg : ContDiff ℝ 14 (fun z : Plane × Space => P z.1 z.2)
  chart : ∀ p, ∃ V, Chart W V (P p)

variable {P : Plane → Space ≃ₜ Space}
namespace ChartFamily
variable (h : ChartFamily W P)
include h

theorem regular (p : Plane) :
    Regular (fun _ => P p) := by
  obtain ⟨_,c⟩ := h.chart p
  exact c.smooth.comp contDiff_snd

theorem smooth (p : Plane) (x : Space) :
    ContDiffAt ℝ 13 (fun z : Plane × Space => fderiv ℝ (P z.1) z.2) (p,x) := by
  have s : ContDiffAt ℝ 14 (Function.uncurry (fun z : Plane × Space => ⇑(P z.1)))
      ((p,x),x) := (h.reg.comp (contDiff_fst.fst.prodMk contDiff_snd)).contDiffAt
  exact s.fderiv contDiffAt_snd (by norm_num)

theorem supported (p : Plane) (x : Space) (hx : x ∉ closure W) :
    fderiv ℝ (P p) x = ContinuousLinearMap.id ℝ Space := by
  obtain ⟨_,c⟩ := h.chart p
  have g : ⇑(P p) =ᶠ[𝓝 x] id := by
    filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hx] with y hy
    exact c.fixed (fun k => hy (subset_closure k))
  rw [g.fderiv_eq, fderiv_id]

theorem coefficients {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : Matrix → E)
    (s : ∀ {A : Matrix}, A.det ≠ 0 → A.IsInvertible → ContDiffAt ℝ 13 F A) :
    ∃ A : Plane → (Space →ᵇ E), ContDiffAt ℝ 13 A 0 ∧
      ∀ᶠ p in 𝓝 (0:Plane), ∀ x, A p x = F (fderiv ℝ (P p) x) := by
  apply smooth_sup 12 (fun p x => F (fderiv ℝ (P p) x)) h.compact
    (a:=F (ContinuousLinearMap.id ℝ Space))
  · exact fun p x hx => congrArg F (h.supported p x hx)
  filter_upwards with p x
  obtain ⟨_,c⟩ := h.chart p
  have j := Gap.positive (R:=fun _ => P p) (t:=0) c x
  exact (s j.ne' (invertible j)).comp (f:=fun z : Plane × Space => fderiv ℝ (P z.1) z.2) (p,x) (h.smooth p x)

end ChartFamily

end LaunchTest

end Outer

end Homology

end Evolution

end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
