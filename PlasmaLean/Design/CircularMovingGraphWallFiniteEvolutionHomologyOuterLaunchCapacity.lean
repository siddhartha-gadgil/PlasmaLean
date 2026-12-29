/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionHomologyOuterLaunchJet

/-! # Positive response of the outer pressure to transverse strain -/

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

variable {i o : CurvedFace} {Ψ : Space ≃ₜ Space}
    {U J D K W : Set Space} {l μ p q b C : ℝ} {j : Jet K 0}
    {A M G F : Map3} {H : Space → Space}
    {v : TraceVacuum l j A M G F} (u : WallData v H μ p q b i o U J D W Ψ C)
variable {ρ σ γ t s : ℝ} {I : Set ℝ} {Y : Space → Space}

variable {m : Paths} {R : ℝ → Space ≃ₜ Space} {δ L r N : ℝ}
    {V X Z : Space → Space} {Ω : Set Space} {x : Space}

variable {φ : Space → ℝ} {f : ℝ → ℝ × Space}
variable {d : ℝ × Space}


def leverage (Ψ : Space ≃ₜ Space) (o : CurvedFace) (B V : Space → Space) (p : ℝ)
    (y : Plane) :=
  movedArea Ψ o y * (‖B (movedPoint Ψ o y)‖^2 + p) * (trace Ψ o V y)^2

theorem trace_cont (a : RegularMove Ψ) (o : CurvedFace) (c : Continuous V) :
    Continuous (trace Ψ o V) :=
  (c.comp (a.point_smooth o).continuous).inner (a.normal_smooth o).continuous

include u

theorem field_smooth (y : Plane) :
    ContDiffAt ℝ 1 v.G (movedPoint Ψ o y) := by
  obtain ⟨E,j,k,g⟩ := (middle_side u).ext
  rw [u.last]
  have e := (Faces.last u).subset (mem_range_self y)
  have a := ((shell_face v.dom.oi v.dom.oo v.nested).subset e).1
  exact g.contDiffAt (j.mem_nhds (k a))

theorem leverage_int (c : Continuous V) (r : ℝ) :
    Integrable (leverage Ψ o v.G V r) cellMeasure := by
  have g : Continuous (v.G ∘ movedPoint Ψ o) := continuous_iff_continuousAt.mpr fun x =>
    (field_smooth u x).continuousAt.comp (u.reg.point_smooth o).continuous.continuousAt
  exact cell_integrable (((u.reg.area_smooth o).continuous.mul
    ((g.norm.pow 2).add continuous_const)).mul ((trace_cont u.reg o c).pow 2))

theorem leverage_pos (c : Continuous V)
    (b : 0 < budget Ψ o V)
    (k : ∀ y, 0 < ‖v.G (movedPoint Ψ o y)‖^2 + r) :
    0 < ∫ y, leverage Ψ o v.G V r y ∂cellMeasure := by
  let f := fun y => o.area y * trace Ψ o V y * trace Ψ o V y
  have t := trace_cont u.reg o c
  have i : Integrable f cellMeasure :=
    cell_integrable (((o.area_smooth (n:=1)).continuous.mul t).mul t)
  have h : 0 ≤ f := by
    intro y
    change 0 ≤ o.area y * trace Ψ o V y * trace Ψ o V y
    rw [mul_assoc,← sq]
    exact mul_nonneg (jac_positive o.toClockFace y).le (sq_nonneg _)
  have j : 0 < cellMeasure (Function.support f) :=
    (integral_pos_iff_support_of_nonneg h i).mp b
  have g : 0 ≤ leverage Ψ o v.G V r := fun y =>
    mul_nonneg (mul_pos (u.reg.area_pos o y) (k y)).le (sq_nonneg _)
  refine (integral_pos_iff_support_of_nonneg g (leverage_int u c r)).mpr
    (j.trans_le (measure_mono ?_))
  intro y hy
  have e : trace Ψ o V y ≠ 0 := fun z => hy (by simp [f,z])
  exact (mul_pos (mul_pos (u.reg.area_pos o y) (k y)) (sq_pos_of_ne_zero e)).ne'

end LaunchTest

end Outer

end Homology

end Evolution

end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
