/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphWallLinearStressFaces

/-! # Integration over the three stationary domains for the moved equilibrium -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist.GraphMetric
open PhaseData Frequency CoilControl CoilControl.SmoothBoundary CurvedFace
open scoped RealInnerProductSpace ContDiff
open Fields.QSRank
namespace WallLinear
open WallClose

namespace Stress
open Audit

variable {i o : CurvedFace} {Ψ : Space ≃ₜ Space}
    {U V D K W : Set Space} {l μ p q b C : ℝ} {j : Jet K 0}
    {A B G F : Map3} {H : Space → Space}
    {v : TraceVacuum l j A B G F}
    (u : WallData v H μ p q b i o U V D W Ψ C)

variable {ρ σ γ : ℝ}
    (s : ShiftCompletion (mass i o Ψ v ρ σ) (action u γ) 1)

include u in
theorem core_work {V : Space → Space} {Q : ShellL2 (Core v)} {d : L2box (Core v) ℝ}
    {w : ShellL2 (Core v)} (A : Regular Q d)
    (h : Momentum v.F A w μ (γ*p) ρ) (c : ContDiff ℝ 1 V) :
    plasma (Core v) v.F Q d w μ γ p ρ V =
      boundary Ψ i (traceP Ψ i v.F A μ (γ*p)) (Audit.component Ψ i V) := by
  obtain ⟨Z,e⟩ := extend (WallPath.inner_side v)
  have a := boundary_work (WallPath.inner_side v) e A h c
  have b := u.reg.gauss i u.ref.oi u.axis u.ref.dom.ci
    (work_cont (μ := μ) (τ := γ*p) e.smooth A.magnetic A.smooth c)
  rw [u.inner,trace_work u.reg e (faces u).1 (tangents u).1 A μ (γ*p) rfl,neg_neg] at b
  exact a.trans b

include u in
theorem shell_work {V : Space → Space} {Q : ShellL2 (Middle v)} {d : L2box (Middle v) ℝ}
    {w : ShellL2 (Middle v)} (A : Regular Q d)
    (h : Momentum v.G A w μ (γ*q) σ) (c : ContDiff ℝ 1 V) :
    plasma (Middle v) v.G Q d w μ γ q σ V =
      boundary Ψ o (traceP Ψ o v.G A μ (γ*q)) (Audit.component Ψ o V) -
      boundary Ψ i (traceP Ψ i v.G A μ (γ*q)) (Audit.component Ψ i V) := by
  obtain ⟨Z,e⟩ := extend (WallPath.middle_side u)
  refine (boundary_work (WallPath.middle_side u) e A h c).trans ?_
  have r := work_cont (μ := μ) (τ := γ*q) e.smooth A.magnetic A.smooth c
  rw [setIntegral_sdiff v.dom.oi.measurableSet
    (((continuous_fieldDiv r).continuousOn.integrableOn_compact v.dom.co).mono_set subset_closure)
    v.dom.nested]
  have y := u.reg.gauss i u.ref.oi u.axis u.ref.dom.ci r
  have z := u.reg.gauss o u.ref.oo (u.ref.nest (subset_closure u.axis)) u.ref.dom.co r
  rw [u.inner] at y
  rw [u.outer] at z
  rw [y,z,trace_work u.reg e (faces u).2.1 (tangents u).2.1 A μ (γ*q) rfl,
    trace_work u.reg e (faces u).2.2.1 (tangents u).2.2.1 A μ (γ*q) rfl,neg_neg,neg_neg]

end Stress
end WallLinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
