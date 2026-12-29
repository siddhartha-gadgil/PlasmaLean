/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphWallLinearStressGaugeTrace
public import PlasmaLean.Design.CircularMovingGraphWallLinearStressGaugeBulk

/-! # Boundary work for the two plasma regions in a C¹ background -/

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
theorem component_cont (j : CurvedFace) {V : Space → Space} (c : ContDiff ℝ 1 V) :
    Continuous (Audit.component Ψ j V) :=
  (c.continuous.comp (u.reg.point_smooth j).continuous).inner
    (u.reg.normal_smooth j).continuous

include u in
theorem core_force {V : Space → Space} {Q : ShellL2 (Core v)} {d : L2box (Core v) ℝ}
    {w : ShellL2 (Core v)} (A : Gauge Q d)
    (h : A.momentum v.F w μ (γ*p) ρ) (c : ContDiff ℝ 1 V) :
    plasma (Core v) v.F Q d w μ γ p ρ V =
      boundary Ψ i (A.trace Ψ i v.F μ (γ*p)) (Audit.component Ψ i V) := by
  have s := WallPath.inner_side v
  obtain ⟨R⟩ := A.recover s.cp
  refine tendsto_nhds_unique (R.volume s w μ (γ*p) ρ c)
    ((R.face u.reg s (faces u).1 μ (γ*p) (component_cont u i c)).congr' ?_)
  filter_upwards with n
  exact (core_work u (R.state n) ((R.momentum_iff n).mpr h) c).symm

include u in
theorem shell_force {V : Space → Space} {Q : ShellL2 (Middle v)} {d : L2box (Middle v) ℝ}
    {w : ShellL2 (Middle v)} (A : Gauge Q d)
    (h : A.momentum v.G w μ (γ*q) σ) (c : ContDiff ℝ 1 V) :
    plasma (Middle v) v.G Q d w μ γ q σ V =
      boundary Ψ o (A.trace Ψ o v.G μ (γ*q)) (Audit.component Ψ o V) -
      boundary Ψ i (A.trace Ψ i v.G μ (γ*q)) (Audit.component Ψ i V) := by
  have s := WallPath.middle_side u
  obtain ⟨R⟩ := A.recover s.cp
  have fi := R.face u.reg s (faces u).2.1 μ (γ*q) (component_cont u i c)
  have fo := R.face u.reg s (faces u).2.2.1 μ (γ*q) (component_cont u o c)
  refine tendsto_nhds_unique (R.volume s w μ (γ*q) σ c) ((fo.sub fi).congr' ?_)
  filter_upwards with n
  exact (shell_work u (R.state n) ((R.momentum_iff n).mpr h) c).symm

end Stress
end WallLinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
