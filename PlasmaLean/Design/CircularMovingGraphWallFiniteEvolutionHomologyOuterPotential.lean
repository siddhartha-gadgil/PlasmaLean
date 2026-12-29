/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionHomologyOuterHeat

/-! # The radial comparison energy after subtracting outer compression -/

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

variable {i o : CurvedFace} {Ψ : Space ≃ₜ Space}
    {U J D K W : Set Space} {l μ p q b C : ℝ} {j : Jet K 0}
    {A M G F : Map3} {H : Space → Space}
    {v : TraceVacuum l j A M G F} (u : WallData v H μ p q b i o U J D W Ψ C)
variable {ρ σ γ t s : ℝ} {I : Set ℝ} {Y : Space → Space}

variable {m : Paths} {R : ℝ → Space ≃ₜ Space} {δ L r N : ℝ}
    {V X Z : Space → Space} {Ω : Set Space} {x : Space}


/-- In magnetic units subtract the compression due to the common part
of the pressure, leaving the excess carried only by the core. -/
def reduced (v : TraceVacuum l j A M G F) (H : Space → Space) (W : Set Space)
    (μ p q : ℝ) (R : ℝ → Space ≃ₜ Space) (s : ℝ) :=
  totalEnergy v H W μ p q 0 0 (4/3) (Drift.paths R) s -
    volume.real (core v.S v.w) * (μ*q * thermal s)

include u

theorem realize (a : Ray (core v.S v.w) W R V δ N) (hs : s ∈ Ioo (-δ) δ) :
    ∃ y : Trial v W (4/3),
      y.internal (s • V) μ p q - volume.real (core v.S v.w) * (μ*q * thermal s) =
        volume.real (core v.R v.z) * (μ*(p-q) * thermal s) ∧
      y.changeEnergy H (s • V) μ p q - volume.real (core v.S v.w) * (μ*q * thermal s) =
        reduced v H W μ p q R s - reduced v H W μ p q R 0 := by
  have w := a.charts _ hs
  have e := outer_side u
  have d := inner_side v
  have g := middle_side u
  obtain ⟨Z,z,_⟩ := Gap.optimizer (R:=R) (t:=s) e w
  let y : Trial v W (4/3) := { Trial.reference u (4/3) with
    Z := Z-(H+v.correction.Y)
    outer := z.null }
  refine ⟨y,?_,?_⟩
  · have b := subset_closure.trans v.nested
    have f : volume (core v.S v.w) ≠ ⊤ :=
      ((measure_mono subset_closure).trans_lt v.dom.co.measure_lt_top).ne
    simp only [Trial.internal,y,Trial.reference,a.compression hs v.dom.oo b d.md,
      a.compression hs v.dom.oo sdiff_subset g.md]
    rw [measureReal_sdiff b d.md f]
    ring
  simp only [Trial.changeEnergy,y,Trial.reference,w.reference_change d,w.reference_change g,
    vacuum_change e.md (a.regularity s) w,add_sub_cancel,Gap.energy e.md w]
  simp only [reduced,totalEnergy,Drift.paths,kinetic,mul_zero,zero_mul,integral_zero,
    thermal_zero,a.base,Rest.vacuum_energy u,z.value e w]
  ring

end Outer

end Homology

end Evolution

end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
