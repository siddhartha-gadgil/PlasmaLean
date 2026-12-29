/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionHomologyOuterVirial

/-! # Derivative of the comparison potential at an instant of vacuum balance -/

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


def virial (v : TraceVacuum l j A M G F) (μ p q : ℝ) :=
  (∫ x in core v.R v.z, first id v.F (μ*p) x) +
    ∫ x in core v.S v.w \ core v.R v.z, first id v.G (μ*q) x

def effort (D : Set Space) (R : ℝ → Space ≃ₜ Space) (s : ℝ) (Y : Space → Space) :=
  ∫ y in R s '' D, first (spatialVelocity R s) Y 0 y

theorem Ray.motion (a : Ray (core v.S v.w) W R V δ N) :
    MotionOn v W (Drift.paths R) (Ioo (-δ) δ) := by
  have l (t) (ht : t ∈ Ioo (-δ) δ) (x : Space) : 0 < Material.J R t x := by
    rw [Material.J,Material.F,(a.charts t ht).jac]
    exact (a.charts t ht).pos x
  refine ⟨a.regular,a.regular,a.regular,fun t ht x _ => l t ht x,fun t ht x _ => l t ht x,
    ?_,fun _ _ => rfl,fun _ _ => rfl⟩
  intro s hs
  have e : displacement R s = s • V := by
    funext x
    change R s x - x = _
    rw [(a.charts _ hs).chart,add_sub_cancel_left]
  change Chart W (displacement R s) (R s)
  rw [e]
  exact a.charts _ hs

include u

theorem derivative (a : Ray (core v.S v.w) W R V δ N) (hs : s ∈ Ioo (-δ) δ)
    (g : Gap.Static (W \ core v.S v.w) (H+v.correction.Y) (R s) Y) :
    HasDerivAt (reduced v H W μ p q R)
      (2 * ((1+s)⁻¹ ^ 2 * virial v μ p q + effort (W \ core v.S v.w) R s Y) -
        volume.real (core v.S v.w) * (μ*q * (6*((1+s)^2 - (1+s)⁻¹^2)))) s := by
  have d := (energy_rate u (a.motion (v:=v)) hs g (by norm_num : (1:ℝ) < 4/3) 0 0).hasDerivAt
    (isOpen_Ioo.mem_nhds hs)
  simp only [Drift.paths] at d
  rw [a.radial_work hs v.dom.oo (subset_closure.trans v.nested) (inner_side v).md,
    a.radial_work hs v.dom.oo sdiff_subset (middle_side u).md,← mul_add,← mul_add,← mul_add] at d
  exact d.sub (((thermal_rate (a.scale _ hs)).const_mul (μ*q)).const_mul _)

end Outer

end Homology

end Evolution

end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
