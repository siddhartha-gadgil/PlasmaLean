/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionHomologyOuterLaunchCredit

/-! # A coercive energy using only the excess core pressure and enclosed volume -/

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


/-- The comparison pressure exponent is fixed at four thirds, regardless
of the physical exponent. The common pressure is accounted for exactly
by volume work. -/
def price (v : TraceVacuum l j A M G F) (H : Space → Space) (W : Set Space)
    (μ p q : ℝ) (R : ℝ → Space ≃ₜ Space) (t : ℝ) :=
  totalEnergy v H W μ (p-q) 0 0 0 (4/3) (Drift.paths R) t -
    2*(μ*q) * Slip.moment (core v.S v.w) R (fun _ => 1) t

variable (a : Extension (core v.S v.w) W m.shell V R)

include a

theorem Extension.smooth (t : ℝ) : ContDiff ℝ 2 (displacement R t) :=
  (a.charts t).smooth.sub contDiff_id

include u

theorem Extension.realize (sz : Size (displacement R t) N) :
    ∃ y : Trial v W (4/3),
      y.changeEnergy H (displacement R t) μ p q - y.internal (displacement R t) μ p q =
        price v H W μ p q R t - price v H W μ p q R 0 -
          y.internal (displacement R t) μ (p-q) 0 := by
  have w := a.charts t
  have e := outer_side u
  have d := inner_side v
  have g := middle_side u
  obtain ⟨Z,z,_⟩ := Gap.optimizer (R:=R) (t:=t) e w
  let y : Trial v W (4/3) := { Trial.reference u (4/3) with
    Z := Z-(H+v.correction.Y)
    outer := z.null }
  have h : y.changeEnergy H (displacement R t) μ (p-q) 0 -
      2*(μ*q)*(Slip.moment (core v.S v.w) R (fun _ => 1) t - volume.real (core v.S v.w)) =
      price v H W μ p q R t - price v H W μ p q R 0 := by
    have r : Slip.moment (core v.S v.w) R (fun _ => 1) 0 = volume.real (core v.S v.w) := by
      rw [moment_eq v.dom.oo.measurableSet a.regular (a.oriented 0 _)]
      simp [a.base]
    simp only [Trial.changeEnergy,y,Trial.reference,w.reference_change d,w.reference_change g,
      vacuum_change e.md (a.smooth t) w,add_sub_cancel,Gap.energy e.md w]
    simp only [price,totalEnergy,Drift.paths,kinetic,mul_zero,zero_mul,integral_zero,
      a.base,Rest.vacuum_energy u,z.value e w,r]
    ring
  refine ⟨y,?_⟩
  rw [← h]
  have r := reprice a.regular w d (a.smooth t) sz (μ*p) (μ*(p-q))
  have s := reprice a.regular w g (a.smooth t) sz (μ*q) (μ*0)
  have k : volume (core v.S v.w) ≠ ⊤ :=
    ((measure_mono subset_closure).trans_lt v.dom.co.measure_lt_top).ne
  have b := subset_closure.trans v.nested
  rw [measureReal_sdiff b d.md k,Slip.moment,
    setIntegral_sdiff d.md (moment_int a.regular v.dom.co t) b] at s
  simp only [Trial.changeEnergy,y,Trial.reference,Trial.internal,Slip.moment] at r s ⊢
  linear_combination r + s

end LaunchTest

end Outer

end Homology

end Evolution

end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
