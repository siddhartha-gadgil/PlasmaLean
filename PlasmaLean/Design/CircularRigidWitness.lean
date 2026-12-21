/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularRigidLift
public import PlasmaLean.Design.CircularRigidSweep
public import PlasmaLean.Design.CircularRigidSpeed

/-! # Analytic comparison for the remembered section of a small torus -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

variable {p : Poly} {F : Flow p (2*π)} {R z : ℝ → ℝ → ℝ} {ι : ℝ}

/-- The section, return lift and integer change of coordinates for this very torus. -/
structure SectionWitness (F : Flow p (2*π)) (R z : ℝ → ℝ → ℝ) (ι : ℝ) where
  Z : ℝ → Plane
  Ω : ℝ
  k : ℤ
  irr : Irrational (Ω/(2*π))
  label : ι = k - Ω/(2*π)
  turn : TurnData F Z (Ω/(2*π))
  smooth : ContDiff ℝ 17 Z
  per : Function.Periodic Z (2*π)
  chart : TwistChart F.returnMap Ω
  lift : chart.Lift Z
  polar : ∃ (A B τ s r : ℝ) (l : SectionLift F A B τ s Z),
    0 < A ∧ 0 < B ∧ τ ≠ 0 ∧ s ≠ 0 ∧ s^2 * |τ| < 1/4 ∧ GoodFrequency τ s r ∧ Ω = shift τ s r ∧
    chart.lo = 1 ∧ chart.hi = 5 ∧ chart.R = twistStep τ s l.E ∧
    chart.C = fun q => l.e.symm (s • polarPoint A B q)
  radial : R = (fun x t => 1+(F.suspend Z (Ω/(2*π)) (k*t-x) t).1)
  height : z = (fun x t => (F.suspend Z (Ω/(2*π)) (k*t-x) t).2)

namespace SectionWitness
variable (d : SectionWitness F R z ι)

def Competitor :=
  ∃ Y : ℝ → Plane, AnalyticOnNhd ℝ Y univ ∧ Function.Periodic Y (2*π) ∧
    (∀ t, F.returnMap (Y t) = Y (t+d.Ω)) ∧ ∃ m : d.chart.Lift Y, StrictMono m.X

def AnalyticArcs :=
  ∀ x, ∀ t ∈ Ioo (-(2*π)) (2*π),
    AnalyticAt ℝ (fun y : ℝ × Plane => F.u y.2 y.1) (t,d.Z x)

theorem analytic_section (h : d.Competitor) : AnalyticOnNhd ℝ d.Z univ := by
  obtain ⟨Y,ay,py,iy,m,sy⟩ := h
  have ret (t) : F.returnMap (d.Z t) = d.Z (t+d.Ω) := by
    simpa only [mul_div_cancel₀ _ two_pi_pos.ne'] using d.turn.rot t
  exact (TwistChart.compare d.lift m ret iy ay py sy).upgrade d.irr d.turn.cont d.per ret

theorem analytic (h : d.Competitor) (arcs : d.AnalyticArcs) :
    AnalyticOnNhd ℝ (torusMap R z) univ := by
  have a := d.turn.analytic_torus (d.analytic_section h) arcs d.k
  exact (congrArg₂ (fun U V => AnalyticOnNhd ℝ (torusMap U V) univ) d.radial d.height).mpr a

end SectionWitness

end PlasmaLean.Circular.Construction.Flow
