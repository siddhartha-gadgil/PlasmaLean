/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEndpointDensity

/-! # Total density error with arbitrary endpoint slips -/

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


variable {i o : CurvedFace} {Ψ : Space ≃ₜ Space}
    {U J D K W : Set Space} {l μ p q b C : ℝ} {j : Jet K 0}
    {A M G F : Map3} {H : Space → Space}
    {v : TraceVacuum l j A M G F} (u : WallData v H μ p q b i o U J D W Ψ C)
variable {V X Y Z : Space → Space} {f g : Label}

variable {T S Φ : Space ≃ₜ Space}


namespace Endpoint

/-- Two independent cell bounds give a bound for their sum, also when
one volume or one error vanishes. -/
theorem combine {x y a b c d r s m : ℝ}
    (pa : 0 ≤ a) (pb : 0 ≤ b) (pr : 0 ≤ r) (ps : 0 ≤ s) (pm : 0 ≤ m)
    (l : m ≤ c) (k : m ≤ d)
    (hx : c * x^2 ≤ a*r) (hy : d * y^2 ≤ b*s) :
    m * (x+y)^2 ≤ (a+b)*(r+s) := by
  have f := (mul_le_mul_of_nonneg_right l (sq_nonneg x)).trans hx
  have g := (mul_le_mul_of_nonneg_right k (sq_nonneg y)).trans hy
  have h := mul_le_mul f g (mul_nonneg pm (sq_nonneg y)) (mul_nonneg pa pr)
  have t : (2*m*x*y)^2 ≤ (a*s + b*r)^2 := by
    nlinarith only [sq_nonneg (a*s - b*r),h]
  have n := (le_abs_self _).trans
    (abs_le_of_sq_le_sq t (add_nonneg (mul_nonneg pa ps) (mul_nonneg pb pr)))
  nlinarith only [f,g,n]

end Endpoint

theorem Trial.endpoint_density {δ : ℝ} (r : Endpoint.Radius v δ)
    (a : Endpoint.Candidate (core v.R v.z) δ T)
    (d : Endpoint.Candidate (core v.S v.w \ core v.R v.z) δ S)
    (z : NullFlux (W \ core v.S v.w) Z) {γ : ℝ} (gγ : 1 < γ)
    (w : Motion i o Ψ W f g V Φ) (pm : 0 ≤ μ) (pp : 0 ≤ p) (pq : 0 ≤ q) :
    μ * min p q * (densityError v T S Φ)^2 ≤
      2 * volume.real W * (Trial.endpoint u r a d z γ).internal V μ p q := by
  have h := a.density_bound w.map w.smooth (inner_side v) (mul_nonneg pm pp) gγ
  have k := d.density_bound w.map w.smooth (middle_side u) (mul_nonneg pm pq) gγ
  have hi := compression_pos (a.mass (inner_side v) γ) w.map.pos gγ (mul_nonneg pm pp)
  have ho := compression_pos (d.mass (middle_side u) γ) w.map.pos gγ (mul_nonneg pm pq)
  rw [densityError,← image_sdiff Φ.injective]
  exact (Endpoint.combine (by positivity) (by positivity) hi ho (mul_nonneg pm (le_min pp pq))
    (mul_le_mul_of_nonneg_left (min_le_left p q) pm)
    (mul_le_mul_of_nonneg_left (min_le_right p q) pm) h k).trans
    (mul_le_mul_of_nonneg_right (Euler.volume_bound u w.map) (add_nonneg hi ho))

end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
