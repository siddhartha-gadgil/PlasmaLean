/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteAuditThermal

/-! # Two-cell density estimates for arbitrary fluxes and masses -/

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

namespace Audit
open FiniteLift WallVacuum

variable {i o : CurvedFace} {Ψ : Space ≃ₜ Space}
    {U J D K W : Set Space} {l μ p q b C : ℝ} {j : Jet K 0}
    {A M G F : Map3} {H : Space → Space}
    {v : TraceVacuum l j A M G F} (u : WallData v H μ p q b i o U J D W Ψ C)
variable {V X Y Z : Space → Space} {f g : Label}

variable {γ h L : ℝ}

variable {T S Φ : Space ≃ₜ Space}

/-- The measured error on the two *moved* cells, for arbitrary trial masses. -/
def densityDistance (r : Trial v W γ) (Φ : Space ≃ₜ Space) :=
  (∫ y in Φ '' core v.R v.z, |pushMass Φ r.n y-1|) +
  (∫ y in Φ '' (core v.S v.w \ core v.R v.z), |pushMass Φ r.m y-1|)

/-- Add the two Cauchy--Schwarz estimates without squandering a factor of two. -/
private theorem add_square {x y c a b r s : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hr : 0 ≤ r) (hs : 0 ≤ s) (hc : 0 ≤ c)
    (hx : c * x^2 ≤ a*r) (hy : c * y^2 ≤ b*s) :
    c * (x+y)^2 ≤ (a+b)*(r+s) := by
  have h := mul_le_mul hx hy (mul_nonneg hc (sq_nonneg y)) (mul_nonneg ha hr)
  have t : (2*c*x*y)^2 ≤ (a*s + b*r)^2 := by
    nlinarith only [sq_nonneg (a*s - b*r),h]
  have l := (le_abs_self _).trans
    (abs_le_of_sq_le_sq t (add_nonneg (mul_nonneg ha hs) (mul_nonneg hb hr)))
  nlinarith only [hx,hy,l]

/-- The two transported densities need neither come from slip maps nor be continuous. -/
theorem density_bound (u : WallData v H μ p q b i o U J D W Ψ C)
    (w : Motion i o Ψ W f g V Φ) (r : Trial v W γ) (pg : 1 < γ)
    (pm : 0 ≤ μ) (pq : q ≤ p) (qq : 0 ≤ q) :
    μ*q*(densityDistance r Φ)^2 ≤ 2*volume.real W*r.internal V μ p q := by
  have pp := qq.trans pq
  have h := cell_bound (inner_side v) w.map w.smooth r.coreMass (mul_nonneg pm pp) pg
  have k := cell_bound (middle_side u) w.map w.smooth r.shellMass (mul_nonneg pm qq) pg
  have hi := compression_pos r.coreMass w.map.pos pg (mul_nonneg pm pp)
  have ho := compression_pos r.shellMass w.map.pos pg (mul_nonneg pm qq)
  have hc := (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left pq pm)
    (sq_nonneg _)).trans h
  exact (add_square (by positivity) (by positivity) hi ho (mul_nonneg pm qq) hc k).trans
    (mul_le_mul_of_nonneg_right (Euler.volume_bound u w.map) (add_nonneg hi ho))

end Audit
end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
