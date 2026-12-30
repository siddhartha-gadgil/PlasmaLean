/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphAuditNewtonCrossing

/-! # Quadratic estimate using the residual on a single real orbit -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

open RotationSeries

namespace NewtonAudit

theorem Crossing.quadratic {w e K σ Ω γ W C J L : ℝ} {f g T ξ η : ℂ → ℂ}
    {P : Angles → Angles} {X : ℂ → Angles} {A D : ℂ → Angles →L[ℂ] Angles}
    (hit : Crossing (RotationSeries.residual P (update X A ξ η) Ω) L)
    (pg : 0 < γ) (pk : 0 < K) (p : 0 < σ) (u : σ ≤ 1) (lt : 0 < w)
    (pw : 0 ≤ W) (pc : 0 ≤ C) (pl : 0 ≤ L)
    (frame : RotationSeries.FrameStep P X A D f g T Ω w (γ*e*C/σ)) (vert : Vertical A w W)
    (bx : ∀ z : ℂ, |z.im| < w → ‖ξ z‖ ≤ 48 * tangentCost K * e / σ^4)
    (by' : ∀ z : ℂ, |z.im| < w → ‖η z‖ ≤ RotationSeries.normalCost K * e / σ^2)
    (dx : ∀ z : ℂ, |z.im| < w → ξ (z+Ω) - ξ z = f z + T z*η z)
    (dy : ∀ z : ℂ, |z.im| < w → η (z+Ω) - η z = g z - avg g)
    (tay : ∀ z : ℂ, |z.im| < w →
      ‖P (update X A ξ η z) - (P (X z) + D z (A z (ξ z,η z)))‖ ≤ γ*e^2*J/σ^8)
    (z : ℂ) (hz : |z.im| < w) :
    ‖RotationSeries.residual P (update X A ξ η) Ω z‖ ≤ γ*stepCost K L W C J*e^2/σ^8 := by
  have bd := hit.absorb (Ω := Ω) vert lt pl pw (avg g)
    (fun y hy => frame.remainder hy (bx y hy) (by' y hy) (dx _ hy) (dy _ hy) (tay _ hy)) z hz
  have pn : 0 < RotationSeries.normalCost K := by unfold RotationSeries.normalCost; positivity
  have pt : 0 < tangentCost K := by unfold tangentCost; positivity
  refine bd.trans ?_
  calc
    _ = (1+W*(1+L)) * (48*tangentCost K*γ*e^2*C/σ^5 +
        RotationSeries.normalCost K*γ*e^2*C/σ^3 + γ*e^2*J/σ^8) := by ring
    _ ≤ (1+W*(1+L)) * (48*tangentCost K*γ*e^2*C/σ^8 +
        RotationSeries.normalCost K*γ*e^2*C/σ^8 + γ*e^2*J/σ^8) := by
      gcongr (1+W*(1+L)) * (_ / ?_ + _ / ?_ + _)
      · exact pow_le_pow_of_le_one p.le u (by norm_num)
      · exact pow_le_pow_of_le_one p.le u (by norm_num)
    _ = _ := by unfold stepCost; ring



end NewtonAudit

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
