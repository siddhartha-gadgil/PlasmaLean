/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelEinsteinAnchorLaunch

/-! # Cost of the concrete inner controlled-graph scale -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
namespace Anchor

open Set Filter Topology Fields MeasureTheory Real Metric
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl PlasmaLean.Circular.CoilControl.Newton
open scoped RealInnerProductSpace Interval

open KAMCost
open Conduction (magnetic_scale)
open Bath.Burn.Rel
open Bath.Burn.Rel.Mild.Pulse.Spatial (magneticUnit pressureUnit)

variable {d : Newton.Settings} {L x u : ℝ}

/-- The rescaling factor used in `Surface.scaled_band` is 4u²/e,
with e the error allowance of the enlarged settings. This factor must
be at most one for the call to `Setup.controlled_graph` in
`MetricData.scaled`. This constraint occurs before exterior matching. -/
theorem band_floor (p : Newton.Seed d) (tube : p.setup.Tube p.a)
    (hx : x ∈ CoilControl.patch p.a (2*d.γ) 1) (near : |x-p.a| ≤ 1)
    (scale : 4*u^2/(d.enlarge.choose p.a).e ≤ 1)
    (pl : 0 < L) (pu : 0 < u) (jump : L^2*u^3 = 3.2) :
    4e13 < L ∧ 2.8e12 < magneticUnit Gyro.epsVac*(L/2) := by
  have e := (d.enlarge.choose p.a).pos
  have cap : 1.76e17 * (d.enlarge.choose p.a).e ≤ 1 :=
    launch_cap (rate_floor (p.move tube near) ((d.enlarge.choose p.a).ok x hx))
  have v : u < 1.2e-9 := by
    by_contra! b
    linarith only [pow_le_pow_left₀ (by norm_num) b 2,(div_le_one e).mp scale,cap]
  have bound : 4e13 < L := by
    by_contra! l
    linarith only [jump,mul_le_mul (pow_le_pow_left₀ pl.le l 2) (pow_le_pow_left₀ pu.le v.le 3)
      (by positivity) (by positivity)]
  exact ⟨bound,by linarith only [bound,mul_lt_mul_of_pos_right magnetic_scale pl]⟩

/-- The hypotheses other than the physical calibration are directly
the smallness and frequency tests in `Surface.scaled_band`. -/
theorem band (p : Newton.Seed d) (tube : p.setup.Tube p.a)
    {R : ℝ} (hx : x ∈ CoilControl.patch p.a (2*d.γ) R)
    (hi : |x-p.a| < 2*u^2)
    (tiny : 2*u^2 < min 1 ((d.enlarge.choose p.a).e/2))
    (pl : 0 < L) (pu : 0 < u)
    (jump : L^2*u^3 = pulsePermeability*(512696.52288-461426.870592)) :
    4e13 < L ∧ 2.8e12 < magneticUnit Gyro.epsVac*(L/2) := by
  obtain ⟨h,k⟩ := lt_min_iff.mp tiny
  have near := (hi.trans h).le
  have m : x ∈ CoilControl.patch p.a (2*d.γ) 1 := by
    obtain ⟨l,r⟩ := abs_le.mp near
    exact ⟨hx.1,by constructor <;> linarith⟩
  have e := (d.enlarge.choose p.a).pos
  exact band_floor p tube m near ((div_le_one e).mpr (by linarith only [k])) pl pu
    (jump.trans (by norm_num [pulsePermeability,pressureUnit,Fusion.keV]))


end Anchor
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
