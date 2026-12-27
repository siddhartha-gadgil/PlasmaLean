/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelStationaryTime

/-! # Continuity of thermal source terms under moving tests -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel

open MeasureTheory Set PlasmaLean.Contract
open scoped NNReal

open Fields Real
open scoped RealInnerProductSpace

namespace Kernel

open Filter Topology Metric
open scoped ContDiff

/-- A fixed calibrated law tested against time-varying observables. -/
theorem moving_profile {m cap : ℝ} (p : Profile m cap) (hm : 0 < m)
    (hc : m + cap < momentumCap) : Moving (fun f _ => ∫ x, f x ∂p.law) := by
  have b : ∀ᵐ x ∂p.law, ‖x‖ < momentumCap :=
    p.support.mono fun x hx =>
      lt_of_le_of_lt ((shell_bounds hm x).1.trans (add_le_add_right hx.2 _)) hc
  exact moving_measure (ρ := fun _ => p.law) (fun _ _ => inferInstance)
    (fun _ _ => b) (fun _ _ => continuousOn_const)

namespace Zone

variable {a : Preparation} {c N : ℝ} (z : Zone a c N)

/-- The slow source uses the mass of the actual fast inventory on the pulse. -/
theorem moving_slow : Moving z.slowSource := by
  have mass : ContinuousOn (fun t => (z.helium t).real univ) (Icc (0:ℝ) 10) := by
    simpa only [integral_const,smul_eq_mul,mul_one] using
      (z.fast_equation.evolution (fun _ => 1) continuous_const).trace
  have prof := moving_profile a.p.ash Collision.positive.2.2.1
    (by change Collision.A + 100 < momentumCap
        unfold momentumCap
        linarith only [Collision.masses.2.2.2.1.2])
  exact fun F cf => (continuousOn_const.mul mass).mul (prof F cf)

/-- Both thermal electron gains and the common law in the two loss terms
give continuous moving tests with the actual controller coefficients. -/
theorem moving_electron : Moving z.electronSource := by
  let x := z.control
  have k : ContinuousOn x.k (Icc (0:ℝ) 10) :=
    fun _ h => (x.dk h).continuousAt.continuousWithinAt
  have hot : ContinuousOn x.hot (Icc (0:ℝ) 10) :=
    x.continuous_heat.div (continuousOn_const.sub k)
      (fun _ h => by linarith only [(x.plateau h).2])
  have cold : ContinuousOn x.cold (Icc (0:ℝ) 10) :=
    (x.continuous_B.add x.continuous_C).div (k.sub continuousOn_const)
      (fun _ h => by linarith only [(x.plateau h).1])
  have pos : 0 < restEnergy Bosch.electron := by linarith only [mass_bounds.1]
  have low := moving_profile a.p.low pos
    (by unfold momentumCap; linarith only [mass_bounds.2.1])
  have high := moving_profile a.p.high pos
    (by unfold momentumCap; linarith only [mass_bounds.2.1])
  intro F cf
  have Y := z.electron_equation.moving F cf
  exact (hot.mul ((high F cf).sub Y)).add (cold.mul ((low F cf).sub Y))

end Zone

end Kernel

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel
