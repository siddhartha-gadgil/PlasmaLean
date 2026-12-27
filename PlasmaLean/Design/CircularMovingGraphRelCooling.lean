/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelZone

/-! # A lower bound for the heat that the pressure controller removes -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel

open MeasureTheory Set PlasmaLean.Contract
open scoped NNReal

open Fields Real
open scoped RealInnerProductSpace

namespace Control

open PlasmaLean.Circular.Construction.Flow.Persist.Burn


variable (c : Control) {t : ℝ}
theorem radiation_tight (h : t ∈ Icc 0 10) : c.B t ∈ Ico 0 1.74 := by
  have b : c.s.burn t ∈ Ico 0 0.0652 := (c.readout h).events
  have p := b.1
  have n : 0 ≤ c.N := le_trans (by norm_num) c.density.1
  have e : c.k t ∈ Ioo 16.74 31.65 :=
    (c.readout h).kinetic c.p.electrons.1 c.p.electrons.2.1
  have r : Real.sqrt (2*c.k t/3) ≤ 4.6 := by
    nlinarith only [Real.sq_sqrt (by linarith only [e.1] : 0 ≤ 2*c.k t/3),e.2]
  unfold B
  refine ⟨by positivity,lt_of_le_of_lt
    (b := (5.35/160.2176634)*10*1*1.1304*4.6) ?_ (by norm_num)⟩
  have y : 1+2*c.s.burn t ≤ 1.1304 := by linarith only [b.2]
  gcongr
  exact c.density.2


theorem helium_mean : 22.497 < c.p.ash.pressure := by
  have h := c.p.helium.1.upper
  have m := mass_bounds.2.2.2.2
  have i : (100:ℝ)^2/(2*restEnergy Bosch.A) ≤ 100^2/(2*1875000:ℝ) :=
    div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith only [m])
  linarith only [h,i]

/-- The excess response above slope one contributes an exact derivative.
Bounding it instantaneously by the maximal fast transfer would lose the
stored part on every subinterval. -/
theorem cooling_rate (h : t ∈ Icc 0 10) :
    3556*c.r.rate t + (c.slope-1)*(c.r.pressure t-3*c.s.weight t) -
      (1.09*(181/400)+0.003*0.00652+1.74) ≤ c.C t := by
  have s := (c.switch h).2
  unfold power heat G at s
  have a : c.slope ∈ Ioo 1 1.09 := c.p.slope
  have r := c.r.bounds t h
  have l : c.slope*c.r.loss t ≤ 1.09*(181/400) :=
    mul_le_mul a.2.le r.2.2.2.2.2
      (by linarith only [r.2.2.2.1,(c.r.intensity t h).1]) (by norm_num)
  have y : c.transfer t ∈ Icc 0 0.00652 := (c.s.counts h).1
  have u := mul_le_mul_of_nonneg_right (le_trans c.helium_mean.le
    (le_mul_of_one_le_left c.p.helium.2.2.1 a.1.le)) y.1
  linarith only [s,l,u,r.2.1,y.2,(c.s.transferred h).2.1,(c.radiation_tight h).2]

theorem cooling_prefix (h : t ∈ Icc 0 10) :
    3556*c.s.burn t+(c.slope-1)*c.s.weight t -
      (1.09*(181/400)+0.003*0.00652+1.74)*t ≤ ∫ s in (0:ℝ)..t, c.C s := by
  let d := (1.09*(181/400)+0.003*0.00652+1.74 : ℝ)
  let f := fun u => 3556*c.s.burn u+(c.slope-1)*c.s.weight u-d*u
  let g := fun u => 3556*c.r.rate u+(c.slope-1)*(c.r.pressure u-3*c.s.weight u)-d
  have sub : Icc 0 t ⊆ Icc (0:ℝ) 10 := Icc_subset_Icc_right h.2
  have cg : ContinuousOn g (Icc 0 t) := by
    have w : ContinuousOn c.s.weight (Icc 0 10) :=
      fun v l => (c.s.dw v l).continuousAt.continuousWithinAt
    exact (((continuousOn_const.mul c.r.cR).add
      (continuousOn_const.mul (c.r.cU.sub (continuousOn_const.mul w)))).sub
      continuousOn_const).mono sub
  have i := cg.intervalIntegrable_of_Icc (μ := volume) h.1
  have j := (c.continuous_C.mono sub).intervalIntegrable_of_Icc (μ := volume) h.1
  have a := intervalIntegral.integral_mono_on h.1 i j (fun _ l => c.cooling_rate (sub l))
  have df (u) (l : u ∈ Set.uIcc 0 t) : HasDerivAt f (g u) u := by
    rw [uIcc_of_le h.1] at l
    unfold f g
    convert (((c.s.db u (sub l)).const_mul 3556).add
      ((c.s.dw u (sub l)).const_mul (c.slope-1))).sub ((hasDerivAt_id' u).const_mul d) using 1
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt df i,show f 0 = 0 by
    simp [f,c.s.zb,c.s.zw],sub_zero] at a
  exact a

end Control

namespace Kernel.Zone
variable {a : Preparation} {c N : ℝ} (z : Zone a c N)

/-- Thermal load in keV per initial electron over ten seconds. -/
theorem cooling_cost : 143.42 < ∫ t in (0:ℝ)..10, z.control.C t := by
  have h : (10:ℝ) ∈ Icc 0 10 := by constructor <;> norm_num
  have q : 1 < z.control.slope := a.p.slope.1
  have g : 16.398 < 17589*z.control.s.burn 10/50 := z.gain_pair.1
  have p := mul_nonneg (sub_nonneg.mpr q.le) (z.control.s.transferred h).1
  exact lt_of_lt_of_le (by linarith only [p,g]) (z.control.cooling_prefix h)

end Kernel.Zone

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel
