/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelStationaryPrefix

/-! # Controlled thermal profile histories and their weak test equations -/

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

variable {m cap : ℝ} {f : Space → ℝ}

/-- General profile test written in terms of the physical density. -/
theorem profile_test (p : Profile m cap) (f : Space → ℝ) :
    (∫ x, f x ∂p.law) = ∫ x, p.density x * f x := by
  rw [Profile.law,integral_withDensity_eq_integral_toReal_smul
    p.window.smooth.continuous.measurable.ennreal_ofReal
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  apply integral_congr_ae
  filter_upwards with x
  rw [ENNReal.toReal_ofReal (p.window.nonneg x),smul_eq_mul]

/-- The blend identity for arbitrary momentum tests, with no symmetry imposed
on the test function. -/
theorem blend_test (p : Calibrated) {u : ℝ} (h : u ∈ Icc (13:ℝ) 31)
    (cf : Continuous f) :
    (∫ x, f x ∂(p.blend h).law) =
      mix u (∫ x, f x ∂p.low.law) (∫ x, f x ∂p.high.law) := by
  simp only [profile_test,Calibrated.blend,mix,add_mul,mul_assoc]
  rw [integral_add ((p.low.window.product cf).const_mul _)
    ((p.high.window.product cf).const_mul _),integral_const_mul,integral_const_mul]

/-- Divide the electron relaxation law by the initial density to use the
common abundance convention. The controller remains the same. -/
theorem mix_derivative (x : Control) {t : ℝ} (h : t ∈ Icc (0:ℝ) 10) (a b : ℝ) :
    HasDerivAt (fun s => mix (x.u s) a b) (x.source t (mix (x.u t) a b) a b) t := by
  have nz : x.N ≠ 0 := by linarith only [x.density.1]
  have d := (x.mix_rate h a b).div_const x.N
  simp_rw [mul_div_cancel_left₀ _ nz] at d
  refine d.congr_deriv ?_
  unfold Control.source
  field_simp

/-- Electron relaxation is a continuous source on the entire closed pulse. -/
theorem mix_prefix (x : Control) (a b : ℝ) :
    PrefixEquation (fun s => mix (x.u s) a b)
      (fun t => x.source t (mix (x.u t) a b) a b) := by
  have y : ContinuousOn (fun s => mix (x.u s) a b) (Icc (0:ℝ) 10) :=
    fun _ h => (mix_derivative x h a b).continuousAt.continuousWithinAt
  have k : ContinuousOn x.k (Icc (0:ℝ) 10) :=
    fun _ h => (x.dk h).continuousAt.continuousWithinAt
  have hot : ContinuousOn x.hot (Icc (0:ℝ) 10) :=
    x.continuous_heat.div (continuousOn_const.sub k)
      (fun _ h => by linarith only [(x.plateau h).2])
  have cold : ContinuousOn x.cold (Icc (0:ℝ) 10) :=
    (x.continuous_B.add x.continuous_C).div (k.sub continuousOn_const)
      (fun _ h => by linarith only [(x.plateau h).1])
  exact PrefixEquation.of_deriv y ((hot.mul (continuousOn_const.sub y)).add
    (cold.mul (continuousOn_const.sub y))) (fun _ h =>
      mix_derivative x (Ioo_subset_Icc_self h) a b)

namespace Zone

variable {a : Preparation} {c N t : ℝ} (z : Zone a c N)

/-- Time-indexed electron law on the closed pulse, extended by zero outside. -/
def electronFlow (t : ℝ) : Measure Space := by
  classical
  exact if h : t ∈ Icc (0:ℝ) 10 then z.electrons h else 0

/-- The time-indexed law agrees with the actual controlled profile. -/
theorem electronFlow_eq (h : t ∈ Icc (0:ℝ) 10) : z.electronFlow t = z.electrons h := by
  simp [electronFlow,h]

/-- Electron relaxation driven by the two actual profile gains and the
temperature controller, normalized per initial electron. -/
def electronSource (f : Space → ℝ) (t : ℝ) :=
  z.control.source t (∫ p, f p ∂z.electronFlow t)
    (∫ p, f p ∂a.p.low.law) (∫ p, f p ∂a.p.high.law)

/-- The electron equation for all continuous momentum tests. -/
theorem electron_equation :
    SpeciesEquation z.electronFlow (restEnergy Bosch.electron) z.electronSource := by
  constructor
  · intro t h
    rw [z.electronFlow_eq h]
    exact (z.profile_rotation h).2
  intro f cf
  let A := ∫ p, f p ∂a.p.low.law
  let B := ∫ p, f p ∂a.p.high.law
  have eq (s : ℝ) (h : s ∈ Icc (0:ℝ) 10) :
      (∫ p, f p ∂z.electronFlow s) = mix (z.control.u s) A B := by
    rw [z.electronFlow_eq h]
    exact blend_test a.p (z.control.inside h) cf
  refine (mix_prefix z.control A B).congr (fun s h => eq s h) ?_
  intro s h
  simp only [electronSource,eq s h,A,B]

/-- Slow helium is supplied by the fast population at its transfer rate.
The profile includes the full charged nucleus, with no exhaust sink. -/
def slowSource (f : Space → ℝ) (t : ℝ) :=
  3 * (z.helium t).real univ * ∫ p, f p ∂a.p.ash.law

/-- The slow inventory is driven by the actual mass of the fast inventory. -/
theorem slow_equation : SpeciesEquation z.slow Collision.A z.slowSource := by
  refine ⟨fun _ h => (z.profile_rotation h).1,?_⟩
  intro f _
  let A := ∫ p, f p ∂a.p.ash.law
  have y : ContinuousOn z.control.ash (Icc (0:ℝ) 10) :=
    fun _ h => (z.control.dash h).continuousAt.continuousWithinAt
  have r : ContinuousOn z.control.transfer (Icc (0:ℝ) 10) :=
    continuousOn_const.mul (show ContinuousOn z.s.fast (Icc 0 10) from
      fun s h => (z.s.df s h).continuousAt.continuousWithinAt)
  have e : PrefixEquation (fun s => z.control.ash s * A)
      (fun s => z.control.transfer s * A) :=
    PrefixEquation.of_deriv (y.mul continuousOn_const) (r.mul continuousOn_const)
      (fun _ h => (z.control.dash (Ioo_subset_Icc_self h)).mul_const _)
  refine e.congr ?_ ?_
  · intro s h
    have pos : 0 ≤ z.control.ash s := sub_nonneg.mpr (z.s.counts h).2.1
    simp only [slow,integral_smul_measure,ENNReal.toReal_ofReal pos,smul_eq_mul,A]
  · intro s h
    have num : (z.helium s).real univ = z.s.fast s :=
      (populations_number z.fit a.ht z.d z.s h).1
    simp only [slowSource,num]
    rfl

end Zone

end Kernel

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel
