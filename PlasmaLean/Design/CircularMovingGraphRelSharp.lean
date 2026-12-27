/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelPair

/-! # Tighter diagnostic margins on the same kinetic cells -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel

open MeasureTheory Set PlasmaLean.Contract
open scoped NNReal

open Fields Real
open scoped RealInnerProductSpace

namespace Kernel

open PlasmaLean.Circular.Construction.Flow.Persist.Burn


/-- A common choice with narrower kinetic support for each electron profile. -/
def Preparation.Sharp (a : Preparation) : Prop :=
  WindowDensity (restEnergy Bosch.electron) 14 a.p.low.density ∧
  WindowDensity (restEnergy Bosch.electron) 34 a.p.high.density

private def widenProfile {m c d : ℝ} (p : Profile m c) (h : c ≤ d) : Profile m d :=
  ⟨p.density,⟨p.window.smooth,p.window.radial,p.window.nonneg,
    fun x k => p.window.cutoff x (h.trans k)⟩,p.unit⟩

theorem sharp_exists : ∃ a : Preparation, a.Sharp := by
  have h := mass_bounds.1
  have hm : 0 < restEnergy Bosch.electron := by linarith
  have low : ∃ p : Profile (restEnergy Bosch.electron) 14, p.pressure = 13 := by
    apply Profile.calibrate hm (r := 0) (s := 13.8) (F := pressureAt (restEnergy Bosch.electron))
      (by norm_num) (by norm_num) (by norm_num [pressureAt]) _
      (fun _ hk => Profile.pressure_cont hm hk)
    rw [pressureAt,lt_div_iff₀ (by positivity)]
    linarith
  have high : ∃ p : Profile (restEnergy Bosch.electron) 34, p.pressure = 31 := by
    apply Profile.calibrate hm (r := 0) (s := 33) (F := pressureAt (restEnergy Bosch.electron))
      (by norm_num) (by norm_num) (by norm_num [pressureAt]) _
      (fun _ hk => Profile.pressure_cont hm hk)
    rw [pressureAt,lt_div_iff₀ (by positivity)]
    linarith
  obtain ⟨l,el⟩ := low
  obtain ⟨u,eu⟩ := high
  obtain ⟨a⟩ := preparation_exists
  let p : Calibrated :=
    ⟨widenProfile l (by norm_num),widenProfile u (by norm_num),a.p.ash,el,eu,a.p.slow⟩
  exact ⟨⟨a.θ,a.ht,a.fuel,p⟩,l.window,u.window⟩

theorem Preparation.Sharp.observations {a : Preparation} (h : a.Sharp) :
    Observation 510 14 13 a.p.low.velocity ∧ Observation 510 34 31 a.p.high.velocity := by
  let l : Profile (restEnergy Bosch.electron) 14 := ⟨a.p.low.density,h.1,a.p.low.unit⟩
  let u : Profile (restEnergy Bosch.electron) 34 := ⟨a.p.high.density,h.2,a.p.high.unit⟩
  rw [← a.p.lo,← a.p.hi]
  exact ⟨l.observation (by norm_num) mass_bounds.1.le,
    u.observation (by norm_num) mass_bounds.1.le⟩

theorem weight_growth {r : Rates} (s : Stocks r) {t : ℝ} (h : t ∈ Icc 0 10) :
    0.4*t ≤ s.weight t := by
  have w := stock_comparison (W := fun y => s.weight y - 0.4*y)
    (Y := fun y => r.pressure y - 0.4 - 1.2*y)
    (c := 3) (a := 0) (by norm_num) (by simp [s.zw]) h.1 (fun y hy => by
      convert (s.dw y (Icc_subset_Icc_right h.2 hy)).sub ((hasDerivAt_id' y).const_mul 0.4) using 1
      ring) (fun y hy => by
        have j := Icc_subset_Icc_right h.2 hy
        linarith only [(r.intensity y j).1,(r.bounds y j).2.1,j.2])
  linarith only [w]

theorem lost_linear {r : Rates} (s : Stocks r) {t : ℝ} (h : t ∈ Icc 0 10) :
    s.lost t ≤ (181/400)*t := by
  rw [s.removal h]
  have i : IntervalIntegrable r.loss volume 0 t :=
    (r.cL.mono (Icc_subset_Icc_right h.2)).intervalIntegrable_of_Icc h.1
  have m := intervalIntegral.integral_mono_on h.1 i (intervalIntegrable_const (c := 181/400))
    (fun x hx => (r.bounds x (Icc_subset_Icc_right h.2 hx)).2.2.2.2.2)
  rwa [intervalIntegral.integral_const,sub_zero,smul_eq_mul,mul_comm] at m

private theorem measured_lower {u w low high ion : ℝ}
    (fast : w ∈ Ico 0 7.81) (floor : 16.74 < u) (coupled : u ≤ 30.035-w)
    (hl : Observation 510 14 13 low) (hh : Observation 510 34 31 high)
    (hi : Observation 1875000 200 (48-w-u) ion) :
    38.95 < ion + mix u low high := by
  have l := mul_le_mul_of_nonneg_left hl.deficit
    (by linarith only [coupled,fast.1] : 0 ≤ 1-(u-13)/18)
  have h := mul_le_mul_of_nonneg_left hh.deficit
    (by linarith only [floor] : 0 ≤ (u-13)/18)
  unfold mix
  linarith only [l,h,coupled,fast.2,hi.deficit]

namespace Zone

variable {a : Preparation} {c N t : ℝ} (z : Zone a c N)

theorem electron_cap (h : t ∈ Icc 0 10) : z.control.u t < 26.035 := by
  have l := weight_growth z.s h
  have u := lost_linear z.s h
  have p := mul_nonneg a.p.helium.2.2.1
    (show 0 ≤ z.control.ash t from (z.control.readout h).retained.1)
  change 48-launchFuel a.ht+z.s.lost t-z.s.weight t-a.p.ash.pressure*z.control.ash t < 26.035
  linarith only [p,l,u,h.2,(launch_bounds a.ht a.fuel).1.1]

theorem sharp (ha : a.Sharp) (h : t ∈ Icc 0 10) :
    38.95 < z.measured t ∧ 2/3*z.electronV t < 18.2 := by
  obtain ⟨l,k⟩ := ha.observations
  have i := z.observation h
  have eq : (z.control.readout h).ions =
      48-(z.control.readout h).fast-(z.control.readout h).electron := by
    rw [PressureStock.ions,PressureStock.electron]
    ring
  rw [eq] at i
  let p := z.control.readout h
  refine ⟨measured_lower p.fast_bound p.range.1 p.range.2 l k i,?_⟩
  have o := (z.control.profile h).observation (by norm_num : (0:ℝ) < 510) mass_bounds.1.le
  have a₁ : (z.control.profile h).velocity ≤ (z.control.profile h).pressure := o.upper
  rw [(z.control.values h).1,(z.control.values h).2.2] at a₁
  change z.electronV t ≤ z.control.u t at a₁
  linarith only [a₁,z.electron_cap h]

end Zone
end Kernel
end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel
