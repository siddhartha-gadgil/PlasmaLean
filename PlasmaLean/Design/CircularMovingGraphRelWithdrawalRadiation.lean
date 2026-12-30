/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelWithdrawalWeight

/-! # The free–free withdrawal on the actual thermal mixture -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel

open MeasureTheory Set PlasmaLean.Contract Fields Real
open scoped NNReal RealInnerProductSpace
open PlasmaLean.Circular.Construction.Flow.Persist.Burn

namespace Kernel.Zone

variable {a : Preparation} {c N t : ℝ} (z : Zone a c N)

/-- The ash displaces part of the electron pressure. This form suffices
even for the wider 24 and 55 keV profile bounds in Calibrated. -/
theorem kinetic_ash (h : t ∈ Icc 0 10) : z.control.k t ≤ 27 - 22*z.s.burn t := by
  have e := (mix_kinetic_bound a.p.electrons.1 a.p.electrons.2.1 (z.control.inside h)).2
  have y := mul_le_mul_of_nonneg_right (show 22 ≤ z.control.p.ash.pressure by
    linarith only [z.control.helium_mean]) (z.ash_bounds h).1
  have i := z.weight_margin h
  have j := z.s.counts h
  have m : z.control.ash t = z.s.burn t-z.s.fast t := rfl
  have u : z.control.u t ≤ 25.56 - 22*z.s.burn t := by
    change 48-z.control.U+z.s.lost t-z.s.weight t-z.control.p.ash.pressure*z.control.ash t ≤ _
    linarith only [z.control.fuel.1,i,y,j.1.2,m,mul_nonneg z.density_positive.le h.1]
  change z.control.k t ≤ _ at e
  linarith only [e,u,j.1.1,j.2.1]

private theorem emission_bounds {k b : ℝ} (a : b ∈ Ico 0 0.0652)
    (l : 16.74 < k) (u : k ≤ 27 - 22*b) :
    3.33 ≤ (1+2*b)*sqrt (2*k/3) ∧ (1+2*b)*sqrt (2*k/3) ≤ 4.67 := by
  have p := a.1
  have k0 : 0 ≤ k := by linarith only [l]
  have i : 0 ≤ 2*k/3 := by positivity
  have e := Real.sq_sqrt i
  have w : 3.33 ≤ sqrt (2*k/3) := by
    nlinarith only [l,e,Real.sqrt_nonneg (2*k/3)]
  have h : (1+2*b)^2*k ≤ 32.7 := by
    have m := mul_le_mul_of_nonneg_left u (sq_nonneg (1+2*b))
    have n := mul_le_mul_of_nonneg_left a.2.le p
    have q := mul_nonneg (sq_nonneg b) p
    linarith only [m,n,q,a.2]
  refine ⟨w.trans (le_mul_of_one_le_left (Real.sqrt_nonneg _) (by linarith)),?_⟩
  apply le_of_sq_le_sq _ (by norm_num)
  rw [mul_pow,e]
  linarith only [h]

theorem radiation_scaled (h : t ∈ Icc 0 10) :
    z.control.B t ∈ Ioo (1.11*N) (1.562*N) := by
  have a : z.s.burn t ∈ Ico 0 0.0652 := (z.control.readout h).events
  have e : z.control.k t ∈ Ioo 16.74 31.65 :=
    (z.control.readout h).kinetic z.control.p.electrons.1 z.control.p.electrons.2.1
  obtain ⟨i,j⟩ := emission_bounds a e.1 (z.kinetic_ash h)
  change (5.35/160.2176634)*10*N*(1+2*z.s.burn t)*sqrt (2*z.control.k t/3) ∈ _
  constructor <;> linarith only [z.density_positive,
    mul_le_mul_of_nonneg_left i z.density_positive.le,mul_le_mul_of_nonneg_left j z.density_positive.le]

theorem radiated_bounds (h : t ∈ Icc 0 10) :
    z.control.radiatedEnergy t ∈ Icc (1.11*N*t) (1.562*N*t) := by
  have i := Control.usable h z.control.continuous_B
  have l := intervalIntegral.integral_mono_on h.1 (intervalIntegrable_const (c := 1.11*N)) i
    (fun s hs => (z.radiation_scaled (Icc_subset_Icc_right h.2 hs)).1.le)
  have u := intervalIntegral.integral_mono_on h.1 i (intervalIntegrable_const (c := 1.562*N))
    (fun s hs => (z.radiation_scaled (Icc_subset_Icc_right h.2 hs)).2.le)
  rw [intervalIntegral.integral_const,sub_zero,smul_eq_mul,mul_comm t] at l u
  exact ⟨l,u⟩

end Kernel.Zone

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel
