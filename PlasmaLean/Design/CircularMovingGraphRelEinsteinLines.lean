/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelEinsteinResonance

/-! # Vacuum resonance bounds for all projected electron momenta -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel

open MeasureTheory Set PlasmaLean.Contract
open scoped NNReal

open Fields Real
open scoped RealInnerProductSpace

open PlasmaLean.Circular.Construction.Flow.Persist.Burn
open GraphMetric GraphMetric.Cuts Mild.Pulse.Spatial

namespace Einstein

open Gyro Filter Topology

variable {k u ν b m M : ℝ}

theorem mass_shell (h : 0 ≤ k) :
    (mass+k - momentumAt k) * (mass+k + momentumAt k) = mass^2 := by
  have p := mass_pos
  rw [mul_comm,← sq_sub_sq,momentumAt,sq_sqrt (by positivity)]
  ring

theorem shift (h : k ∈ Ioo (0:ℝ) 55) (v : |u| ≤ momentumAt k) :
    mass/doppler < mass+k-u ∧ mass+k-u < mass*doppler := by
  have p := mass_pos
  have y := h.1
  have w : 0 ≤ momentumAt k := sqrt_nonneg _
  have z : momentumAt k ≤ momentumAt 55 := by
    have i := h.2.le
    unfold momentumAt
    gcongr
  have e : mass * doppler = mass + 55 + momentumAt 55 :=
    mul_div_cancel₀ _ p.ne'
  have g : mass + k + momentumAt k < mass*doppler := by
    rw [e]
    linarith only [h.2,z]
  have i : mass + k - momentumAt k > 0 := pos_of_mul_pos_left
    ((mass_shell y.le).symm ▸ sq_pos_of_pos p) (by positivity)
  obtain ⟨l,r⟩ := abs_le.mp v
  refine ⟨?_,by linarith only [g,l]⟩
  apply lt_of_lt_of_le (b := mass+k-momentumAt k) _ (by linarith only [r])
  rw [div_lt_iff₀ doppler_pos]
  apply lt_of_mul_lt_mul_left _ p.le
  linarith only [mass_shell y.le,mul_lt_mul_of_pos_left g i]

theorem in_band (a : 0 < m) (j : b ∈ Icc m M) (h : k ∈ Ioo (0:ℝ) 55)
    (v : |u| ≤ momentumAt k) (eq : ν * (mass+k-u) = gyroHz * √b * mass) :
    ν ∈ Ioc (lowEdge m) (highEdge M) := by
  have p := mass_pos
  have d := doppler_pos
  have y := gyro_pos
  have g := a.trans_le j.1
  obtain ⟨l,r⟩ := shift h v
  have t := (div_pos p d).trans l
  have n : 0 < ν := pos_of_mul_pos_left (by rw [eq]; positivity) t.le
  have a₁ : gyroHz * √m * mass ≤ gyroHz * √b * mass := by have w := j.1; gcongr
  have a₂ : gyroHz * √b * mass ≤ gyroHz * √M * mass := by have w := j.2; gcongr
  constructor
  · rw [lowEdge,div_lt_iff₀ d]
    apply lt_of_mul_lt_mul_right _ p.le
    linarith only [mul_lt_mul_of_pos_left r n,eq,a₁]
  rw [highEdge]
  apply le_of_mul_le_mul_right _ p
  have q := mul_lt_mul_of_pos_left l n
  rw [← mul_div_assoc,div_lt_iff₀ d,eq] at q
  linarith only [q,mul_le_mul_of_nonneg_right a₂ d.le]

/-- The shape may vary with energy. In this approximation the total
power is allocated among the fundamental frequencies. The field
variable b denotes squared SI strength. -/
structure Fundamental (b : ℝ) (S : ℝ → Measure ℝ) : Prop where
  probability : ∀ k ∈ Ioo (0:ℝ) 55, IsProbabilityMeasure (S k)
  resonance : ∀ k ∈ Ioo (0:ℝ) 55, ∀ᵐ ν ∂S k, ∃ u,
    |u| ≤ momentumAt k ∧ ν * (mass+k-u) = gyroHz * √b * mass

theorem Fundamental.band {S : ℝ → Measure ℝ} (s : Fundamental b S) (a : 0 < m)
    (j : b ∈ Icc m M) : Band (lowEdge m) (highEdge M) S := by
  refine ⟨s.probability,fun k h => (s.resonance k h).mono ?_⟩
  rintro ν ⟨u,v,eq⟩
  exact in_band a j h v eq

theorem Fundamental.exists (b : ℝ) : ∃ S, Fundamental b S := by
  refine ⟨fun k => Measure.dirac (gyroHz * √b * mass / (mass+k)),
    fun _ _ => inferInstance,?_⟩
  intro k h
  rw [ae_dirac_eq]
  have p := add_pos mass_pos h.1
  exact ⟨0,by rw [abs_zero]; exact sqrt_nonneg _,
    by rw [sub_zero,div_mul_cancel₀ _ p.ne']⟩

end Einstein
end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel
