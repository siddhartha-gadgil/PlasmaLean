/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelEinsteinStates
public import PlasmaLean.Design.CircularMovingGraphRelGyroSingle

/-! # Einstein response of a radial electron profile -/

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

variable {m cap : ℝ} (p : Profile m cap)

theorem mean_weight (hm : 0 < m) :
    p.mean (weight m) = 3*(m+p.energy)+2*p.pressure := by
  have j := p.window.integrable
  have i := p.window.product (shellK_smooth hm).continuous
  have z := pressure_integrable p hm
  have a (x) : p.density x * weight m (shellK m x) =
      3*(m*p.density x+p.density x*shellK m x)+2*(p.density x*pressureAt m (shellK m x)) := by
    unfold weight
    ring
  unfold Profile.mean
  simp_rw [a]
  have h := (j.const_mul m).add i
  simp only [Pi.add_def] at h
  rw [integral_add (h.const_mul 3) (z.const_mul 2),
    integral_const_mul,integral_add (j.const_mul m) i,integral_const_mul,
    p.unit,mul_one,integral_const_mul]
  rfl

theorem active_window : ∀ᵐ x ∂p.law, shellK m x ∈ Ioo 0 cap := by
  apply (ae_withDensity_iff p.window.smooth.continuous.measurable.ennreal_ofReal).mpr
  have n : ∀ᵐ x : Space ∂volume, x ≠ 0 := by simp [ae_iff]
  filter_upwards [n] with x hx a
  have q : shellK m x < cap := lt_of_not_ge fun y => a (by
    rw [p.window.cutoff x y,ENNReal.ofReal_zero])
  refine ⟨?_,q⟩
  unfold shellK
  rw [sub_pos]
  exact lt_sqrt_of_sq_lt (lt_add_of_pos_right _ (sq_pos_of_pos (norm_pos_iff.mpr hx)))

/-- Electron rest energy in keV. -/
abbrev mass := restEnergy Bosch.electron

theorem mass_pos : 0 < mass := by
  linarith only [mass_bounds.1]

def powerFactor (B : Space) := coefficient epsVac * ‖B‖^2 / mass^2

/-- Admissible single-electron power spectra in keV/s and incident
brightness in keV. Only the classical total power and flat brightness
on the lines are prescribed. The spectrum need not have a density. -/
structure Flat (B : Space) (P : ℝ → Measure ℝ) (θ : ℝ → ℝ) (T : ℝ) : Prop where
  finite : ∀ k ∈ Ioo (0:ℝ) 55, IsFiniteMeasure (P k)
  positive : ∀ k ∈ Ioo (0:ℝ) 55, ∀ᵐ ν ∂P k, 0 < ν
  total : ∀ k ∈ Ioo (0:ℝ) 55, (P k).real univ = powerFactor B * (k*(2*mass+k))
  bright : ∀ k ∈ Ioo (0:ℝ) 55, ∀ᵐ ν ∂P k, θ ν = T

/-- Net absorption of a flat brightness by one electron. -/
theorem Flat.single {B : Space} {P : ℝ → Measure ℝ} {θ : ℝ → ℝ} {T k : ℝ}
    (f : Flat B P θ T) (h : k ∈ Ioo 0 55) :
    heating mass P θ k = T * powerFactor B * weight mass k :=
  heating_eq mass_pos h.1 (Eventually.mono (Ioo_mem_nhds h.1 h.2) fun y hy => f.total y hy)
    (Eventually.mono (Ioo_mem_nhds h.1 h.2) fun y hy => f.bright y hy)

theorem Flat.mean {B : Space} {P : ℝ → Measure ℝ} {θ : ℝ → ℝ} {T : ℝ}
    (f : Flat B P θ T) (w : Profile mass 55) :
    (∫ v, heating mass P θ (shellK mass v) ∂w.law) =
      T * powerFactor B * (3*(mass+w.energy)+2*w.pressure) := by
  rw [← mean_weight w mass_pos,w.mean_eq,← integral_const_mul]
  exact integral_congr_ae ((active_window w).mono fun _ h => f.single h)

end Einstein
end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel
