/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelEinsteinLineBound

/-! # A common angular envelope controls all bounded incident spectra -/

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

namespace Doppler

/-- An energy-independent bound on power in harmonic and Doppler
coordinates at unit field. A single finite measure must dominate
the emitted spectra for all kinetic energies. It can include angular
atoms. The brightness spectrum is independent of this assumption. -/
structure Envelope (P : ℝ → Measure ℝ) (σ : Measure Shift) : Prop where
  finite : IsFiniteMeasure σ
  shifts : ∀ᵐ s ∂σ, allowed s
  majorizes : ∀ k ∈ Ioo (0:ℝ) 55, P k ≤ σ.map (fun s => freq s k)

variable {P : ℝ → Measure ℝ} {σ : Measure Shift} {θ J : ℝ → ℝ}

theorem Occupation.integrable (c : Occupation θ) (μ : Measure ℝ) [IsFiniteMeasure μ] :
    Integrable θ μ := by
  obtain ⟨K,b⟩ := c.bounded
  exact .of_bound c.measurable.aestronglyMeasurable K (ae_of_all _ b)

theorem Envelope.overlap (e : Envelope P σ) (c : Occupation θ)
    {k : ℝ} (h : k ∈ Ioo (0:ℝ) 55) :
    |∫ ν, θ ν ∂P k| ≤ ∫ s, θ (freq s k) ∂σ := by
  have := e.finite
  have f : Measurable (fun s => freq s k) := by unfold freq denom; fun_prop
  rw [abs_of_nonneg (integral_nonneg c.nonneg),← integral_map f.aemeasurable
    c.measurable.aestronglyMeasurable]
  exact integral_mono_measure (e.majorizes k h) (ae_of_all _ c.nonneg) (c.integrable _)

/-- Slicing at fixed axial momentum avoids a derivative of the
incident brightness. The result is uniform even for sharp peaks. -/
theorem Envelope.total (e : Envelope P σ) (c : Occupation θ) (a : Radial.Overlap P θ J) :
    (∫ k in (0:ℝ)..55, |J k|) ≤ σ.real univ * (2e16 * stock θ) := by
  have := e.finite
  let f (k : ℝ) (s : Shift) := θ (freq s k)
  have m : Measurable (Function.uncurry f) :=
    c.measurable.comp (show Measurable (fun z : ℝ × Shift => freq z.2 z.1) by
      unfold freq denom; fun_prop)
  obtain ⟨K,b⟩ := c.bounded
  have i : Integrable (Function.uncurry f) ((volume.restrict (Ioc (0:ℝ) 55)).prod σ) :=
    .of_bound m.aestronglyMeasurable K (ae_of_all _ fun _ => b _)
  rw [intervalIntegral.integral_of_le (by norm_num)]
  apply le_trans (b:=∫ k in Ioc (0:ℝ) 55, ∫ s, f k s ∂σ)
  · apply integral_mono_of_nonneg (ae_of_all _ fun _ => abs_nonneg _) i.integral_prod_left
    filter_upwards [ae_restrict_mem measurableSet_Ioc,ae_restrict_of_ae
      (show ∀ᵐ k : ℝ ∂volume, k ≠ 55 by simp [ae_iff])] with k hk g
    have h : k ∈ Ioo (0:ℝ) 55 := ⟨hk.1,lt_of_le_of_ne hk.2 g⟩
    change |J k| ≤ _
    rw [a.eq k h]
    exact e.overlap c h
  rw [integral_integral_swap i]
  have t := integral_mono_ae i.integral_prod_right (integrable_const (2e16*stock θ))
    (e.shifts.mono fun _ h => c.slice h)
  rw [integral_const,smul_eq_mul] at t
  exact t

/-- The coefficient depends on the normalized angular envelope and
on the measured electron profile, independently of brightness shape. -/
theorem Envelope.price {cap L : ℝ} (p : Profile mass cap) (hc : cap ≤ 55)
    (g : Radial.Bounded p L) (pl : 0 ≤ L)
    (e : Envelope P σ) (c : Occupation θ) (a : Radial.Overlap P θ J) :
    |p.mean (heating mass P θ)| ≤ 8.4e22 * L * σ.real univ * stock θ := by
  exact (a.bound p hc g pl).trans ((mul_le_mul_of_nonneg_left (e.total c a)
    (show 0 ≤ 4.2e6*L by positivity)).trans_eq (by ring))

end Doppler

end Einstein
end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel
