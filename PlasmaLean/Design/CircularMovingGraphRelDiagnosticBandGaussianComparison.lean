/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelDiagnosticBandGaussianPass

/-! # Gaussian energy errors permit discrimination with additive background -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Bath.Burn Bath.Burn.Rel Rel.Mild CoilControl
open Rel.Kernel.Local.Reaction (Parameters)
open Rel.Transfer (Sensors)
open Fields MeasureTheory Set Filter Topology Metric Flight Flight.Species
open Pulse Cuts PhaseData
open Burn.Operating hiding I Layer SpatialLedger SpatialErrors
open Spatial Stress Forms Contract Design.RationalStellarator PolynomialField
open Rel.Kernel Vacuum Bath.Burn.Retain MeteredRun
open scoped NNReal RealInnerProductSpace
open MaxwellGroup Column

open scoped ContDiff ENNReal
namespace Dilute

open Rel.Transfer Rel.Kernel.Local Rel.Kernel.Local.Reaction
open PlasmaLean.Circular.Construction.Flow.Persist.Burn
open Real

namespace Diagnostic

open ReactionLaw PlasmaLean.Contract

namespace BandPass


theorem gaussian_leak {s : ℝ} (p : 0 < s) (m : s ≤ 100) :
    Leakage 0.00004 (gaussian s ∘ shellK Collision.A) := by
  refine ⟨(gaussian_continuous _).measurable.comp (kinetic_meas _),
    fun _ => gaussian_range p _,?_,?_⟩
  · intro v h
    rw [Function.comp_apply,gaussian_value p]
    refine le_trans (setIntegral_mono_set normal_int.integrableOn
      (ae_of_all _ normal_nonneg) ?_)
      ((right_tail (by norm_num : (0:ℝ) < 4)).trans normal_two_four.2.le)
    filter_upwards with x hx
    apply lt_of_le_of_lt _ hx.1
    rw [le_div_iff₀ p]
    linarith only [h.2,m]
  intro v h
  rw [Function.comp_apply,gaussian_value p]
  refine le_trans (setIntegral_mono_set normal_int.integrableOn
    (ae_of_all _ normal_nonneg) ?_)
    ((left_tail (by norm_num : (0:ℝ) < 4)).trans normal_two_four.2.le)
  filter_upwards with x hx
  apply le_trans hx.2
  rw [div_le_iff₀ p]
  linarith only [h.1,m]

variable {τ b c a ρ H h δ e Bmax η minD Z F t : ℝ} {d : Device τ b}
    {x : Zone d.a c 1} {y : Zone d.a c 0.9} {α : Fin 6 → ℝ} {draw : ℝ≥0}
    {w : Sample d x y a α draw} {D : Set Space}


/-- Use the count in the measured 500–1300 keV band. At the
reference clock the two measured durations are separated by at
least three milliseconds, even with the specified instrument errors. -/
theorem gaussian_comparison (s : Whole w ρ H h δ e Bmax η minD Z F)
    (m : MeasurableSet D) (sub : D ⊆ shielded d w.Λ (a^2)) (pos : 0 < volume.real D)
    {σ j : ℝ} (p : σ ∈ Icc (0.1:ℝ) 1.8) (cj : j ∈ Icc 300 700)
    (u : t/a^2 ∈ Icc (2:ℝ) 10)
    {r : ℝ} (r₀ : 0 < r) (r₁ : r ≤ 100) :
    let q := gaussian r
    let k := a^2
    let f := ReactionLaw.distribution k w.run.cells t
    let S := ∫ z in D, production k d.a.p w.P (f z)
    let N := ∫ z in D, detected (q ∘ shellK Collision.A) (f z)
    let M := ∫ z in D, detector d x y w.Λ k t σ j q z
    0 < S ∧ N ≤ 0.0005*k*S ∧ 0.117*k*σ*S < M ∧
      (∀ Y R, Instrument k S N Y R → Y/R < 0.004*k) ∧
      (∀ Y R, Instrument k S M Y R → 0.007*k < Y/R) :=
  distinguish s m sub pos p cj u (gaussian_leak r₀ r₁) (gaussian_pass r₀ r₁)

end BandPass

end Diagnostic

end Dilute
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
