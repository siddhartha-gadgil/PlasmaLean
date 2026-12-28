/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelAnnuliWave
public import PlasmaLean.Design.CircularMovingGraphMaxwellKirchhoffBound
public import PlasmaLean.Design.CircularMovingGraphRelSpatialStabilityPeakMeters

/-! # Retaining the prescribed wave coefficient in the cone comparison -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist.GraphMetric
open PhaseData Frequency CoilControl CoilControl.SmoothBoundary CurvedFace
open scoped RealInnerProductSpace ContDiff
open Fields.QSRank


open Burn.Operating Bath.Burn
open Bath.Burn.Rel.Kernel



open Rel.Flight.Species Rel.Mild RelBackground MaxwellGroup
open Metric
namespace Sheet
open Stress
open scoped Classical

open MaxwellGroup
open MaxwellGroup.Kirchhoff Bath.Burn.Rel.Flight.Species

open ConeGeometry
open scoped ENNReal

variable {F : Plane → Space} {S C : ℝ}

theorem cone_bound_uniform (c : ContDiff ℝ 2 F) (e : UniformM7 F S C) :
    ∀ᶠ L : ℝ in atTop, ∀ a : Space → ℝ≥0∞,
      Measurable a → (∫⁻ x, a x) = 1 → ∀ᵐ t ∂volume.restrict (Ioc 0 S),
      ENNReal.ofReal t * traceCost (L • F) a t ≤ ENNReal.ofReal C := by
  filter_upwards [e] with L h a d mass
  have l : ContDiff ℝ 2 (L • F) := contDiff_const.smul c
  apply ae_le_of_forall_setLIntegral_le_of_sigmaFinite
    (f := fun t => ENNReal.ofReal t * traceCost (L • F) a t)
    (g := fun _ => ENNReal.ofReal C) (measurable_id.ennreal_ofReal.mul (trace_meas l d))
  intro D md _
  let R := D ∩ Ioc 0 S
  have mr : MeasurableSet R := md.inter measurableSet_Ioc
  have sub : R ⊆ Ioi 0 := fun _ x => x.2.1
  let φ : ℝ → ℝ≥0∞ := R.indicator 1
  have m : Measurable φ := measurable_one.indicator mr
  have z : ∀ t ∉ Ioc 0 S, φ t = 0 := fun t ht =>
    indicator_of_notMem (show t ∉ R from fun y => ht y.2) _
  have j := cone_eq l m d z
  have eq (t : ℝ) : ENNReal.ofReal t * φ t * traceCost (L • F) a t =
      R.indicator (fun s => ENNReal.ofReal s * traceCost (L • F) a s) t := by
    by_cases w : t ∈ R <;> simp [φ,w]
  simp_rw [eq] at j
  rw [lintegral_indicator mr,Measure.restrict_restrict mr,inter_eq_left.mpr sub] at j
  rw [Measure.restrict_restrict md,j,setLIntegral_const]
  have b := (lintegral_mono_set (μ:=volume) (f:=φ) (subset_univ (Ioc 0 S))).trans
    (show (∫⁻ x in univ, φ x) ≤ volume R by rw [setLIntegral_univ]; exact (lintegral_indicator_one mr).le)
  refine (lintegral_mono (fun x => mul_le_mul_left ((h x φ).trans
    (mul_le_mul_right b (ENNReal.ofReal C))) (a x))).trans ?_
  rw [lintegral_const_mul _ d,mass,mul_one]

end Sheet
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
