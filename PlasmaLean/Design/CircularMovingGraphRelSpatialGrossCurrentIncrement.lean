/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossCurrentDirection

/-! # Lower increments of a moving potential at a fixed observation time -/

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
open scoped ContDiff ENNReal

namespace Gross.Current
open scoped Interval
open Gross.Clock Gross.Cone

variable {K : Set (ℝ × Space)} {x y z : ℝ × Space}

variable {D W A : Set Space} {M a b s t : ℝ} {ρ S : ℝ → Space → ℝ}
    {J : ℝ → Space → Space} {g : Space → ℝ}


variable (e : Evolution D W A M ρ S J)
variable {f : ℝ × Space → ℝ} {F : C(Space,Space)}

include e

theorem Evolution.increment (c : ContDiff ℝ ∞ f) (x : t ∈ I) (st : s < t)
    {δ : ℝ} (close : ∀ u ∈ Icc s t, ∀ x ∈ D, ‖Cone.slice (Cone.clock f) u x - Cone.slice (Cone.clock f) s x‖ ≤ δ) :
    (t-s)*Clock.value D (fixed (Cone.slice (Cone.clock f) s)) ρ t - (t-s)*(volume.real D*(δ*M)) ≤
      Clock.value D f ρ t - Clock.value D (fixed (Cone.slice f s)) ρ t := by
  have d := e.region.reg
  have m := e.law.density t x
  have v := ae_restrict_of_ae_restrict_of_subset e.region.sub m.2
  have u : ‖Clock.value D f ρ t - Clock.value D (fixed (Cone.slice f s)) ρ t -
      (t-s)*Clock.value D (fixed (Cone.slice (Cone.clock f) s)) ρ t‖ ≤ volume.real D * ((t-s)*δ*M) := by
    change ‖(∫ x in D, Cone.slice f t x * ρ t x) - (∫ x in D, Cone.slice f s x * ρ t x) -
      (t-s)*(∫ x in D, Cone.slice (Cone.clock f) s x * ρ t x)‖ ≤ _
    rw [← integral_sub (Cone.integrable_mul d (Cone.smooth c t).continuous m.1 v)
        (Cone.integrable_mul d (Cone.smooth c s).continuous m.1 v),← integral_const_mul,
      ← integral_sub ((Cone.integrable_mul d (Cone.smooth c t).continuous m.1 v).sub'
        (Cone.integrable_mul d (Cone.smooth c s).continuous m.1 v))
        ((Cone.integrable_mul d (Cone.smooth (Cone.smooth_clock c) s).continuous m.1 v).const_mul _),
      ← smul_eq_mul,← setIntegral_const]
    apply norm_integral_le_of_norm_le
      (integrableOn_const (C:=(t-s)*δ*M) (d.bd.measure_lt_top (μ:=volume)).ne)
    filter_upwards [ae_restrict_mem d.op.measurableSet,v] with y hy a
    have k := Cone.difference c st close y hy
    rw [← mul_assoc,← sub_mul,← sub_mul,norm_mul]
    exact mul_le_mul k a (norm_nonneg _) ((norm_nonneg _).trans k)
  rw [Real.norm_eq_abs,abs_le] at u
  linarith only [u.1]

end Gross.Current

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
