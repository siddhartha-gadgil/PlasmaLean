/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossCurrentStatic

/-! # Compensated derivatives along finite-speed currents -/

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

/-- The pointwise differential inequality after smoothing. There is
no support or sign condition on the potential. -/
def Direction (F : C(Space,Space)) (f : ℝ × Space → ℝ) :=
  ∀ t ∈ I, ∀ x : Space, ∀ r : ℝ, ∀ v : Space, ‖v‖ ≤ SI.light*r →
    0 ≤ fderiv ℝ f (t,x) (r,v) + ⟪F x,v⟫

theorem Evolution.lower (c : ContDiff ℝ ∞ f) (q : Direction F f)
    (ht : t ∈ I) (hs : s ∈ I) (e : Evolution D W A M ρ S J) :
    -Clock.value D (fixed (Cone.slice (Cone.clock f) t)) ρ s ≤ slope D (Cone.slice f t) J s + reading D J F s := by
  have z := e.law.density s hs
  have d := e.region.reg
  have u := e.region.sub
  rw [slope,reading,Clock.value,← integral_neg,← integral_add
    (e.law.toBalance.integrable_test d u hs (Cone.smooth c t)) (e.space F hs)]
  refine integral_mono_ae (Cone.integrable_mul d (Cone.smooth (Cone.smooth_clock c) t).continuous z.1
    (ae_restrict_of_ae_restrict_of_subset u z.2)).neg
    ((e.law.toBalance.integrable_test d u hs (Cone.smooth c t)).add (e.space F hs)) ?_
  filter_upwards [ae_restrict_of_ae_restrict_of_subset u (e.law.speed s hs)] with x m
  have l := q t ht x _ _ m
  rw [Cone.pair c] at l
  change -(Cone.slice (Cone.clock f) t x * ρ s x) ≤ _
  linarith only [l]

theorem error (d : Regular D) {k : Space → ℝ} (cg : Continuous g) (ck : Continuous k)
    (m : Measurable (ρ t)) (h : ∀ᵐ x ∂volume.restrict D, ‖ρ t x‖ ≤ M)
    {ε : ℝ} (b : ∀ x ∈ D, ‖g x-k x‖ ≤ ε) :
    ‖Clock.value D (fixed g) ρ t - Clock.value D (fixed k) ρ t‖ ≤ volume.real D * (ε*M) := by
  unfold Clock.value fixed
  rw [← integral_sub (Cone.integrable_mul d cg m h) (Cone.integrable_mul d ck m h)]
  have i := integrableOn_const (C:=ε*M) (d.bd.measure_lt_top (μ:=volume)).ne
  rw [← smul_eq_mul,← setIntegral_const]
  apply norm_integral_le_of_norm_le i
  filter_upwards [ae_restrict_mem d.op.measurableSet,h] with x hx r
  rw [← sub_mul,norm_mul]
  exact mul_le_mul (b x hx) r (norm_nonneg _) ((norm_nonneg _).trans (b x hx))

end Gross.Current

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
