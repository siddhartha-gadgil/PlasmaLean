/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossConeProbe

/-! # Time increments tested against the later density -/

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

namespace Gross.Cone
open scoped Interval

variable {D W : Set Space} {M a b s t : ℝ} {ρ S : ℝ → Space → ℝ}
    {J : ℝ → Space → Space} {g k : Space → ℝ} {f : ℝ × Space → ℝ}


theorem difference (c : ContDiff ℝ ∞ f) (st : s < t)
    {δ : ℝ} (close : ∀ u ∈ Icc s t, ∀ x ∈ D, ‖slice (clock f) u x - slice (clock f) s x‖ ≤ δ)
    (x : Space) (hx : x ∈ D) :
    ‖slice f t x - slice f s x - (t-s)*slice (clock f) s x‖ ≤ (t-s)*δ := by
  have w : Differentiable ℝ (fun u : ℝ => f (u,x)) :=
    fun u => (clock_deriv c x u).differentiableAt
  obtain ⟨u,j,eq⟩ := exists_deriv_eq_slope _ st w.continuous.continuousOn w.differentiableOn
  rw [(clock_deriv c x u).deriv] at eq
  have e : slice f t x - slice f s x = (t-s)*slice (clock f) u x :=
    (div_eq_iff (sub_pos.mpr st).ne').mp eq.symm |>.trans (mul_comm _ _)
  rw [e,← mul_sub,norm_mul,Real.norm_of_nonneg (sub_nonneg.mpr st.le)]
  exact mul_le_mul_of_nonneg_left (close u (Ioo_subset_Icc_self j) x hx) (sub_nonneg.mpr st.le)

theorem increment (d : Regular D) (sub : D ⊆ W) (h : Balance W 10 M ρ S J)
    (q : Probe D a b f) (hs : s ∈ Icc a b) (ht : t ∈ Icc a b)
    (x : t ∈ I) (st : s < t)
    {δ : ℝ} (close : ∀ u ∈ Icc s t, ∀ x ∈ D, ‖slice (clock f) u x - slice (clock f) s x‖ ≤ δ) :
    (t-s)*testMass (slice (clock f) s) ρ t - (t-s)*(volume.real D*(δ*M)) ≤
      tested f ρ t - testMass (slice f s) ρ t := by
  have m := h.density t x
  have v := ae_restrict_of_ae_restrict_of_subset sub m.2
  have e : ‖tested f ρ t - testMass (slice f s) ρ t -
      (t-s)*testMass (slice (clock f) s) ρ t‖ ≤ volume.real D * ((t-s)*δ*M) := by
    rw [tested,restrict_test (q.inside t ht),restrict_test (q.inside s hs),restrict_test (q.rate s hs),
      ← integral_sub (integrable_mul d (smooth q.regular t).continuous m.1 v)
        (integrable_mul d (smooth q.regular s).continuous m.1 v),← integral_const_mul,
      ← integral_sub ((integrable_mul d (smooth q.regular t).continuous m.1 v).sub'
        (integrable_mul d (smooth q.regular s).continuous m.1 v))
        ((integrable_mul d (smooth (smooth_clock q.regular) s).continuous m.1 v).const_mul _),
      ← smul_eq_mul,← setIntegral_const]
    apply norm_integral_le_of_norm_le
      (integrableOn_const (C:=(t-s)*δ*M) (d.bd.measure_lt_top (μ:=volume)).ne)
    filter_upwards [ae_restrict_mem d.op.measurableSet,v] with y hy u
    have k := difference q.regular st close y hy
    rw [← mul_assoc,← sub_mul,← sub_mul,norm_mul]
    exact mul_le_mul k u (norm_nonneg _) ((norm_nonneg _).trans k)
  rw [Real.norm_eq_abs,abs_le] at e
  linarith only [e.1]

end Gross.Cone

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
