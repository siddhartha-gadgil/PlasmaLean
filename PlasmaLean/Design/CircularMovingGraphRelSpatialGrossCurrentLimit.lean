/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossCurrentMollify

/-! # Convergence of compensated probes on the compact window -/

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


variable {f : Field} {g : ℝ × Space → ℝ}

def bump (n : ℕ) : ContDiffBump (0 : ℝ × Space) :=
  ⟨1/(n+1)/2,1/(n+1),by positivity,half_lt_self (by positivity)⟩

theorem unit (n : ℕ) : (bump n).rOut ≤ 1 :=
  (div_le_one (by positivity : 0 < (n:ℝ)+1)).mpr (by simp)

theorem average_bound {B : ℝ}
    (h : ∀ z ∈ cthickening 1 K, ‖g z‖ ≤ B) (hx : x ∈ K) (n : ℕ) :
    ‖average (bump n) g x‖ ≤ B := by
  let w := (bump n).normed Measure.addHaar
  have i : Integrable w Measure.addHaar := (bump n).integrable_normed
  have a : (∫ p, w p * B ∂Measure.addHaar) = B := by
    rw [integral_mul_const,show (∫ p, w p ∂Measure.addHaar) = 1 from
      (bump n).integral_normed,one_mul]
  refine le_trans ?_ a.le
  change ‖∫ p, w p * g (x-p) ∂Measure.addHaar‖ ≤ _
  apply norm_integral_le_of_norm_le (i.mul_const _)
  filter_upwards with p
  by_cases q : w p = 0
  · simp [q]
  have j : dist (x-p) x ≤ 1 := by
    rw [dist_eq_norm,sub_right_comm,sub_self,zero_sub,norm_neg]
    exact (supports (bump n) p q).trans (unit n)
  have l : 0 ≤ w p := (bump n).nonneg_normed _
  rw [norm_mul,Real.norm_of_nonneg l]
  exact mul_le_mul_of_nonneg_left (h _ (mem_cthickening_of_dist_le _ _ _ _ hx j)) l

theorem tilt_limit (f : Field) (c : Continuous g) (x : ℝ × Space) :
    Tendsto (fun n => tilt (bump n) f g x) atTop (𝓝 (g x)) := by
  have h : Tendsto (fun n => (bump n).rOut) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have t : Tendsto (fun n => average (bump n) g x) atTop (𝓝 (g x)) :=
    ContDiffBump.convolution_tendsto_right_of_continuous h c x
  simpa only [tilt,mul_zero,zero_mul,add_zero] using
    t.add (((h.const_mul f.L).mul_const SI.light).mul_const x.1)

theorem paid_limit {D : Set Space} (d : Regular D) {μ : Measure (ℝ × Space)}
    (k : Held (Clock.box D) μ) (f : Field) (c : Continuous g) :
    Tendsto (fun n => ∫ z, tilt (bump n) f g z ∂μ) atTop (𝓝 (∫ z, g z ∂μ)) := by
  let := k.finite
  obtain ⟨B,h⟩ := ((box_compact d).cthickening (r:=1)).exists_bound_of_continuousOn c.continuousOn
  apply tendsto_integral_of_dominated_convergence (fun _ => B + f.L*SI.light*10)
    _ (integrable_const _)
  · intro n
    filter_upwards [k.support] with x hx
    have u : x.1 ∈ I := hx.1
    refine (norm_add_le _ _).trans (add_le_add (average_bound h hx n) ?_)
    have a := mul_le_of_le_one_right f.pos (unit n)
    have p := (bump n).rOut_pos.le
    rw [Real.norm_of_nonneg (mul_nonneg
      (mul_nonneg (mul_nonneg f.pos p) light_pos.le) u.1)]
    exact mul_le_mul (mul_le_mul_of_nonneg_right a light_pos.le) u.2 u.1
      (mul_nonneg f.pos light_pos.le)
  · exact ae_of_all _ (tilt_limit f c)
  intro n
  have a : ContDiff ℝ ∞ (average (bump n) g) :=
    (bump n).hasCompactSupport_normed.contDiff_convolution_left
      (ContinuousLinearMap.lsmul ℝ ℝ (E:=ℝ)) (bump n).contDiff_normed c.locallyIntegrable
  exact (a.continuous.add (continuous_const.mul continuous_fst)).aestronglyMeasurable

end Gross.Current

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
