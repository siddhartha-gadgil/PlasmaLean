/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelMeridianSharpHeatTraceColumn

/-! # Difference between a compact detector and the kinetic moment -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Bath.Burn Bath.Burn.Rel Rel.Mild CoilControl
open Rel.Kernel.Local.Reaction (Parameters)
open Rel.Transfer (Sensors)
open Fields MeasureTheory Set Filter Topology Metric Flight Flight.Species
open Pulse Cuts Real
open scoped RealInnerProductSpace Interval ContDiff NNReal
namespace Conduction.Transit.Heat.Signed

open Pulse Rel.Average Rel.Kernel Column.Change

variable {t u s h b R r z x y L a A K : ℝ}


open Bath Rel.Transfer Rel.Kernel.Local.Reaction Sample Transport MaxwellGroup PhaseMoment
variable {M N D J T ε : ℝ} {d : Calibrated} {par : Parameters}
    {f : ℝ → Space → Cell} {α : Fin 6 → ℝ} {i : Fin 6} {p X g : Space}
    {φ : Weight}

variable (v : FlowData f α) (pr : 0 < R)

theorem paired_zero (i : Fin 6) (t : ℝ) (x : Space) (F : Space → ℝ)
    (hx : x ∉ closedBall (0:Space) v.P) :
    (∫ p, v.profiles.f i t x p * F p ∂PhaseMoment.cap v.D) = 0 := by
  rw [←moment_eq v,v.traces.spatial t x hx]
  apply integral_eq_zero_of_ae
  filter_upwards [species_ae (Lp.coeFn_zero ℝ 1 Species.μ) i] with p h
  simp only [h,Pi.zero_apply,zero_mul]

theorem omission_difference (n : ℕ) (i : Fin 6) (x : Space) (t : ℝ) :
    ‖∫ p, v.profiles.f i t x p * normal (masses i) p *
      omitted n v.D (x 0) p ∂PhaseMoment.cap v.D‖ ≤ discarded v.M v.D n (x 0) := by
  rw [discarded,←integral_const_mul]
  apply norm_integral_le_of_norm_le ((omitted_int n v.D _).const_mul v.M)
  filter_upwards [f_bound v.profiles i t x] with p hp
  have d := (omitted_bounds n v.D (x 0) p).1
  rw [norm_mul,norm_mul,Real.norm_eq_abs (normal _ _),Real.norm_of_nonneg d]
  exact mul_le_mul_of_nonneg_right
    ((mul_le_of_le_one_right (norm_nonneg _) (normal_bound i p)).trans hp) d

theorem pointwise_difference (hR : v.P ≤ R) (pb : 0 < b)
    (pα : 0 < α i) (ht : t ∈ Icc (0:ℝ) 10) (n : ℕ) (x : Space) (z : ℝ) :
    ‖column f i t x * bell (b^2) (x 1-z) - ∫ p, v.profiles.f i t x p *
      probe (meridian pr v.D i n) t b z (masses i) (α i) (t,x,p) ∂PhaseMoment.cap v.D‖ ≤
      discarded v.M v.D n (x 0) * bell (b^2) (x 1-z) := by
  have k := bell_pos (by positivity : 0 < b^2) (x 1-z)
  by_cases hx : x ∈ closedBall (0:Space) v.P
  · let σ := meridian pr v.D i n
    have j := f_int v.profiles i t x
      ((probe_smooth σ pb (masses_pos i) pα t z).continuous.comp
        (show Continuous (fun p : Space => (t,x,p)) by fun_prop))
    simp only [Function.comp_def] at j
    have c := f_int v.profiles i t x (normal_smooth (masses_pos i)).continuous
    have e : column f i t x * bell (b^2) (x 1-z) -
        (∫ p, v.profiles.f i t x p *
          probe σ t b z (masses i) (α i) (t,x,p) ∂PhaseMoment.cap v.D) =
        (∫ p, v.profiles.f i t x p * normal (masses i) p *
          omitted n v.D (x 0) p ∂PhaseMoment.cap v.D) * bell (b^2) (x 1-z) := by
      rw [column_eq v,←integral_const_mul,←integral_mul_const,←integral_mul_const,
        ←integral_sub ((c.const_mul _).mul_const _) j]
      apply integral_congr_ae
      filter_upwards with p
      have l : Flux.cap pr x = 1 :=
        (Flux.cap pr).one_of_mem_closedBall (closedBall_subset_closedBall hR hx)
      simp only [σ,probe,clock ht |>.self_of_nhds,one_mul,packet,profile,variance,shift,sub_self,
        cubic_eq le_rfl,zero_pow (by norm_num : 3 ≠ 0),zero_mul,add_zero,omitted,meridian,l]
      ring
    rw [e,norm_mul,Real.norm_of_nonneg k.le]
    exact mul_le_mul_of_nonneg_right (omission_difference v n i x t) k.le
  rw [column_off v i t hx,paired_zero v i t x _ hx,zero_mul,sub_zero,norm_zero]
  exact mul_nonneg (discarded_nonneg v.pM _ _ _) k.le


end Conduction.Transit.Heat.Signed
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
