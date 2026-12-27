/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphCutSILocality

/-! # Uniform bounds from the density and physical speed caps -/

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
namespace Cuts

open Metric PhaseMoment Bath.Burn.Retain
open Bath.Burn Bath.Burn.Rel
namespace SI


open Bath.Burn.Rel.Kernel

variable {W A O E bad : Set Space} {a : Preparation} {c N t R : ℝ} {x : Space}
  {z : Zone a c 1} {w : Zone a c 0.9}

namespace System
variable {s : System W} {p : Powers}

theorem scale_sq (i : Fin 4) (v : Space) :
    (s.u i).rawWeight (mass i) v = ‖scale i • (s.u i).V v‖^2 := by
  rw [Capped.rawWeight,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs,scale,
    Real.sq_sqrt (div_nonneg (mass_pos i).le (by norm_num))]

theorem raw_limit (s : System W) (i : Fin 4) (t : ℝ) (x : Space) :
    ‖s.meter.raw i t x‖ ≤ s.maxCount*maxSpeed^2 := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (s.counts i t x) (sq_nonneg _))
  change ‖(s.u i).raw (mass i) t x‖ ≤ (s.u i).number t x * _
  unfold Capped.raw Capped.number Capped.moment PhaseMoment.mean
  rw [← integral_mul_const]
  apply norm_integral_le_of_norm_le
    ((((s.u i).parts (h := fun _ => 1) contDiff_const).slice t x).mul_const _)
  filter_upwards [(s.u i).bd t x] with v b
  rw [part,part,one_mul,scale_sq,Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) b.1.1),mul_comm]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (s.speed_bound _ _) _) b.1.1

theorem raw_meas (s : System W) (i : Fin 4) (t : ℝ) :
    Measurable (s.meter.raw i t) :=
  ((s.u i).parts ((s.u i).raw_smooth (mass i))).meas_mean.comp
    ((measurable_const (a := t)).prodMk measurable_id)

theorem count_meas (s : System W) (i : Fin 4) (t : ℝ) :
    Measurable ((s.u i).number t) :=
  ((s.u i).parts (h := fun _ => 1) contDiff_const).meas_mean.comp
    ((measurable_const (a := t)).prodMk measurable_id)

theorem count_limit (s : System W) (i : Fin 4) (t : ℝ) (x : Space) :
    ‖(s.u i).number t x‖ ≤ s.maxCount := by
  have e : 0 ≤ (s.u i).number t x := by rw [phase_number]; exact measureReal_nonneg
  rw [Real.norm_of_nonneg e]
  exact s.counts i t x

theorem sum_limit (s : System W) (t : ℝ) (x : Space) :
    ‖∑ i, s.meter.raw i t x‖ ≤ 4*s.maxCount*maxSpeed^2 := by
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun i _ => s.raw_limit i t x).trans ?_)
  simp
  exact le_of_eq (by ring)

def profileLimit (H : ℝ) :=
  max (H / 10^20) (max (‖√(2/(3*Fusion.keV)) / 10^20‖ * (H*maxSpeed))
    (‖2/(3*Fusion.keV) / 10^20‖ * (H*maxSpeed^2)))

theorem profile_bound {M H : ℝ} (sub : E ⊆ W) (size : s.maxCount ≤ H)
    (m : profileLimit H ≤ M) (h : t ∈ I) (i : PulseSpecies) :
    MomentBound (s.meter.profile t i) E M := by
  let j := position i
  obtain ⟨a,b,d⟩ := show H/10^20 ≤ M ∧
      ‖√(2/(3*Fusion.keV)) / 10^20‖ * (H*maxSpeed) ≤ M ∧
      ‖2/(3*Fusion.keV) / 10^20‖ * (H*maxSpeed^2) ≤ M from by
    simpa only [profileLimit,max_le_iff] using m
  have q := s.measured j
  refine ⟨(s.count_meas j t).div_const _,(measurable_const
      (a := √(2/(3*Fusion.keV)) / 10^20)).smul (q.measurable t h),
    (measurable_const (a := 2/(3*Fusion.keV) / 10^20)).mul (s.raw_meas j t),?_⟩
  filter_upwards [ae_mono (Measure.restrict_mono sub le_rfl) (q.limit t h)] with x hx
  dsimp only [Thermal.profile]
  refine ⟨?_,?_,?_⟩
  · rw [norm_div,Real.norm_of_nonneg hx.1,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 10^20)]
    exact (div_le_div_of_nonneg_right ((s.counts j t x).trans size) (by norm_num)).trans a
  · rw [norm_smul]
    exact le_trans (mul_le_mul_of_nonneg_left (hx.2.trans
      (mul_le_mul_of_nonneg_right ((s.counts j t x).trans size) speed_pos)) (norm_nonneg _)) b
  rw [norm_mul]
  exact le_trans (mul_le_mul_of_nonneg_left ((s.raw_limit j t x).trans
    (mul_le_mul_of_nonneg_right size (sq_nonneg _))) (norm_nonneg _)) d

end System

end SI
end Cuts
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
