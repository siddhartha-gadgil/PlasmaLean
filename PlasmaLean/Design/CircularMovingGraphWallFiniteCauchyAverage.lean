/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteCauchyEmbedding

/-! # Two uniform estimates on the centered spatial difference -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Hyperbolic

open Fields Vacuum MeasureTheory Filter Metric Set Topology
open scoped ContDiff

variable {f : Space → ℝ} {h : ℝ} (a : Fin 3) (x : Space)

theorem mid_integral (c : ContDiff ℝ ∞ f) (p : 0 < h) :
    (∫ t in Ioc (-h) h, dx a f (x + t • coordVec a)) =
      (2*h) * centered h a f x := by
  have e := segment a x c (-h) h
  rw [intervalIntegral.integral_of_le (by linarith),neg_smul,←sub_eq_add_neg] at e
  rw [e,centered,mul_div_cancel₀ _ (by positivity)]

private theorem length (p : 0 < h) :
    volume.real (Ioc (-h) h) = 2*h := by
  rw [Measure.real,Real.volume_Ioc,ENNReal.toReal_ofReal (by linarith)]
  ring

theorem centered_sup (c : ContDiff ℝ ∞ f) (p : 0 < h)
    {B : ℝ} (hB : ∀ x, |dx a f x| ≤ B) :
    |centered h a f x| ≤ B := by
  have b := norm_setIntegral_le_of_norm_le_const (f:=fun t => dx a f (x + t • coordVec a))
    (measure_Ioc_lt_top (μ:=volume) (a:=-h) (b:=h)) (C:=B)
    (fun t _ => by rw [Real.norm_eq_abs]; exact hB _)
  rw [mid_integral a x c p,length p,Real.norm_eq_abs,abs_mul,
    abs_of_pos (show 0 < 2*h by positivity),mul_comm B] at b
  exact le_of_mul_le_mul_left b (by positivity)

theorem centered_sq (c : ContDiff ℝ ∞ f) (p : 0 < h) :
    2*h * centered h a f x ^ 2 ≤ ∫ t in Ioc (-h) h, dx a f (x + t • coordVec a)^2 := by
  let g := fun t : ℝ => dx a f (x + t • coordVec a)
  let d := centered h a f x
  have cg : Continuous g :=
    (smooth_dx a c).continuous.comp (continuous_const.add (continuous_id.smul continuous_const))
  have l := (cg.integrableOn_Icc (μ:=volume) (a := -h) (b := h)).mono_set Ioc_subset_Icc_self
  have m := ((cg.pow 2).integrableOn_Icc (μ:=volume) (a := -h) (b := h)).mono_set Ioc_subset_Icc_self
  have n : IntegrableOn (fun _ : ℝ => d^2) (Ioc (-h) h) := integrableOn_const
    measure_Ioc_lt_top.ne
  have q : (∫ t in Ioc (-h) h, 2*d * g t - d^2) ≤ ∫ t in Ioc (-h) h, g t ^ 2 := by
    exact integral_mono ((l.const_mul _).sub n) m
      (fun t => by change 2*d*g t-d^2 ≤ g t ^ 2; linarith only [sq_nonneg (d - g t)])
  rw [integral_sub (l.const_mul _) n,integral_const_mul,setIntegral_const,length p,
    smul_eq_mul,show (∫ t in Ioc (-h) h, g t) = 2*h*d from mid_integral a x c p] at q
  exact le_trans (le_of_eq (by unfold d; ring)) q


end PlasmaLean.Circular.Construction.Flow.Persist.Hyperbolic
