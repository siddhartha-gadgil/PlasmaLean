/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelColumnWedgeRemoveCut

/-! # Force cost on a shrinking momentum ball -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Column.Change
open Fields MeasureTheory Set Filter Topology Real Metric
open scoped ENNReal ContDiff

open Planar Flight Flight.Species Rel.Kernel Kernel.Local.Reaction
open scoped NNReal RealInnerProductSpace Convolution

namespace Wedge.Remove

abbrev Domain := ℝ × Flight.Point

def region (T : ℝ) (K : Set Space) : Measure Domain :=
  (volume.restrict (Ioc 0 T)).prod ((volume.restrict K).prod volume)

def cost (b : ℝ) (z : Domain) := ‖fderiv ℝ (χ b) z.2.2‖

variable {T b : ℝ} {K : Set Space}

theorem ae_momentum (T : ℝ) (K : Set Space) :
    ∀ᵐ z ∂region T K, z.2.2 ≠ 0 :=
  Measure.quasiMeasurePreserving_snd.ae
    (Measure.quasiMeasurePreserving_snd.ae (show ∀ᵐ p : Space, p ≠ 0 by simp [ae_iff]))

theorem slope_mass :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ b : ℝ, 0 < b →
      Integrable (fun p => ‖fderiv ℝ (χ b) p‖) ∧
      (∫ p, ‖fderiv ℝ (χ b) p‖) ≤ D*b^2 := by
  obtain ⟨C,c,d⟩ := Radial.bound
  refine ⟨8*volume.real (ball (0:Space) 1)*C,by positivity,fun b l => ?_⟩
  let g := (closedBall (0:Space) (2*b)).indicator fun _ => C/b
  have ig : Integrable g :=
    (integrable_indicator_iff measurableSet_closedBall).2
      (integrableOn_const (measure_closedBall_lt_top.ne))
  have u (p : Space) : ‖fderiv ℝ (χ b) p‖ ≤ g p := by
    by_cases h : p ∈ closedBall (0:Space) (2*b)
    · rw [show g p = C/b from indicator_of_mem h _]
      exact slope c d l p
    · have p' : 2*b < ‖p‖ := by simpa [mem_closedBall] using h
      rw [slope_off l p',norm_zero,show g p = 0 from indicator_of_notMem h _]
  have i := ig.mono'
    (((smooth l).continuous_fderiv (by simp)).aestronglyMeasurable)
    (ae_of_all _ u)
  refine ⟨i.norm,(integral_mono i.norm ig u).trans ?_⟩
  unfold g
  rw [integral_indicator measurableSet_closedBall,setIntegral_const,smul_eq_mul,
    Measure.addHaar_real_closedBall volume _ (by positivity),
    show Module.finrank ℝ Space = 3 by simp [Space]]
  exact le_of_eq (by field_simp; ring)

theorem region_slope (T : ℝ) (k : IsCompact K) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ b : ℝ, 0 < b →
      Integrable (cost b) (region T K) ∧ (∫ z, cost b z ∂region T K) ≤ D*b^2 := by
  obtain ⟨C,c,d⟩ := slope_mass
  let u := volume.restrict (Ioc 0 T)
  let v := volume.restrict K
  have : IsFiniteMeasure v := isFiniteMeasure_restrict.2 k.measure_ne_top
  refine ⟨u.real univ * (v.real univ * C),by positivity,fun b l =>
    ⟨(((d b l).1.comp_snd v).comp_snd u),?_⟩⟩
  unfold region cost
  rw [integral_fun_snd (fun z : Flight.Point => ‖fderiv ℝ (χ b) z.2‖),
    integral_fun_snd (fun p => ‖fderiv ℝ (χ b) p‖),smul_eq_mul,smul_eq_mul,
    mul_assoc (u.real _),mul_assoc (v.real _)]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (d b l).2 measureReal_nonneg) measureReal_nonneg

end Wedge.Remove
end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Column.Change
