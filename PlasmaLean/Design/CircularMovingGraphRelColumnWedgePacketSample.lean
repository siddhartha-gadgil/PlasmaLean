/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelColumnWedgePacketTime

/-! # From terminally truncated estimates to the smoothed cone law -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Column.Change
open Fields MeasureTheory Set Filter Topology Real Metric
open scoped ENNReal ContDiff

open Planar Flight Flight.Species Rel.Kernel Kernel.Local.Reaction
open scoped NNReal RealInnerProductSpace Convolution

namespace Wedge.Packet
open Remove

def sample (u : Cone.Box) (ρ : ℝ → ℝ) (χ : Cone.Tangent → ℝ) (t : ℝ) :=
  ∫ z, ρ z * ∫ x, χ x * u.val t z x

variable {T : ℝ} {u : Cone.Box} {ρ ψ : ℝ → ℝ} {χ : Cone.Tangent → ℝ}

theorem sample_meas (c : Cone.NormalTest T ρ) (k : Cone.TangentTest χ) (u : Cone.Box) :
    Measurable (sample u ρ χ) := by
  have e : Measurable (fun y : (ℝ × ℝ) × Cone.Tangent =>
      χ y.2 * u.val y.1.1 y.1.2 y.2) :=
    (k.1.continuous.measurable.comp measurable_snd).mul
      (u.meas.comp (measurable_fst.fst.prodMk (measurable_fst.snd.prodMk measurable_snd)))
  exact ((c.1.continuous.measurable.comp measurable_snd).mul
    e.stronglyMeasurable.integral_prod_right'.measurable).stronglyMeasurable.integral_prod_right'.measurable

theorem sample_pos (c : Cone.NormalTest T ρ) (k : Cone.TangentTest χ)
    (u : Cone.Box) (t : ℝ) : 0 ≤ sample u ρ χ t :=
  integral_nonneg fun z => mul_nonneg (c.2.2.1 z).1
    (integral_nonneg fun x => mul_nonneg (k.2.2 x).1 (u.nonneg t z x))

theorem sample_int (c : Cone.NormalTest T ρ) (k : Cone.TangentTest χ)
    (w : u.Wedge T) : IntegrableOn (sample u ρ χ) (Icc 0 T) := by
  refine (u.mass_integrable w).mono' (sample_meas c k u).aestronglyMeasurable ?_
  filter_upwards [u.wedge_bound w] with t ht
  rw [Real.norm_of_nonneg (sample_pos c k _ _)]
  refine integral_mono_of_nonneg (ae_of_all _ fun z => mul_nonneg (c.2.2.1 z).1
    (integral_nonneg fun x => mul_nonneg (k.2.2 x).1 (u.nonneg t z x))) ht.1 ?_
  filter_upwards with z
  refine (mul_le_of_le_one_left
    (integral_nonneg fun x => mul_nonneg (k.2.2 x).1 (u.nonneg t z x))
    (c.2.2.1 z).2).trans ?_
  exact integral_mono_of_nonneg
    (ae_of_all _ fun x => mul_nonneg (k.2.2 x).1 (u.nonneg t z x)) (u.integ t z)
    (ae_of_all _ fun x => mul_le_mul_of_nonneg_right (k.2.2 x).2.1 (u.nonneg t z x))

theorem trimmed_limit (c : Cone.NormalTest T ρ) (k : Cone.TangentTest χ)
    (w : u.Wedge T) (a : ContDiff ℝ ∞ ψ) :
    Tendsto (fun n => ∫ t in Icc 0 T, trimmed T ψ n t * sample u ρ χ t) atTop
      (𝓝 (∫ t in Icc 0 T, ψ t * sample u ρ χ t)) := by
  have b : IntegrableOn (fun t => ψ t * sample u ρ χ t) (Icc 0 T) :=
    IntegrableOn.continuousOn_mul a.continuous.continuousOn (sample_int c k w) isCompact_Icc
  refine tendsto_integral_of_dominated_convergence (fun t => ‖ψ t * sample u ρ χ t‖)
    (fun n => ((trim_smooth T a n).continuous.measurable.mul
      (sample_meas c k u)).aestronglyMeasurable) b.norm ?_ ?_
  · intro n
    filter_upwards with t
    rw [trimmed,mul_assoc,norm_mul,finish,Real.norm_of_nonneg (smoothTransition.nonneg _)]
    exact mul_le_of_le_one_left (norm_nonneg _) (smoothTransition.le_one _)
  have h : ∀ᵐ t ∂volume.restrict (Icc 0 T), t ∈ Ioo 0 T := by
    rw [← Measure.restrict_congr_set Ioo_ae_eq_Icc]
    exact ae_restrict_mem measurableSet_Ioo
  filter_upwards [h] with t ht
  have y := tendsto_natCast_atTop_atTop.atTop_mul_const (sub_pos.mpr ht.2)
  apply tendsto_const_nhds.congr'
  filter_upwards [y.eventually (eventually_ge_atTop 2)] with n hn
  have v : 1 ≤ ((n:ℝ)+1)*(T-t)-1 := by linarith [ht.2]
  rw [trimmed,finish,smoothTransition.one_of_one_le v,one_mul]

end Wedge.Packet
end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Column.Change
