/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialStabilityFineCube

/-! # Uniform time regularity under a common boundary bound -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric

open Bath.Burn Bath.Burn.Rel Rel.Mild CoilControl
open Fields MeasureTheory Set Filter Topology Metric MaxwellGroup Flight Flight.Species RelJump
open Average (Spacetime)
open Rel.Kernel.Local.Reaction (Parameters)
open Rel.Transfer (Sensors)
open scoped NNReal ENNReal RealInnerProductSpace ContDiff
open Pulse.Discrepancy.Exterior Pulse.Exterior RelBackground Column
open Pulse.Discrepancy Pulse.Transport Column.Sheet Planar
open PlanarCap Rel.Kernel.Local.Reaction
open Pulse.Discrepancy.Comparison Column.Change
open Pulse.Discrepancy.Rays

open Pulse SheetRun
namespace Stability

open Cuts
open Bath.Burn.Retain
namespace Balancing


variable {D W : Set Space} {M C : ℝ} {ρ S : ℝ → Space → ℝ} {J : ℝ → Space → Space}

/-- This quantitative form of the cut test uses the given common
tube coefficient, so that the bound is preserved under refinement. -/
private theorem cut_tests_bound (d : Tube D C) (r : Regular D) :
    ∀ t ∈ Ioc (0:ℝ) 1,
      ∃ g : Space → ℝ, ContDiff ℝ ∞ g ∧ HasCompactSupport g ∧ tsupport g ⊆ D ∧
      (∀ x, g x ∈ Icc (0:ℝ) 1) ∧
      (∫ x in D, ‖fderiv ℝ g x‖) ≤ 4*C ∧ (∫ x in D, |1-g x|) ≤ C*t := by
  have p := d.nonneg
  have h := d.layer
  intro t ht
  obtain ⟨g,c,k,s,b,d,q⟩ := inner_test r ht.1
  let V := thickening t (frontier D)
  have v : MeasurableSet V := isOpen_thickening.measurableSet
  have m := (h _ ht).trans_lt ENNReal.ofReal_lt_top
  have w : volume.real V ≤ C*t := by
    have e := ENNReal.toReal_mono ENNReal.ofReal_ne_top (h _ ht)
    rwa [ENNReal.toReal_ofReal (mul_nonneg p ht.1.le)] at e
  refine ⟨g,c,k,s,b,?_,?_⟩
  · have a := (c.continuous_fderiv (by simp)).norm
    have y := ((integrable_indicator_iff v).mpr (integrableOn_const (C := 4/t) m.ne))
    refine (integral_mono_ae ((a.continuousOn.integrableOn_compact
      r.bd.isCompact_closure).mono_set subset_closure) (y.mono_measure Measure.restrict_le_self) ?_).trans ?_
    · filter_upwards [ae_restrict_mem r.op.measurableSet] with x hx
      by_cases j : x ∈ V
      · rw [indicator_of_mem j]
        exact d x
      rw [indicator_of_notMem j,(q x hx j).fderiv_eq]
      simp
    have pt := ht.1
    refine (setIntegral_le_integral y (ae_of_all _ (fun _ =>
      indicator_nonneg (fun _ _ => by positivity) _))).trans ?_
    rw [integral_indicator v,setIntegral_const,smul_eq_mul]
    exact (mul_le_mul_of_nonneg_right w (by positivity : 0 ≤ 4/t)).trans_eq (by field_simp)
  have y := ((integrable_indicator_iff v).mpr (integrableOn_const (C := (1:ℝ)) m.ne))
  refine (integral_mono_ae (((continuous_const.sub c.continuous).abs.continuousOn.integrableOn_compact
    r.bd.isCompact_closure).mono_set subset_closure) (y.mono_measure Measure.restrict_le_self) ?_).trans ?_
  · filter_upwards [ae_restrict_mem r.op.measurableSet] with x hx
    simp only [Pi.sub_apply]
    by_cases j : x ∈ V
    · rw [indicator_of_mem j,abs_of_nonneg (sub_nonneg.mpr (b x).2)]
      exact sub_le_self _ (b x).1
    rw [indicator_of_notMem j,(q x hx j).self_of_nhds]
    simp
  refine (setIntegral_le_integral y (ae_of_all _ (fun _ =>
    indicator_nonneg (fun _ _ => by positivity) _))).trans ?_
  rwa [integral_indicator v,setIntegral_const,smul_eq_mul,mul_one]


theorem export_bound (b : Tube D C) (h : Balance W 10 M ρ S J) (d : Regular D) (sub : D ⊆ W) :
    ∀ t ∈ Retain.I, ∀ s ∈ Retain.I,
      |exported D ρ S t - exported D ρ S s| ≤ M*(4*C)*|t-s| := by
  have a := cut_tests_bound b d
  have pm := h.pos
  intro t ht s hs
  let A := (2+|t-s|)*M*C
  have lim : Tendsto (fun r : ℝ => A*r + M*(4*C)*|t-s|) (𝓝[>] 0)
      (𝓝 (M*(4*C)*|t-s|)) := by
    have c : Continuous (fun r : ℝ => A*r + M*(4*C)*|t-s|) := by fun_prop
    simpa using (c.continuousAt (x := 0)).tendsto.mono_left
      (nhdsWithin_le_nhds (s := Ioi (0:ℝ)))
  refine ge_of_tendsto lim ?_
  filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with r hr
  obtain ⟨g,c,k,u,v,z,w⟩ := a r hr
  have e := (h.approx d sub c k u v hs ht).trans
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left w pm) (by positivity))
  have b := intervalIntegral.norm_integral_le_of_norm_le_const (f := testFlux g J)
    (a := s) (b := t) (C := M*(4*C)) (by
      intro x hx
      have m := uIcc_subset_Icc hs ht (Ioc_subset_Icc_self hx)
      exact (flux_bound d ((h.flux _ m).filter_mono (ae_mono (Measure.restrict_mono sub le_rfl)))
        c u).trans (mul_le_mul_of_nonneg_left z pm))
  rw [Real.norm_eq_abs] at b
  dsimp only [A]
  rw [abs_le] at b e ⊢
  constructor <;> linarith



theorem measured_bound (h : Tube D C) (d : Regular D) (sub : D ⊆ W) (b : Balance W 10 M ρ S J) :
    ∀ t ∈ Retain.I, ∀ s ∈ Retain.I,
      |mass D ρ t - mass D ρ s| ≤ (M*(4*C)+volume.real D*M)*|t-s| := by
  intro t ht s hs
  have q := export_bound h b d sub t ht s hs
  have h := intervalIntegral.norm_integral_le_of_norm_le_const
    (f := mass D S) (a := s) (b := t) (C := volume.real D * M) (by
      intro x hx
      have y := uIcc_subset_Icc hs ht (Ioc_subset_Icc_self hx)
      have j := (b.source x y).filter_mono (ae_mono (Measure.restrict_mono sub le_rfl))
      have i := norm_integral_le_of_norm_le (integrableOn_const (C := M)
        (d.bd.measure_lt_top (μ := volume)).ne) j
      simpa only [mass,setIntegral_const,smul_eq_mul] using i)
  have e := intervalIntegral.integral_add_adjacent_intervals
    (b.source_int d sub (by norm_num : (0:ℝ) ∈ Retain.I) hs) (b.source_int d sub hs ht)
  rw [Real.norm_eq_abs] at h
  unfold exported at q
  rw [abs_le] at h q ⊢
  constructor <;> linarith


end Balancing

end Stability

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
