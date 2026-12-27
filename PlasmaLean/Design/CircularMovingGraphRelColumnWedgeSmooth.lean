/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import TauCeti.Analysis.Sobolev.Mollification.Lipschitz
public import TauCeti.MeasureTheory.Function.Lp.ApproximateIdentity.Basic
public import PlasmaLean.Design.CircularMovingGraphRelColumnWedgeField

/-! # Smooth approximations with locally convergent derivatives -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Column.Change
open Fields MeasureTheory Set Filter Topology Real Metric
open scoped ENNReal ContDiff

open Planar Flight Flight.Species Rel.Kernel Kernel.Local.Reaction
open scoped NNReal RealInnerProductSpace Convolution

namespace Wedge

local instance : (volume : Measure (ℝ × ℝ)).IsAddHaarMeasure := by
  change ((volume : Measure ℝ).prod (volume : Measure ℝ)).IsAddHaarMeasure
  infer_instance

variable {h : ℝ} {K : ℝ≥0} {U : ℝ × ℝ → Space}

/-- Positive radii are unchanged. At nonpositive scales the bump is unused. -/
def kernel (h : ℝ) : ContDiffBump (0:ℝ × ℝ) :=
  if p : 0 < h then ⟨h/2,h,half_pos p,half_lt_self p⟩ else
    ⟨1/2,1,by norm_num,by norm_num⟩

theorem radius (p : 0 < h) : (kernel h).rOut = h := by simp [kernel,p]

def blur (U : ℝ × ℝ → Space) (h : ℝ) :=
  if 0 < h then (kernel h).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ,volume] U
  else U

@[simp] theorem blur_zero (U : ℝ × ℝ → Space) : blur U 0 = U := ite_eq_right (lt_irrefl _)

theorem blur_smooth (l : LipschitzWith K U) (p : 0 < h) : ContDiff ℝ ∞ (blur U h) := by
  rw [blur,ite_eq_left p]
  exact (kernel h).contDiff_normed_convolution l.continuous.locallyIntegrable

theorem blur_lipschitz (l : LipschitzWith K U) (h : ℝ) : LipschitzWith K (blur U h) := by
  unfold blur
  split
  · exact l.normed_convolution _
  exact l

theorem blur_error (l : LipschitzWith K U) (p : 0 ≤ h) (x : ℝ × ℝ) :
    ‖U x - blur U h x‖ ≤ K * h := by
  rcases p.eq_or_lt with z|j
  · simp [← z]
  rw [blur,ite_eq_left j,← dist_eq_norm,dist_comm]
  exact (l.dist_normed_convolution_le (kernel h) x).trans_eq (by rw [radius j])

theorem blur_uniform (l : LipschitzWith K U) :
    TendstoUniformly (blur U) U (𝓝[>] 0) := by
  apply Metric.tendstoUniformly_iff.mpr
  intro ε p
  have a : Tendsto (fun h : ℝ => (K:ℝ) * h) (𝓝[>] 0) (𝓝 0) := by
    have t : Continuous (fun h : ℝ => (K:ℝ) * h) := continuous_const.mul continuous_id
    simpa using (t.tendsto 0).mono_left (nhdsWithin_le_nhds (s:=Ioi (0:ℝ)))
  filter_upwards [self_mem_nhdsWithin,a.eventually (gt_mem_nhds p)] with h hh b x
  rw [dist_eq_norm]
  exact (blur_error l (le_of_lt hh) x).trans_lt b

/-- Local L¹ convergence of the full spacetime derivative along the
original net of positive scales, by Tau Ceti's convolution identity. -/
theorem blur_gradient (l : LipschitzWith K U) {S : Set (ℝ × ℝ)} (k : IsCompact S) :
    Tendsto (fun h => ∫ x in S, ‖fderiv ℝ (blur U h) x - fderiv ℝ U x‖)
      (𝓝[>] 0) (𝓝 0) := by
  borelize ((ℝ × ℝ) →L[ℝ] Space)
  have r : Tendsto (fun h => (kernel h).rOut) (𝓝[>] 0) (𝓝 0) :=
    (show Tendsto id (𝓝[>] (0:ℝ)) (𝓝 0) from tendsto_id.mono_left nhdsWithin_le_nhds).congr' (by
      filter_upwards [self_mem_nhdsWithin] with h p using (radius p).symm)
  have i : MemLp (fderiv ℝ U) 1 (volume.restrict (thickening 1 S)) := by
    have : IsFiniteMeasure (volume.restrict (thickening 1 S)) :=
      isFiniteMeasure_restrict.2 (ne_top_of_le_ne_top k.cthickening.measure_ne_top
        (measure_mono (thickening_subset_cthickening (1:ℝ) S)))
    exact (memLp_const (K:ℝ)).mono' (measurable_fderiv ℝ U).aestronglyMeasurable
      (ae_of_all _ fun _ => norm_fderiv_le_of_lipschitz ℝ l)
  have j := TauCeti.tendsto_eLpNorm_normed_convolution_sub_restrict
    ENNReal.one_ne_top r zero_lt_one i
  have d := (ENNReal.tendsto_toReal (by simp : (0:ℝ≥0∞) ≠ ⊤)).comp j
  rw [ENNReal.toReal_zero] at d
  apply d.congr'
  filter_upwards [self_mem_nhdsWithin] with h p
  have e : (kernel h).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ,volume] fderiv ℝ U =
      fderiv ℝ (blur U h) := by
    rw [blur,ite_eq_left (show 0 < h from p)]
    exact (funext (l.fderiv_normed_convolution _)).symm
  have m := ((measurable_fderiv ℝ (blur U h)).sub (measurable_fderiv ℝ U)).aestronglyMeasurable
    (μ:=volume.restrict S)
  simp only [Function.comp_apply,e,eLpNorm_one_eq_lintegral_eNorm m]
  exact (integral_norm_eq_lintegral_eNorm m).symm

end Wedge
end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Column.Change
