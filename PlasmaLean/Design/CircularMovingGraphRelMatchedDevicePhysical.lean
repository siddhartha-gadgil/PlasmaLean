/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelMatchedDeviceHarmonic

/-! # Physical normalization, divergence and the measurement of the launch current -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace

open Layer
namespace Matched

open PhaseData CoilControl CoilControl.SmoothBoundary CurvedFace Dilute.FirstFlux
open Fields.QSRank Vacuum RelBackground
open scoped Classical
namespace Mollifier
variable {τ β : ℝ} {v : Device τ β} {r R M : ℝ}
variable {u : Traces v} {J : Gaps u} {S : Space → Space →ₗ[ℝ] Space}
open InnerProductSpace
variable {x : Space} {w L : ℝ}
open Flight.Species Kernel Mild.Pulse.Spatial

theorem calibration :
    pressureUnit * 32 = 512696.52288 ∧ pressureUnit * 28.8 = 461426.870592 ∧
    (32:ℝ)*0.9 = 28.8 ∧ pulsePermeability * pressureUnit = 1 := by
  norm_num [pressureUnit,Fusion.keV,pulsePermeability]

theorem physical_smooth (v : Device τ β) (p : 0 < w) (l : 0 < L) :
    ContDiff ℝ ∞ (Traces.physical v w L) :=
  (smooth_field (div_pos p l) (self_local v)).comp
    (show ContDiff ℝ ∞ (Dilation.back L) by unfold Dilation.back; fun_prop)

theorem physical_div (v : Device τ β) (p : 0 < w) (l : 0 < L) (x : Space) :
    fieldDiv (Traces.physical v w L) x = 0 := by
  let F := smoothField (w/L) (selfField v)
  have e : fieldDiv (Traces.physical v w L) x = L⁻¹ * fieldDiv F (L⁻¹ • x) := by
    change divOp (fderiv ℝ (fun y => F (L⁻¹ • y)) x) = _
    rw [fderiv_comp_smul]
    simp [fieldDiv,divOp,Finset.mul_sum]
  rw [e,div_field (div_pos p l) (self_local v) (self_sol v),mul_zero]

theorem physical_convolution (v : Device τ β) (l : 0 < L) (x : Space) :
    Traces.physical v w L x = smoothField w (selfField v ∘ Dilation.back L) x := by
  let U (y : Space) := density (w/L) (L⁻¹ • x-y) • selfField v y
  have a : (∫ y, (L^3)⁻¹ • U (L⁻¹ • y)) = ∫ y, U y := by
    rw [integral_smul,volume.integral_comp_inv_smul,dimension,abs_of_pos (pow_pos l 3),
      inv_smul_smul₀ (by positivity)]
  apply a.symm.trans
  apply integral_congr_ae
  filter_upwards with y
  have b := density_expand l (w/L) (x-y)
  rw [mul_div_cancel₀ _ l.ne',smul_sub] at b
  simp only [U,Function.comp_apply,Dilation.back,smul_smul,b]

theorem physical_off (p : 0 < w) (l : 0 < L) (u : Traces v)
    (e : x ∉ thickening w (expand L (faces v))) :
    fieldCurl (Traces.physical v w L) x = 0 := by
  rw [u.physical_curl p l]
  apply no_current p _ e
  apply surface_ae (p:=fun y => y ∈ expand L (faces v))
    ((isClosed_frontier.union isClosed_frontier).measurableSet.preimage (by fun_prop))
  exact u.support.mono fun _ h => (expand_mem l).mpr h

variable {a : Preparation} {c N : ℝ} {z : Zone a c N} {q Rₘ C K : ℝ}

def Gaps.state (J : Gaps u) (w L : ℝ) (S : Space → Space →ₗ[ℝ] Space) :=
  (((J.input S).dilate L).sources w 32 28.8).data

abbrev gas (v : Device τ β) (w L : ℝ) := thickening w (expand L (outsideRegion v))

theorem Gaps.maxwell (p : 0 < w) (l : 0 < L)
    (d : SpatialLaunch z q Rₘ C K (gas v w L) (J.state w L S)) :
    ∀ᵐ x, (∫ y, d.total (x,y) * charges q y.1 ∂Flight.Species.μ) = 0 ∧
      Flight.Species.current masses (charges q) masses_pos d.total x =
        electric (fieldCurl (Traces.physical v w L) x) := by
  filter_upwards [d.maxwell] with y h
  exact ⟨h.1,h.2.trans (congrArg electric (J.physical_source S p l y))⟩

end Mollifier

end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
