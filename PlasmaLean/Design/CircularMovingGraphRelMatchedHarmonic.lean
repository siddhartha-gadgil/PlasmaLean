/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelMatchedDeviceInput

/-! # Exact radial averaging on harmonic balls -/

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
variable {x : Space} {Y : Space → Space}

theorem center (p : 0 < r) (x : Space) :
    smoothField r Y x = ∫ z in ball (0:Space) r, density r z • Y (x+z) := by
  rw [smoothField,← integral_add_left_eq_self (fun y => density r (x-y) • Y y) x]
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero]
  · apply integral_congr_ae
    filter_upwards with z
    rw [show x - (x+z) = -z by abel,(show density r (-z) = density r z from (kernel p).even z)]
  intro z hz
  rw [zero p (le_of_not_gt fun e => hz (mem_ball_zero_iff.mpr e)),zero_smul]

theorem center_integrable (p : 0 < r) (h : LocallyIntegrable Y volume) (x : Space) :
    IntegrableOn (fun z => density r z • Y (x+z)) (ball 0 r) := by
  have a : Integrable (fun y => density r (x-y) • Y y) :=
    (compact p).convolutionExists_right RelBackground.multiply h (smooth r).continuous x
  apply (a.comp_add_left x).integrableOn.congr_fun
  · intro z _
    simp only [show x - (x+z) = -z by abel,
      (show density r (-z) = density r z from (kernel p).even z)]
  exact measurableSet_ball

theorem circular_mean (t : ℝ) (x : Space) (r : ℝ)
    (h : HarmonicOnNhd Y (ball x r)) (m : t ∈ Ioo (0:ℝ) r) :
    ∫ θ : sphere (0:Space) 1, density r (t • (θ:Space)) • Y (x+t • (θ:Space)) ∂volume.toSphere =
      ∫ θ : sphere (0:Space) 1, density r (t • (θ:Space)) • Y x ∂volume.toSphere := by
  have e (θ : sphere (0:Space) 1) :
      density r (t • (θ:Space)) = factor/r^3 * expNegInvGlue (1-(t/r)^2) := by
    simp [density,height,norm_smul,abs_of_pos m.1]
  simp only [e,integral_smul]
  rw [(h.mono (closedBall_subset_ball m.2)).integral_toSphere_eq m.1.le,integral_const]

/-- The field only needs to be harmonic on the open averaging ball.
The density vanishes on the boundary, so traces there are immaterial. -/
theorem harmonic_mean (p : 0 < r) (m : LocallyIntegrable Y volume)
    (h : HarmonicOnNhd Y (ball x r)) : smoothField r Y x = Y x := by
  have a := center_integrable p m x
  have c : LocallyIntegrable (fun _ : Space => Y x) volume := continuous_const.locallyIntegrable
  have b := center_integrable p c x
  have e : smoothField r Y x = smoothField r (fun _ => Y x) x := by
    rw [center p,center p,TauCeti.setIntegral_ball_zero_eq_integral_Ioo a,
      TauCeti.setIntegral_ball_zero_eq_integral_Ioo b]
    apply setIntegral_congr_fun measurableSet_Ioo
    intro t ht
    dsimp only
    rw [circular_mean t x r h ht]
  rw [e,smoothField,integral_smul_const,integral_sub_left_eq_self,probability p,one_smul]

end Mollifier

end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
