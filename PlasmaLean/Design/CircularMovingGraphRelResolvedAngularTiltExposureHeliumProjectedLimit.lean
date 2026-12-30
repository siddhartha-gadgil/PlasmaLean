/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltExposureHeliumProjectedForm

/-! # Moving inputs and a lower bound from the fixed live band -/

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

namespace Resolved
open Kernel Flight Flight.Species Rel.Mild MaxwellGroup
open Rel.Kernel.Local.Reaction (Parameters Activation)
open Rel.Transfer (Sensors)
open Rel.Transfer.Sensors (shift)
open scoped Interval
open Mollifier Mollifier.Residual

variable {τ β c ε T M K₀ w Λ L F : ℝ} {v : Device τ β}
    {x : Zone v.a c 1} {e : ℝ} {rate : Fin 6 → ℝ → ℝ}
    {S : ℝ → Ray.MatrixField} {u : Traces v} {J : Gaps u}
    {W : Set Space} {hi : Rel.Collision.A+7000 ≤ F}


open Pulse MaxwellGroup RelJump
open Pulse.Spatial Cuts
variable {α : Fin 6 → ℝ} {b : Family J x (chargeUnit ε) M 10}


variable {d : BalancedPulse b W S w Λ L F hi rate} {C₀ K : ℝ} {D : Set Space}
  {y : Zone v.a c 0.9} {z : ℝ → Space → Cell}
open WaveZone MaxwellGroup.Kirchhoff Discrepancy.Exterior

variable {A B V : MaxwellGroup.State} {I : ℝ → MaxwellGroup.State} {s t δ : ℝ}

namespace Onset
open Angular

variable {dc : BalancedPulse b W S w Λ L F hi (fun i z => α i/z^3)}


namespace Exposure

namespace Helium

namespace Sampling

variable {D : ℕ → Set Space} {e : ℕ → Space} {Q : Energy} {U : Set Space}

theorem moving {X : ℕ → MaxwellGroup.State} {A : MaxwellGroup.State}
    (p : ∀ n, ‖e n‖ = 1)
    (h : ∀ Y Z : MaxwellGroup.State, Tendsto (fun n => form D e n Y Z) along (𝓝 (Q Y Z)))
    (a : Tendsto X atTop (𝓝 A)) :
    Tendsto (fun n => ‖Sensor.probe (D n) (e n) (X n)‖^2) along (𝓝 (Q A A)) := by
  have b := h A A
  simp only [form,real_inner_self_eq_norm_sq] at b
  have w : Tendsto (fun n => ‖Sensor.probe (D n) (e n) A‖) along
      (𝓝 (Real.sqrt (Q A A))) := by
    simpa only [Real.sqrt_sq (norm_nonneg _)] using b.sqrt
  have j : Tendsto (fun n => ‖Sensor.probe (D n) (e n) (X n)‖ -
      ‖Sensor.probe (D n) (e n) A‖) along (𝓝 0) := by
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    simp only [sub_zero]
    refine squeeze_zero (fun _ => norm_nonneg _) ?_
      ((tendsto_iff_norm_sub_tendsto_zero.mp a).mono_left along_le)
    intro n
    rw [Real.norm_eq_abs]
    apply (abs_norm_sub_norm_le ..).trans
    rw [← map_sub]
    exact probe_le _ (p n) _
  have i : 0 ≤ Q A A := ge_of_tendsto b (Eventually.of_forall fun _ => sq_nonneg _)
  simpa only [sub_add_cancel,zero_add,Real.sq_sqrt i] using (j.add w).pow 2

theorem dominates (p : ∀ n, ‖e n‖ = 1) (j : ∀ n, U ⊆ D n)
    (h : ∀ Y Z : MaxwellGroup.State, Tendsto (fun n => form D e n Y Z) along (𝓝 (Q Y Z))) :
    ∃ E : Space, ‖E‖ = 1 ∧ ∀ A : MaxwellGroup.State, ‖Sensor.probe U E A‖^2 ≤ Q A A := by
  obtain ⟨E,m,t⟩ := compact (isCompact_sphere (0:Space) 1)
    (f:=e) (fun n => mem_sphere_zero_iff_norm.mpr (p n))
  refine ⟨E,mem_sphere_zero_iff_norm.mp m,fun A => ?_⟩
  have c : Continuous (fun z => Sensor.probe U z A) :=
    (Sensor.probeFamily U).continuous.clm_apply continuous_const
  have l := moving (A:=A) p h tendsto_const_nhds
  refine le_of_tendsto_of_tendsto ((c.continuousAt.tendsto.comp t).norm.pow 2) l ?_
  filter_upwards with n
  apply pow_le_pow_left₀ (norm_nonneg _)
  change ‖Sensor.probe U (e n) A‖ ≤ ‖Sensor.probe (D n) (e n) A‖
  rw [Lp.norm_def,Lp.norm_def]
  refine ENNReal.toReal_mono (Lp.memLp _).eLpNorm_ne_top ?_
  rw [eLpNorm_congr_ae (Sensor.probe_ae _ _ _),eLpNorm_congr_ae (Sensor.probe_ae _ _ _)]
  exact eLpNorm_mono_measure _ (Measure.restrict_mono_set _ (j n))

end Sampling

end Helium


end Exposure
end Onset

end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
