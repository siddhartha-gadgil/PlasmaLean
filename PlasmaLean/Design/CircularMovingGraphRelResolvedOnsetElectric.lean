/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Theory.Fields.QSBallEstimate
public import PlasmaLean.Design.CircularMovingGraphRelResolvedOnsetProjection

/-! # The derivative of the current lies in the electric subspace -/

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

variable (d : BalancedPulse b W S w Λ L F hi rate)

theorem slope_electric (h : CurrentSlope d.evolution.J (current₀ d) B) :
    project B = B := by
  obtain ⟨U,j,h⟩ := h
  by_contra n
  have e := ((project.continuous.continuousAt.tendsto.comp h).sub h).eventually_ne
    (sub_ne_zero.mpr n)
  obtain ⟨δ,p,q⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp e
  have a : ∀ᵐ s, s ∈ Ioc (0:ℝ) 10 → project (U s) = U s := by
    apply (ae_restrict_iff' measurableSet_Ioc).mp
    filter_upwards [j,current_electric d] with s z i
    rw [← z,i]
  have k : 0 < min δ 10 := lt_min p (by norm_num)
  obtain ⟨s,w,v⟩ := (Measure.dense_of_ae a).exists_mem_open isOpen_Ioo (nonempty_Ioo.mpr k)
  have g : project (U s) = U s := w ⟨v.1,v.2.le.trans (min_le_right _ _)⟩
  exact q (show s ∈ Ioc (0:ℝ) δ from ⟨v.1,v.2.le.trans (min_le_left _ _)⟩)
    (by simp only [Function.comp_apply,map_smul,map_sub,g,launch_electric,sub_self])

theorem electric_quadratic (h : CurrentSlope d.evolution.J (current₀ d) B) :
    Tendsto (fun t : ℝ => (t^2)⁻¹ •
      project (forced (field v d.width d.length) (fun s => -d.evolution.J s) t))
      (𝓝[>] 0) (𝓝 ((2:ℝ)⁻¹ • (-B))) := by
  have a := project.continuous.continuousAt.tendsto.comp (quadratic d h)
  simpa only [Function.comp_def,map_smul,map_sub,map_neg,launch_magnetic d,sub_zero,
    slope_electric d h] using a

theorem projection_integral (A : MaxwellGroup.State) :
    ‖project A‖^2 = ∫ z, ‖readE (A z)‖^2 := by
  rw [← real_inner_self_eq_norm_sq,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [select.coeFn_compLpL A] with z q
  rw [project,q,real_inner_self_eq_norm_sq,select_norm]

end Onset
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
