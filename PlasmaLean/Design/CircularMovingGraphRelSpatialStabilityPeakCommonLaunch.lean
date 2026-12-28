/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialStabilityPeakZoneDevice

/-! # Exactly the same phase and field launch across all reaction parameters -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Bath.Burn Bath.Burn.Rel Rel.Mild CoilControl
open Rel.Kernel.Local.Reaction (Parameters)
open Rel.Transfer (Sensors)
open Rel.Transfer.Sensors (shift growth reach)
open Fields MeasureTheory Set Filter Topology Metric MaxwellGroup Flight Flight.Species RelJump
open scoped NNReal RealInnerProductSpace ContDiff

open scoped Interval

variable {K : Set Space} {l : ℝ} {j : Jet K 0} {A₀ B₀ D₀ E₀ : AnglePoint → Space}
    {a : Rel.Kernel.Preparation} {c : ℝ} {H : Space → Space}
    {v : TraceVacuum l j A₀ B₀ D₀ E₀} {x : Rel.Kernel.Zone a c 1} {y : Rel.Kernel.Zone a c 0.9}
    {e T P₀ R N Q L : ℝ} {p : 0 ≤ T} {P : Parameters}
    {rate : Fin 6 → ℝ → ℝ}


open Pulse
variable {i o : CurvedFace} {Ψ : Space ≃ₜ Space} {U V A W : Set Space}
    {μ p₁ p₂ β C₀ C₁ : ℝ}


namespace Stability.Peak


open Rel.Kernel.Local.Reaction (commonParameters)

variable {c' : ℝ} {x' : Rel.Kernel.Zone a c' 1} {y' : Rel.Kernel.Zone a c' 0.9}
    {d M P' Λ : ℝ} {w w' : Total} {u₀ u₁ : MaxwellGroup.State}

theorem distribution_fixed {n : ℝ} (x : Rel.Kernel.Zone a c 1)
    (z : Rel.Kernel.Zone a c' n) (d : ℝ) : distribution z d = distribution x d := by
  ext ⟨i,p⟩
  have l : Continuous (fun y => distribution z d (i,y)) :=
    (dist_cont z d).comp (continuous_const.prodMk continuous_id)
  have r : Continuous (fun y => distribution x d (i,y)) :=
    (dist_cont x d).comp (continuous_const.prodMk continuous_id)
  refine congrFun (Measure.eq_of_ae_eq (μ:=volume) ?_ l r) p
  apply ae_eq_of_integral_contDiff_smul_eq l.locallyIntegrable r.locallyIntegrable
  intro g h _
  simp only [smul_eq_mul,mul_comm (g _)]
  rw [dist_eval z d i g h.continuous.measurable,dist_eval x d i g h.continuous.measurable,
    initial_law x z i]

theorem relabel (r : Initialized v H x y e d M P₀ R Λ w u₀)
    (x' : Rel.Kernel.Zone a c' 1) (y' : Rel.Kernel.Zone a c' 0.9) :
    Initialized v H x' y' e d M P₀ R Λ w u₀ := by
  refine ⟨r.1,?_,r.2.2⟩
  filter_upwards [r.2.1] with z h
  rw [distribution_fixed x x',distribution_fixed x y',← distribution_fixed x y (d*0.9)]
  exact h

theorem common_data (r : Initialized v H x y e d M P₀ R Λ w u₀)
    (r' : Initialized v H x' y' e d C₀ P' Q Λ w' u₁) : w = w' ∧ u₀ = u₁ := by
  refine ⟨?_,Lp.ext ?_⟩
  swap
  ·
    filter_upwards [r.2.2.1,r'.2.2.1] with x l k using l.trans k.symm
  apply Lp.ext
  filter_upwards [r.2.1,(relabel r' x y).2.1] with z l k
  by_cases a : Dilation.back Λ z.1 ∈ PhaseData.core v.R v.z
  · exact (l.1 a).trans (k.1 a).symm
  by_cases b : Dilation.back Λ z.1 ∈ PhaseData.core v.S v.w
  · exact (l.2.1 ⟨b,a⟩).trans (k.2.1 ⟨b,a⟩).symm
  exact (l.2.2 b).trans (k.2.2 b).symm

end Stability.Peak
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
