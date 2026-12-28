/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelStressObstructionMomentum
public import PlasmaLean.Design.CircularMovingGraphRelSpatialObstructionJump

/-! # Support and positive interior of the two stepped pressures -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Bath.Burn Bath.Burn.Rel Rel.Mild CoilControl
open Rel.Kernel.Local.Reaction (Parameters)
open Rel.Transfer (Sensors)
open Fields MeasureTheory Set Filter Topology Metric Flight Flight.Species
open Pulse Cuts PhaseData
open Burn.Operating hiding I Layer SpatialLedger SpatialErrors

open Rel.Kernel Rel.Kernel.Local.Reaction Spatial
open scoped RealInnerProductSpace ContDiff NNReal ENNReal

namespace StressObstruction

variable {tol : ℝ}

variable {K : Set Space} {l : ℝ} {j : Jet K 0} {A₀ B₀ D₀ E₀ : AnglePoint → Space}
    {a : Rel.Kernel.Preparation} {c ε : ℝ} {H : Space → Space}
    {v : TraceVacuum l j A₀ B₀ D₀ E₀} {x : Rel.Kernel.Zone a c 1} {y : Rel.Kernel.Zone a c 0.9}
    {P : Parameters} {P₀ R N Q L C Λ : ℝ} {s : Sensors}
    {rate : Fin 6 → ℝ → ℝ} {W : Set Space}

open MaxwellGroup Column MeteredRun

variable (r : MeteredRun v H x y ε P P₀ R N Q L s rate W C Λ tol)

open Axis Forms CoilControl.SmoothBoundary CurvedFace Frequency Stress Vacuum
variable {i o : CurvedFace} {Ψ : Space ≃ₜ Space} {U V G : Set Space}
    {μ p₁ p₂ β C₁ : ℝ} (wall : WallData v H μ p₁ p₂ β i o U V G W Ψ C₁)

include wall in
/-- In physical variables the closed support is compactly contained in
the vessel and the outer pressure jump occurs across a null set. -/
theorem occupied {d : ℝ} (hd : 0 < d) :
    let O := Dilation.back d ⁻¹' closure (core v.S v.w)
    IsCompact O ∧ 0 < volume O ∧ O ⊆ Dilation.back d ⁻¹' W ∧
    ∀ᵐ z, (z ∈ O → 461426.870592 ≤ v.pressure 512696.52288 461426.870592 (Dilation.back d z)) ∧
      (z ∉ O → v.pressure 512696.52288 461426.870592 (Dilation.back d z) = 0) := by
  classical
  intro O
  let e := (Homeomorph.smulOfNeZero d hd.ne' : Space ≃ₜ Space)
  have h : O = e '' closure (core v.S v.w) := by
    rw [e.image_eq_preimage_symm]
    rfl
  refine ⟨h.symm ▸ v.dom.co.image e.continuous,?_,preimage_mono wall.gap,?_⟩
  · rw [h]
    have j := v.dom.nested wall.pressure.2.1
    exact ((e.isOpenMap _ v.dom.oo).measure_pos volume
      ⟨_,mem_image_of_mem _ j⟩).trans_le (measure_mono (image_mono subset_closure))
  have a : QuasiMeasurePreserving (Dilation.back d) volume volume :=
    Measure.quasiMeasurePreserving_smul volume (inv_ne_zero hd.ne')
  filter_upwards [a.ae (Obstruction.away_ae wall)] with z f
  let x := Dilation.back d z
  change x ∈ away v at f
  change (x ∈ closure (core v.S v.w) → _) ∧ (x ∉ closure (core v.S v.w) → _)
  unfold TraceVacuum.pressure
  by_cases k : x ∈ core v.R v.z
  · rw [piecewise_eq_of_mem _ _ _ k]
    exact ⟨fun _ => by norm_num,fun nh => False.elim (nh (subset_closure (v.dom.nested k)))⟩
  rw [piecewise_eq_of_notMem _ _ _ k]
  by_cases j : x ∈ core v.S v.w
  · rw [piecewise_eq_of_mem _ _ _ j]
    exact ⟨fun _ => le_rfl,fun nh => False.elim (nh (subset_closure j))⟩
  rw [piecewise_eq_of_notMem _ _ _ j]
  refine ⟨fun m => ?_,fun _ => rfl⟩
  have y : x ∈ frontier (core v.S v.w) := by rw [v.dom.oo.frontier_eq]; exact ⟨m,j⟩
  have u := component_frontier v.dom.outer.periodicTorus.isCompact_range_torusMap.isClosed _ y
  exact False.elim (f (Or.inr u))

end StressObstruction
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
