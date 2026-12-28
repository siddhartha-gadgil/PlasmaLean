/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossClockRepresent

/-! # Continuous causal tests from normalized smooth ones -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Bath.Burn Bath.Burn.Rel Rel.Mild CoilControl
open Rel.Kernel.Local.Reaction (Parameters)
open Rel.Transfer (Sensors)
open Fields MeasureTheory Set Filter Topology Metric Flight Flight.Species
open Pulse Cuts PhaseData
open Burn.Operating hiding I Layer SpatialLedger SpatialErrors


open Spatial Stress Forms Contract Design.RationalStellarator PolynomialField
open Rel.Kernel Vacuum Bath.Burn.Retain MeteredRun
open scoped NNReal RealInnerProductSpace
open scoped ContDiff ENNReal

namespace Gross.Clock
open scoped Interval
open Gross.Cone

variable {K : Set (ℝ × Space)} {x y z : ℝ × Space}


open scoped Convolution

theorem approximate {f : ℝ × Space → ℝ} (c : Continuous f) (m : Growing f)
    (u : ∀ z, f z ∈ Icc (0:ℝ) 1) :
    ∃ g : ℕ → ℝ × Space → ℝ,
      (∀ n, ContDiff ℝ ∞ (g n) ∧ Growing (g n) ∧ ∀ z, g n z ∈ Icc (0:ℝ) 1) ∧
      ∀ z, Tendsto (fun n => g n z) atTop (𝓝 (f z)) := by
  let b (n : ℕ) : ContDiffBump (0 : ℝ × Space) :=
    ⟨1/(n+1)/2,1/(n+1),by positivity,half_lt_self (by positivity)⟩
  let μ : Measure (ℝ × Space) := Measure.addHaar
  let L := ContinuousLinearMap.lsmul ℝ ℝ (E:=ℝ)
  let g (n) := (b n).normed μ ⋆[L,μ] f
  have h : Tendsto (fun n => (b n).rOut) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  refine ⟨g,?_,fun z => ContDiffBump.convolution_tendsto_right_of_continuous h c z⟩
  intro n
  let w := (b n).normed μ
  have iw : Integrable w μ := (b n).integrable_normed
  have pw (x) : 0 ≤ w x := (b n).nonneg_normed _
  have one' : (∫ x, w x ∂μ) = 1 := (b n).integral_normed
  have eq (x) : g n x = ∫ y, w y * f (x-y) ∂μ := rfl
  have i (x : ℝ × Space) : Integrable (fun y => w y * f (x-y)) μ :=
    (b n).hasCompactSupport_normed.convolutionExists_left L (b n).continuous_normed
      c.locallyIntegrable x
  refine ⟨(b n).hasCompactSupport_normed.contDiff_convolution_left L (b n).contDiff_normed
    c.locallyIntegrable,?_,?_⟩
  · intro x y j
    apply integral_mono (i x) (i y)
    intro z
    apply mul_le_mul_of_nonneg_left _ (pw z)
    apply m
    simpa only [Prod.fst_sub,Prod.snd_sub,dist_sub_right,sub_sub_sub_cancel_right] using j
  intro x
  rw [eq]
  exact ⟨integral_nonneg (fun y => mul_nonneg (pw y) (u _).1),
    (integral_mono (i x) iw (fun y => mul_le_of_le_one_right (pw y) (u _).2)).trans one'.le⟩

variable {μ ν : Measure (ℝ × Space)} [IsFiniteMeasure μ] [IsFiniteMeasure ν]

def Checks (μ ν : Measure (ℝ × Space)) : Prop :=
  ∀ f : ℝ × Space → ℝ, ContDiff ℝ ∞ f → Growing f → (∀ z, 0 ≤ f z) →
    ∫ z, f z ∂μ ≤ ∫ z, f z ∂ν

theorem Checks.continuous (h : Checks μ ν) {f : ℝ × Space → ℝ} (c : Continuous f)
    (m : Growing f) (u : ∀ z, f z ∈ Icc (0:ℝ) 1) :
    ∫ z, f z ∂μ ≤ ∫ z, f z ∂ν := by
  obtain ⟨g,l,k⟩ := approximate c m u
  have e (σ : Measure (ℝ × Space)) [IsFiniteMeasure σ] :
      Tendsto (fun n => ∫ z, g n z ∂σ) atTop (𝓝 (∫ z, f z ∂σ)) := by
    apply tendsto_integral_of_dominated_convergence (fun _ => (1:ℝ))
      (fun n => (l n).1.continuous.aestronglyMeasurable) (integrable_const _)
    · intro n
      exact ae_of_all _ fun z => by
        rw [Real.norm_of_nonneg ((l n).2.2 z).1]
        exact ((l n).2.2 z).2
    exact ae_of_all _ k
  exact le_of_tendsto_of_tendsto (e μ) (e ν) (.of_forall fun n =>
    h _ (l n).1 (l n).2.1 (fun z => ((l n).2.2 z).1))

end Gross.Clock

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
