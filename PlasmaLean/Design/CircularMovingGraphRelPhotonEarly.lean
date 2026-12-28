/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelPhotonRays

/-! # Initial control by the incoming light cone -/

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


namespace Radiation


variable {Ω : Type} [MeasurableSpace Ω] {ν : Measure Ω}
    (q : Rays Ω ν) {y : Space} {a J : ℝ}

/-- At early times even an arbitrarily large finite return coefficient
cannot remove the startup deficit. This statement uses only the
local bound on the past light cone. -/
theorem early {j : ℝ → Space → ℝ} (p : 0 < a)
    (m : ∀ t ∈ Icc (0:ℝ) 10, ∀ z ∈ ball y (2*a), |j t z| ≤ J) :
    ∃ u : ℝ, u ∈ Ioc (0:ℝ) 10 ∧ ∀ t ∈ Ioo 0 u, ∀ z ∈ ball y a,
      |absorbed q j t z| < 0.345 := by
  let C := (∫ ξ, q.cap ξ ∂ν) * J
  have f : Continuous (fun t : ℝ => t * SI.light) := by fun_prop
  have g : Continuous (fun t : ℝ => C*t) := by fun_prop
  have e : ∀ᶠ t : ℝ in 𝓝 0, t * SI.light < a ∧ C*t < 0.345 :=
    (f.continuousAt.eventually (gt_mem_nhds (by simpa using p))).and
      (g.continuousAt.eventually (gt_mem_nhds (by norm_num)))
  obtain ⟨u,pu,k⟩ := Metric.mem_nhds_iff.mp e
  refine ⟨min u 10,⟨lt_min pu (by norm_num),min_le_right _ _⟩,?_⟩
  intro t ht z hz
  obtain ⟨l,r⟩ := lt_min_iff.mp ht.2
  have b : t ∈ ball (0:ℝ) u := by
    simpa [mem_ball,Real.dist_eq,abs_of_pos ht.1] using l
  have w : t * SI.light < a ∧ C*t < 0.345 := k b
  refine (absorbed_le q ⟨ht.1.le,r.le⟩ ?_).trans_lt w.2
  intro v hv ξ
  refine m _ ⟨hv.1,hv.2.trans r.le⟩ _ ?_
  rw [mem_ball,two_mul]
  exact (dist_triangle _ z _).trans_lt
    (add_lt_add ((causal q ξ hv).trans_lt w.1) (mem_ball.mp hz))

end Radiation

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
