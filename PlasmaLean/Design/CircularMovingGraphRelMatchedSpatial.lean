/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelMatchedGrowthLift

/-! # Spatial launch data and the conditions at the gas boundary -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace

open Layer
namespace Matched

open Edge Flight.Species Kernel

variable {a : Preparation} {c N : ℝ} (z : Zone a c N)
  {Ω : Set Space} {q η K : ℝ}

/-- The scale can be set to one off the open gas region. No continuity
of this extension is required. -/
structure Data where
  scale : Space → ℝ
  pressure : Space → ℝ
  current : Space → Space
  stress : Space → Space →ₗ[ℝ] Space

structure Regular (Ω : Set Space) (d : Data) : Prop where
  region : Region Ω
  compact : IsCompact (closure Ω)
  scale : Moderate Ω d.scale
  inverse : Moderate Ω (fun x => (d.scale x)⁻¹)
  pressure : Flat Ω d.pressure
  current : Flat Ω d.current
  stress : ∀ v, Flat Ω (fun x => d.stress x v)

structure Admissible (η K : ℝ) (d : Data) : Prop where
  scale : ∀ x, d.scale x ∈ Ioc (0:ℝ) 1
  pressure : ∀ x, 0 ≤ d.pressure x
  cap : ∀ x, d.pressure x / d.scale x ^ 5 ≤ K
  current : ∀ x, d.scale x * ‖d.current x‖ ≤ η * d.pressure x
  stress : ∀ x v, |⟪d.stress x v,v⟫| ≤ η * d.pressure x * ‖v‖^2

variable {d : Data}

theorem Regular.operator (h : Regular Ω d) :
    Flat Ω (fun x => (d.stress x).toContinuousLinearMap) := by
  refine ⟨contDiff_clm_apply_iff.mpr (fun v => (h.stress v).smooth),?_⟩
  intro x hx
  exact ContinuousLinearMap.ext fun v => (h.stress v).zero x hx

theorem Regular.trace (h : Regular Ω d) :
    Flat Ω (fun x => thirdTrace (d.stress x)) := by
  refine ⟨?_,?_⟩
  · unfold thirdTrace
    apply ContDiff.div_const
    exact ContDiff.sum fun i _ => ((h.stress (frame i)).smooth.inner ℝ contDiff_const)
  intro x hx
  have s : d.stress x = 0 := LinearMap.ext (fun v => (h.stress v).zero x hx)
  simp [s,thirdTrace]

theorem Regular.zero (h : Regular Ω d) {x : Space} (hx : x ∉ Ω) :
    d.pressure x = 0 ∧ d.current x = 0 ∧ d.stress x = 0 :=
  ⟨h.pressure.zero x hx,h.current.zero x hx,
    LinearMap.ext fun v => (h.stress v).zero x hx⟩

theorem Regular.reciprocal {f : ℝ → ℝ} (h : Regular Ω d) (e : Admissible η K d)
    (c : ContDiff ℝ ∞ f) (p : ∀ l, 0 < f l) :
    Moderate Ω (fun x => (f (d.scale x))⁻¹) :=
  h.scale.compose h.region.op (u:=fun l => (f l)⁻¹)
    (c.inv fun l => (p l).ne') (Or.inr ⟨Icc (0:ℝ) 1,isCompact_Icc,
      fun x _ => ⟨(e.scale x).1.le,(e.scale x).2⟩⟩)

theorem Regular.spectrum (h : Regular Ω d) {F : Space → ℝ}
    (s : ContDiff ℝ ∞ F) (k : HasCompactSupport F) :
    Moderate (Ω ×ˢ (univ : Set Space)) (fun y => F ((d.scale y.1)⁻¹ • y.2)) :=
  ((h.inverse.phase h.region).smul h.region.phase.op
    (Moderate.smooth contDiff_snd)).compose h.region.phase.op s (Or.inl k)

end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
