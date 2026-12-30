/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedOrbitRecentCount

public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeJointEntry

/-! # The entry law charges both the launch sample and positive kinetic sources -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace
open Layer Flight.Species Kernel
namespace Matched.Resolved

open Rel.Mild Mild.Pulse Spatial Cuts MaxwellGroup
open scoped Classical Interval
namespace Orbit
open Gross.Tree.Kinetic
open Bath.Burn.Retain


variable {W D : Set Space} {y : SI.System W} {i : Fin 4} {z : Book} {R : Measure Book}
variable {a b t r ℓ : ℝ} {B : Space → Space} {k : Collar B}

variable {P Δ : ℝ} {U : Set Space}

open Gross.Tree.Kinetic.Joint MeasureTheory.Measure
variable {A : Set Space}

def sourceMass (A : Set Space) (y : SI.System W) (i : Fin 4) :=
  ∫⁻ t in Ioc (0:ℝ) 10, ∫⁻ x in A, sourceSlice (y.u i) t x univ

theorem arrivals (u : Gross.Tree.Kinetic.Process D y i R)
    (m : MeasurableSet A) (h : A ⊆ D) :
    R (arriving A) = (∫⁻ x in A, SI.phase (y.u i) 0 x univ) + sourceMass A y i := by
  let V := {s : Gross.Tree.Kinetic.State | s.2.1 ∈ A}
  let f := V.indicator (1 : Gross.Tree.Kinetic.State → ℝ≥0∞)
  have v : MeasurableSet V := m.preimage measurable_snd.fst
  have j : (volume.restrict D).restrict A = volume.restrict A := by
    rw [Measure.restrict_restrict m,inter_eq_self_of_subset_left h]
  change R ((fun z => z first) ⁻¹' V) = _
  rw [← Measure.map_apply (measurable_pi_apply first) v, u.entries,add_apply]
  congr 1
  · have w := Crossing.snapshot y i D 0 (f:=f) (measurable_const.indicator v)
    unfold f at w
    rw [← lintegral_indicator_one v,w]
    conv_rhs => rw [← j,← lintegral_indicator m]
    apply lintegral_congr
    intro x
    by_cases s : x ∈ A <;> simp [Set.indicator,V,s]
  change created D y i V = _
  rw [created_apply D y i v,sourceMass]
  apply lintegral_congr
  intro t
  conv_rhs => rw [← j,← lintegral_indicator m]
  apply lintegral_congr
  intro x
  by_cases s : x ∈ A <;> simp [Set.indicator,V,s,preimage]

end Orbit
end Matched.Resolved
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
