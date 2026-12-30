/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelMatchedLength

/-! # One uniform matched preparation on all sufficiently large devices -/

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
  {Ω : Set Space} {q η w L A B : ℝ}

/-- Fix the three physical packet laws and charge first. Their tolerance,
phase multiplier and radius work simultaneously for every pair of geometric
constants. The phase bound is `C * (B * ceiling)`. Only the length threshold
depends on the chosen width. The smooth pressure, current, stress and
volume fraction still have to satisfy the geometric layer estimates. -/
theorem matched_device (hq : 0 < q) :
    ∃ η Rₘ C : ℝ, 0 < η ∧ η ≤ 1/2 ∧ 0 < Rₘ ∧ 0 < C ∧
      ∀ A B : ℝ, 0 < A → 0 < B → 0 < width A B η ∧
        ∃ D : ℝ, 0 < D ∧ ∀ w : ℝ, width A B η ≤ w →
          0 < B*w/η ∧ ∀ L : ℝ, B*w/η ≤ L → ∀ (Ω : Set Space) (g : Sources),
            LayerBounds A B w L Ω g →
            Nonempty (SpatialLaunch z q Rₘ C (B*ceiling) Ω g.data) ∧
              Agreement z q w L D g := by
  obtain ⟨η,Rₘ,C,i,j,r,k,f⟩ := spatial_launch z hq
  refine ⟨η,Rₘ,C,i,j,r,k,?_⟩
  intro A B a b
  obtain ⟨D,e,t⟩ := agreement z b
  refine ⟨width_pos a b i,D,e,?_⟩
  intro w u
  have p := (width_pos a b i).trans_le u
  have m : 0 < B*w/η := by positivity
  refine ⟨m,?_⟩
  intro L l Ω g h
  exact ⟨f Ω _ _ (h.regular a p) (h.admissible a b i u l),
    t A w L Ω g q p (m.trans_le l) h⟩

end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
