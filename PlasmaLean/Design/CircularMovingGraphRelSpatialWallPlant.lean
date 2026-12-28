/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialWallFlux

/-! # Physical wall maxima and the passive plant -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Set Filter Topology
open Burn.Operating (Plant)
open scoped NNReal


namespace WallNetwork
variable {ι : Type} [Fintype ι] [Nonempty ι] {n : WallNetwork ι}
    {q T : ι → ℝ → ℝ}

/-- Peak across all wall patches at the same instant. -/
def peak (f : ι → ℝ → ℝ) (t : ℝ) := Finset.univ.sup' Finset.univ_nonempty (fun i => f i t)

/-- Both wall readings are actual maxima, extended by the initial values
outside the observation window. Electrical draw is an independent input. -/
def plant (q T : ι → ℝ → ℝ) (draw : ℝ≥0) : Plant where
  temp := fun t => if t ∈ Icc (0:ℝ) 10 then peak T t else 300
  flux := fun t => if t ∈ Icc (0:ℝ) 10 then peak q t else 0
  drawn := draw

/-- Common readout of all isolated, initially uniform wall networks. -/
def uniform (draw : ℝ≥0) : Plant := ⟨fun _ => 300,fun _ => 0,draw⟩

/-- The isolated temperature and flux leave 700 K and 10 MW/m² of margin. -/
theorem safe (draw : ℝ≥0) : (uniform draw).Safe := by
  intro t _
  norm_num [uniform]

/-- The peak temperature and heat flux actually recorded by the plant
are independent of the hidden distribution of capacities and links. -/
theorem Dynamics.readout (m : n.Dynamics q T)
    (h : ∀ i t, t ∈ Icc (0:ℝ) 10 → q i t = 0) (draw : ℝ≥0) :
    plant q T draw = uniform draw := by
  unfold plant uniform
  congr 1
  · funext t
    split
    · next ht => simp [peak,fun i => m.unloaded h i t ht]
    · rfl
  funext t
  split
  · next ht => simp [peak,fun i => h i t ht]
  · rfl

/-- The measured network satisfies the specification for every solution
and every nonnegative external cycle draw. -/
theorem Dynamics.safe (m : n.Dynamics q T)
    (h : ∀ i t, t ∈ Icc (0:ℝ) 10 → q i t = 0) (draw : ℝ≥0) :
    (plant q T draw).Safe := by
  rw [m.readout h]
  exact WallNetwork.safe draw

end WallNetwork

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
