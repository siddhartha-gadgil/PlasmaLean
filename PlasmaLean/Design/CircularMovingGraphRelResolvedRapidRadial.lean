/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedRapidWeight

/-! # The inverse damping jet is constant along a magnetic orbit -/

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

open Gross Gross.Tree Transition
open Rel.Mild.Column.Change Rel.Mild.Column.Change.Harmonic
namespace Magnetic.Rapid

variable {W D U : Set Space} {y : SI.System W} {i : Fin 4}
    {B : Space → Space} {k : Collar B} {ℓ r P V t L : ℝ} {s : Phase}

open Fields.QSRank

def radialJet (y : SI.System W) (i : Fin 4) (t : ℝ) :=
  Kinetic.tensor y i 1 1 (weight i t)

theorem radial_mem (y : SI.System W) (i : Fin 4) (p : 0 < t) :
    radialJet y i t ∈ tests y i := tensor_mem y i contDiff_const contDiff_const (smooth i p)

theorem radial_value (y : SI.System W) (i : Fin 4) (t : ℝ) (s : Phase) :
    (radialJet y i t).1 s = weight i t s.2.2 := by
  simp [radialJet,Kinetic.tensor,pairRead]

theorem radial_rot (y : SI.System W) (i : Fin 4) (t : ℝ) (s : Phase) (j : Fin 3) :
    (radialJet y i t).2.2 s j = 0 := by
  have h : Bath.AngleTest.curve (weight i t) j s.2.2 =
      fun _ => weight i t s.2.2 := by
    funext w
    exact radial i t _ _ (Bath.turn_norm_sq w (j,true) s.2.2)
  simp [radialJet,Kinetic.tensor,Kinetic.rotation,h]

theorem radial_drift (i : Fin 4) (p : 0 < t) (d : y.E s.1 s.2.1 = 0) :
    (radialJet y i t).2.1 s = 0 := by
  obtain ⟨w,x,v⟩ := s
  have o : ⟪v,SI.force (SI.charge i) i (y.E w x) (y.B w x) v⟫ = 0 := by
    change y.E w x = 0 at d
    rw [SI.force,d,zero_add,SI.speed,Capped.speedField,cross_smul_l,cross_smul_l,
      real_inner_smul_right,real_inner_smul_right,real_inner_smul_right,
      Fields.inner_cross_left_self]
    ring
  have a := perpendicular ((smooth i p).differentiable (by simp)) (radial i t) v _ o
  simp [radialJet,Kinetic.tensor,generator_si,SI.lap_zero (radial i t),a]

end Magnetic.Rapid
end Orbit
end Matched.Resolved
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
