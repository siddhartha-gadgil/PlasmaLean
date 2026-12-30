/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedRapidForceBounds
public import PlasmaLean.Design.CircularMovingGraphRelResolvedRapidForceWeight

/-! # Splitting the angular drift from the measured force -/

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

def referenceTurn (B : Space → Space) (ℓ : ℝ) (i : Fin 4) (s : Phase) :=
  Collar.coupling i • cross (SI.speed i s.2.2) (B (ℓ⁻¹ • s.2.1))

def remainder (B : Space → Space) (ℓ : ℝ) (y : SI.System W) (i : Fin 4) (s : Phase) :=
  Collar.coupling i • mismatch B ℓ y i s

theorem force_split (B : Space → Space) (ℓ : ℝ) (y : SI.System W) (i : Fin 4) (s : Phase) :
    lorentz y i s = referenceTurn B ℓ i s + remainder B ℓ y i s := by
  unfold referenceTurn remainder mismatch
  rw [← smul_add,← crossBilinear_apply,← crossBilinear_apply,map_sub]
  change Collar.coupling i • (y.E s.1 s.2.1 + cross (SI.speed i s.2.2) (y.B s.1 s.2.1)) = _
  simp only [crossBilinear_apply]
  congr 1
  abel

theorem turn_zero (B : Space → Space) (ℓ : ℝ) (i : Fin 4) (s : Phase) (q : 0 < t) :
    fderiv ℝ (weight i t) s.2.2 (referenceTurn B ℓ i s) = 0 := by
  apply perpendicular ((smooth i q).differentiable (by simp)) (radial i t)
  rw [referenceTurn,SI.speed,Capped.speedField,cross_smul_l,cross_smul_l,
      real_inner_smul_right,real_inner_smul_right,real_inner_smul_right,
      Fields.inner_cross_left_self]
  ring

theorem radial_rate (B : Space → Space) (ℓ : ℝ) (y : SI.System W) (i : Fin 4) (s : Phase)
    (q : 0 < t) : (radialJet y i t).2.1 s =
    fderiv ℝ (weight i t) s.2.2 (remainder B ℓ y i s) := by
  suffices (radialJet y i t).2.1 s = fderiv ℝ (weight i t) s.2.2 (lorentz y i s) by
    rw [this,force_split B ℓ y i s,map_add,turn_zero B ℓ i s q,zero_add]
  obtain ⟨a,x,p⟩ := s
  simp [radialJet,Kinetic.tensor,generator_si,SI.lap_zero (radial i t),lorentz]

theorem turn_bound {m : Mask k} {C : ℝ} (b : Bounds m C) (i : Fin 4)
    (j : ℓ⁻¹ • s.2.1 ∈ k.strip (k.δ/2)) :
    ‖referenceTurn B ℓ i s‖ ≤ |Collar.coupling i| * (SI.light * C) := by
  rw [referenceTurn,norm_smul,Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left ((norm_cross_le _ _).trans
    (mul_le_mul (speed_cap i _) (b.field _ j) (norm_nonneg _) light_pos.le)) (abs_nonneg _)

end Magnetic.Rapid
end Orbit
end Matched.Resolved
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
