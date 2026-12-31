/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastColdCapTrace

/-! # Necessary field strength for the small-jump sufficient test -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace

open Layer
namespace Matched
open PhaseData CoilControl CoilControl.SmoothBoundary CurvedFace Dilute.FirstFlux
open Fields.QSRank Vacuum RelBackground
open scoped Classical

namespace Resolved
open Kernel Flight Flight.Species Rel.Mild MaxwellGroup
open Pulse Pulse.Exterior Column Mollifier
open scoped Pointwise

namespace WallPhysical
namespace Width
variable {τ β c w Λ L M e : ℝ} {v : Device τ β}
    {x : Zone v.a c 1} {y : Zone v.a c 0.9}
    {u : Traces v} {J : Gaps u} {W : Set Space}
    {r R Rₘ C K P q l η : ℝ} {j : Space} {S : Ray.MatrixField}
    {D : ℝ → Ray.MatrixField}
    {a : Preparation} {N : ℝ} {z : Zone a c N}

open InnerProductSpace Mollifier.Residual
open Forms
namespace Cap
variable {O : Set Space} {d n₀ : ℝ} {z₀ y₀ p n : Space} {h q₀ B t ξ : ℝ} {b : Surface O} {f : Space → ℝ} {V : Space → Space}

open Onset.Sensor Contract Burn Cuts Mild.Pulse.Spatial
variable {X Y : Space}
/-- Magnitude of the exterior total trace in tesla. -/
def tesla (v : Device τ β) (p : Space) :=
  magneticUnit Gyro.epsVac * ‖Onset.Sensor.exterior v p‖

theorem conversion :
    0.14189272 < magneticUnit Gyro.epsVac ∧ magneticUnit Gyro.epsVac < 0.14189273 := by
  have a := Gyro.eps_pos
  have m := (units a).2.1
  have p : 0 < magneticUnit Gyro.epsVac := div_pos (electric_pos a) light_pos
  constructor
  · apply lt_of_pow_lt_pow_left₀ 2 p.le
    rw [m]
    norm_num [Gyro.epsVac,permeability,pressureUnit,SI.light,Fusion.keV]
  apply lt_of_pow_lt_pow_left₀ 2 (by norm_num)
  rw [m]
  norm_num [Gyro.epsVac,permeability,pressureUnit,SI.light,Fusion.keV]

theorem field_lower (u : Traces v) (h : p ∈ frontier (outsideRegion v))
    (d : 0 < B) (b : B^2 ≤ 57.6) (j : ‖u.weight p‖ ≤ B) :
    magneticUnit Gyro.epsVac * (28.8/B+B/2) ≤ tesla v p := by
  let X := v.v.G p
  let Y := Onset.Sensor.exterior v p
  have a : ‖Y‖^2-‖X‖^2 = 57.6 := drop u h
  have y : B ≤ ‖Y‖ := by nlinarith only [b,a,sq_nonneg ‖X‖,norm_nonneg Y,d]
  have e : ‖Y‖ - B ≤ ‖X‖ := by
    rw [weight_eq u h] at j
    have z : ‖Y-X‖ ≤ B := by rw [norm_sub_rev]; exact j
    linarith only [norm_sub_norm_le Y X,z]
  have w := pow_le_pow_left₀ (sub_nonneg.mpr y) e 2
  unfold tesla
  apply mul_le_mul_of_nonneg_left _ (le_trans (by norm_num) conversion.1.le)
  rw [← le_sub_iff_add_le,div_le_iff₀ d]
  change _ ≤ (‖Y‖ - B/2)*B
  linarith only [a,w]

theorem TwoMM.required (a : TwoMM u) (h : p ∈ frontier (outsideRegion v)) :
    11.19129 < tesla v p := by
  refine lt_of_lt_of_le ?_ (field_lower u h (by norm_num) (by norm_num) (a.outer p h))
  linarith only [conversion.1]

end Cap

end Width

end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
