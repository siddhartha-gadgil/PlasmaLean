/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelEinsteinLedger

/-! # Unit-scale caps implied by the magnetic ball and meridional disks -/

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


namespace Conduction

open Bath.Burn.Rel.Einstein Grey

open Axis
open Fields.QSRank MaxwellGroup Discrepancy.Rays.Maxwell.Actual

variable {τ b ρ Λ η h σ U ε : ℝ} {d : Device τ b}

/-- The ball at angular origin cannot contain the cylindrical axis. -/
theorem MagneticBall.small (a : MagneticBall d ρ Λ) : ρ ≤ 2 := by
  by_contra! y
  have m : (0:Space) ∈ axisBall ρ Λ := by
    change (SI.light*Λ)⁻¹ • (0:Space) ∈ ball (circle 0) (ρ/2)
    rw [smul_zero,mem_ball,dist_zero_left]
    have j : circle 0 = EuclideanSpace.single 0 (1:ℝ) := by
      ext i
      fin_cases i <;> simp [circle,coordVec]
    simp [j]
    linarith only [y]
  have n := (a.quiet m).1
  change (SI.light*Λ)⁻¹ • (0:Space) ∈ core d.v.R d.v.z at n
  rw [smul_zero] at n
  have v := body_axial d.v (subset_closure (d.v.dom.nested n))
  norm_num [Design.RationalStellarator.r2] at v

/-- A disk of radius greater than one would contain the origin. -/
theorem RelativeDesign.small (a : RelativeDesign d h ε η Λ) : h ≤ 1 := by
  by_contra! y
  have p := mul_pos light_pos a.scale
  have ph : 0 < SI.light*Λ*h := mul_pos p (zero_lt_one.trans y)
  have i : (0:ℝ) ∈ band h (SI.light*Λ) := ⟨neg_lt_zero.mpr ph,ph⟩
  have j : (0:Cone.Tangent) ∈ disk h (SI.light*Λ) := by
    rw [disk,mem_ball,dist_zero_left,norm_smul,Real.norm_of_nonneg p.le,
      centre]
    exact mul_lt_mul_of_pos_left (by simpa using y) p
  have n := (a.disks 0 i 0 j).1
  simp [slice_zero] at n

/-- The geometric bounds are consequences of the synchronized
experiment, with no need to request extra shape data. -/
theorem GyroScenarios.geometry (a : GyroScenarios d h U η ρ σ) : h ≤ 1 ∧ ρ ≤ 2 := by
  obtain ⟨_,_,_,_,prep⟩ := a
  have t := prep Empty Empty.elim Empty.elim (by rintro ⟨⟩)
    1 1 1 1 1 1 1 zero_lt_one zero_lt_one zero_lt_one zero_lt_one zero_lt_one zero_lt_one zero_lt_one
  obtain ⟨_,p⟩ := t.exists
  obtain ⟨_,g,_,q,_⟩ := p.exists
  exact ⟨q.small,g.small⟩

end Conduction
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
