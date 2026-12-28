/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialConductionMagneticCover

/-! # The total magnetic field at the outer face on launch -/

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
open Rel.Transfer Rel.Kernel.Local.Reaction Planar.Kinetic

open Metric Axis

open Real CoilControl.SmoothBoundary Fields.QSRank

variable {τ b c ε h η U Λ r A : ℝ} {d : Device τ b}
    {x : Zone d.a c 1} {y : Zone d.a c 0.9}
    {P : Parameters} {P₀ R N Q L C tol : ℝ} {s : Sensors} {rate : Fin 6 → ℝ → ℝ}

/-- The incident field plus the exact correction equals the scaled
outer trace on the surface. -/
theorem outer_total (d : Device τ b) (q : AnglePoint) :
    (d.H + d.v.correction.Y) (torusMap d.v.S d.v.w q) = d.l • d.F q := by
  obtain ⟨Ω,vac,sub,ej⟩ := d.wall.pressure.2.2.1
  have ev (x : ↥d.K) : jetValue d.j x = d.H x := by rw [ej,jetValue_vacuum vac sub]
  have k := d.v.trace₄ q
  rw [ev] at k
  exact k

/-- The pressure jump prevents zeros on the outer total trace. -/
theorem outer_strength_pos (d : Device τ b) (q : AnglePoint) : 0 < ‖d.F q‖ := by
  have p := d.wall.pressure.1
  have k := pulsePermeability_pos
  have u := d.wall.pressure.2.2.2.2 q
  rw [sub_zero] at u
  have v : 0 < ‖d.F q‖^2 - ‖d.D q‖^2 := by rw [u]; positivity
  exact lt_of_le_of_ne (norm_nonneg _) (sq_pos_iff.mp ((sq_nonneg _).trans_lt (sub_pos.mp v))).symm

/-- The normalized outer strength attains a positive maximum. -/
theorem outer_max (d : Device τ b) :
    ∃ q : AnglePoint, 0 < ‖d.F q‖ ∧ ∀ u, ‖d.F u‖ ≤ ‖d.F q‖ := by
  have cp := d.v.dom.outer.periodicTorus.isCompact_range_torusMap
  have c := (d.field_continuous.add d.v.correction.cy.continuous).norm
  obtain ⟨_,⟨q,rfl⟩,m⟩ := cp.exists_isMaxOn (range_nonempty _) c.continuousOn
  refine ⟨q,outer_strength_pos d q,?_⟩
  intro u
  have b := m (mem_range_self u)
  change ‖(d.H + d.v.correction.Y) (torusMap d.v.S d.v.w u)‖ ≤
    ‖(d.H + d.v.correction.Y) (torusMap d.v.S d.v.w q)‖ at b
  have p := d.wall.pressure.1
  rw [outer_total,outer_total,norm_smul,norm_smul,Real.norm_of_nonneg p.le] at b
  exact (mul_le_mul_iff_right₀ p).mp b

/-- The actual field at launch, with the canonical outer trace
convention on the pressure interface. -/
theorem outer_launch
    (run : MeteredRun d.v d.H x y ε P P₀ R N Q L s rate d.W C Λ tol)
    (he : 0 < ε) (pl : 0 < Λ) (init : run.Canonical) (q : AnglePoint) :
    ‖run.system.B 0 ((SI.light*Λ) • torusMap d.v.S d.v.w q)‖ =
      magneticUnit ε * (d.l * ‖d.F q‖) := by
  rw [init.2,Pi.smul_apply,Function.comp_apply,Dilation.back,
    inv_smul_smul₀ (mul_pos light_pos pl).ne',(Amplitude.traces d.wall).2,
    outer_total,norm_smul,norm_smul,Real.norm_of_nonneg (magnetic_positive he).le,
    Real.norm_of_nonneg d.wall.pressure.1.le]

end Conduction
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
