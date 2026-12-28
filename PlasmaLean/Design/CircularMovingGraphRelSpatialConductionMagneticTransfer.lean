/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialConductionMagneticProtected

/-! # A necessary interior field bound independent of normalized trace ceilings -/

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

variable {τ b c ε h η U Λ r A : ℝ} {d : Device τ b}
    {x : Zone d.a c 1} {y : Zone d.a c 0.9}
    {P : Parameters} {P₀ R N Q L C tol : ℝ} {s : Sensors} {rate : Fin 6 → ℝ → ℝ}

variable {δ ρ : ℝ} {w : Space} {κ : ℝ≥0}

/-- The launch value anywhere on the outer face is bounded by the
field on the protected ball, up to a fixed pressure correction. -/
theorem ComparisonBall.transfer (v : ComparisonBall d δ w r Λ)
    (run : MeteredRun d.v d.H x y ε P P₀ R N Q L s rate d.W C Λ tol)
    (he : 0 < ε) (u : run.Undisturbed)
    (t : ℝ) (ht : t ∈ Icc (0:ℝ) 10) (z : Space) (hz : z ∈ comparisonSet w r Λ)
    (q : AnglePoint) :
    ‖run.system.B 0 ((SI.light*Λ) • torusMap d.v.S d.v.w q)‖^2 <
      ‖run.system.B t z‖^2 + (magneticUnit ε)^2 * squareCost δ := by
  rw [outer_launch run he v.scale u.1,(u.2 t ht z (v.quiet hz).2).2,norm_smul,
    Real.norm_of_nonneg (magnetic_positive he).le,
    mul_pow (magneticUnit ε),mul_pow (magneticUnit ε),← mul_add]
  exact mul_lt_mul_of_pos_left (v.compare z hz q) (pow_pos (magnetic_positive he) 2)

/-- This necessary test uses the actual launch ratio and the
amplitude-independent cover constant. It needs no sufficient tuning
criterion and no control of the normalized surface strength. -/
theorem ComparisonBall.requirement (v : ComparisonBall d δ w r Λ)
    (run : MeteredRun d.v d.H x y ε P P₀ R N Q L s rate d.W C Λ tol)
    (he : 0 < ε) (u : run.Undisturbed)
    (sh : Shape κ ρ d.v d.H) (design : RelativeDesign d h ε η Λ)
    (t : ℝ) (ht : t ∈ Icc (0:ℝ) 10) (z : Space) (hz : z ∈ comparisonSet w r Λ) (φ : ℝ) :
    (magneticUnit ε * innerCurrent d φ)^2 <
      (η * periodFactor κ)^2 * (‖run.system.B t z‖^2 + (magneticUnit ε)^2 * squareCost δ) := by
  obtain ⟨q,m⟩ := sh.launch_requirement run he u.1 design
  have e := pow_lt_pow_left₀ (m φ) (mul_nonneg (magnetic_positive he).le
    (show 0 ≤ innerCurrent d φ from abs_nonneg _)) (by decide : 2 ≠ 0)
  rw [mul_pow (η * periodFactor κ)] at e
  exact e.trans_le (mul_le_mul_of_nonneg_left (v.transfer run he u t ht z hz q).le (sq_nonneg _))

/-- A pointwise SI ceiling, even at a single protected point and
instant, forces the reference inner current to decay at least linearly
in the requested conduction fraction. -/
theorem ComparisonBall.ceiling (v : ComparisonBall d δ w r Λ)
    (run : MeteredRun d.v d.H x y ε P P₀ R N Q L s rate d.W C Λ tol)
    (he : 0 < ε) (u : run.Undisturbed)
    (sh : Shape κ ρ d.v d.H) (design : RelativeDesign d h ε η Λ)
    (t : ℝ) (ht : t ∈ Icc (0:ℝ) 10) (z : Space) (hz : z ∈ comparisonSet w r Λ)
    (a : ‖run.system.B t z‖ ≤ A) (φ : ℝ) :
    innerCurrent d φ <
      η * (periodFactor κ * Real.sqrt (A^2 + (magneticUnit ε)^2 * squareCost δ) /
        magneticUnit ε) := by
  have m := v.requirement run he u sh design t ht z hz φ
  have e := mul_le_mul_of_nonneg_left
    (add_le_add_left (pow_le_pow_left₀ (norm_nonneg _) a 2)
      ((magneticUnit ε)^2 * squareCost δ)) (sq_nonneg (η * periodFactor κ))
  have p := magnetic_positive he
  have k := periodFactor_nonneg κ
  have s := design.positive
  rw [← mul_div_assoc,lt_div_iff₀ p,mul_comm (innerCurrent d φ),← mul_assoc]
  apply lt_of_pow_lt_pow_left₀ 2 (by positivity)
  rw [mul_pow (η * periodFactor κ)]
  have a := m.trans_le e
  have g := pos_of_mul_pos_right ((sq_nonneg _).trans_lt a) (sq_nonneg _)
  rw [Real.sq_sqrt g.le]
  exact a

end Conduction
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
