/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastInventoryEmpty

/-! # Bounding instantaneous heat by stored fast energy -/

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
open Rel.Kernel.Local.Reaction (Parameters Activation)
open Rel.Transfer (Sensors)
open Rel.Transfer.Sensors (shift)
open scoped Interval
open Pulse SheetRun Column
open Pulse.Discrepancy Pulse.Discrepancy.Exterior Pulse.Discrepancy.Comparison
open Pulse.Exterior Mollifier
open Forms Contract
open Mild.Pulse.Spatial Cuts Bath.Burn.Retain
open Burn.Operating hiding I Layer SpatialLedger SpatialErrors
open Gross.Tree.Kinetic Gross.Tree.Kinetic.Joint
open Rel.Kernel.Local.Reaction Rel.Transfer RelJump
open MeteredRun Conduction Planar.Kinetic

namespace WallPhysical
open Occupation.Variable Orbit

variable {τ β c ε M w Λ L F : ℝ} {v : Device τ β}
    {x : Zone v.a c 1} {y : Zone v.a c 0.9} {rate : Fin 6 → ℝ → ℝ}
    {S : ℝ → Ray.MatrixField} {u : Traces v} {J : Gaps u}
    {W : Set Space} {hi : Rel.Collision.A+7000 ≤ F}
    {b : Family J x (Spatial.chargeUnit ε) M 10}
variable {α : Fin 6 → ℝ}

namespace Fast
open Angular
variable {d : Loaded b W S w Λ} {η ρ s : ℝ} {χ ψ : Weight} {Y : ℝ → RelJump.Square}


namespace Inventory

variable {P : Parameters} {U : Cell} {B R : ℝ}

theorem deposited_le (a : Calibrated) (p : Packed P B L U) (l : L ≤ R) :
    Operation.deposit a U ≤ 3 * ∫ u, U u * heat R u ∂Species.μ := by
  have c := (shellK_smooth Collision.positive.2.2.1).continuous
  have s : confined R U := by
    filter_upwards [p.support] with u b
    exact fun z => b (fun g => z (closedBall_subset_closedBall l g))
  rw [heat,read_test c _ (square p.box) s,Operation.deposit_formula]
  have j : Integrable (fun z => U (4,z)) volume :=
    Measure.ae_count_iff.mp (L1.integrable_coeFn U).prod_right_ae 4
  have i := species_ae p.box 4
  have m := species_ae p.support 4
  obtain ⟨C,k⟩ := (isCompact_closedBall (0:Space) L).exists_bound_of_continuousOn c.continuousOn
  have ix : Integrable (fun z => U (4,z) * shellK Collision.A z) volume := by
    apply (j.norm.mul_const C).mono' (j.aestronglyMeasurable.mul c.aestronglyMeasurable)
    filter_upwards [m] with z g
    rw [Pi.mul_apply,norm_mul]
    by_cases h : z ∈ closedBall (0:Space) L
    · exact mul_le_mul_of_nonneg_left (k _ h) (norm_nonneg _)
    simp [g h]
  have k₀ := (((Operation.witness p.nonneg L).theta a).bound 0 U)
  rw [(Operation.cover p).gate] at k₀
  have z : ∀ᵐ u, Window.alphaGate u * U (4,u) * shellK Collision.A u ∈
      Icc 0 (U (4,u) * shellK Collision.A u) := by
    filter_upwards [i] with z j
    have w : Window.alphaGate z ∈ Icc (0:ℝ) 1 :=
      (Window.fast 1 zero_le_one).input z
    exact ⟨mul_nonneg (mul_nonneg w.1 j.1) (shellK_nonneg ..),
      mul_le_mul_of_nonneg_right (mul_le_of_le_one_left j.1 w.2) (shellK_nonneg ..)⟩
  have q := integral_nonneg_of_ae (z.mono fun _ h => h.1)
  refine (mul_le_of_le_one_left (mul_nonneg (by norm_num) q) k₀.2).trans ?_
  exact mul_le_mul_of_nonneg_left (integral_mono_of_nonneg
    (z.mono fun _ h => h.1) ix (z.mono fun _ h => h.2)) (by norm_num)

end Inventory
end Fast
end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
