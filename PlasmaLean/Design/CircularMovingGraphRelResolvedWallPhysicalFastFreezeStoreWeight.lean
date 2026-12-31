/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastFreezeStoreRate

/-! # Weighting the storage equation by the time left for conversion -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace

open scoped Classical
open Layer
namespace Matched
open PhaseData CoilControl CoilControl.SmoothBoundary CurvedFace Dilute.FirstFlux
open Fields.QSRank Vacuum RelBackground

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
open Rel.Kernel.Local.Reaction Rel.Transfer RelJump
open MeteredRun Conduction Planar.Kinetic

namespace WallPhysical
open Angular Pulse.Every
open Discrepancy.Rays
open Average (Spacetime)

variable {τ β c ε M w Λ L F : ℝ} {v : Device τ β}
    {x : Zone v.a c 1} {y : Zone v.a c 0.9} {rate : Fin 6 → ℝ → ℝ}
    {S : ℝ → Ray.MatrixField} {u : Traces v} {J : Gaps u}
    {W : Set Space} {hi : Rel.Collision.A + 7000 ≤ F}
    {b : Family J x (Spatial.chargeUnit ε) M 10}
variable {α : Fin 6 → ℝ}

variable {K : ℝ} {d : Loaded b W S w Λ}
    {η τ₀ : ℝ} {χ : Weight}

namespace Fast.Charged
variable {u₀ u₁ : Cell} {G : Cell → ℝ} {C : ℝ≥0}
    {j k f : Species.Phase → ℝ} {Y : ℝ → RelJump.Square}
    {A D E U : Set Space} {t H : ℝ}



open Inventory

/-- The surviving and potentially released fractions of an alpha cohort
born at time u and observed at t. -/
def retained (t u : ℝ) := Real.exp (3*(u-t))
def released (t u : ℝ) := 1 - retained t u

theorem released_cont (t : ℝ) : Continuous (released t) := by
  unfold released retained
  fun_prop

theorem released_bounds {u t : ℝ} (h : u ≤ t) :
    released t u ∈ Icc (0:ℝ) 1 ∧ released t u ≤ 3*(t-u) := by
  have a := Real.exp_le_one_iff.mpr (show 3*(u-t) ≤ 0 by linarith only [h])
  have b := Real.add_one_le_exp (3*(u-t))
  have c := (Real.exp_pos (3*(u-t))).le
  rw [released,retained]
  exact ⟨⟨sub_nonneg.mpr a,sub_le_self _ c⟩,by linarith only [b]⟩

theorem released_change (t u : ℝ) : HasDerivAt (released t) (-(3 * retained t u)) u := by
  rw [mul_comm 3]
  simpa only [retained,mul_one] using!
    ((((hasDerivAt_id' u).sub_const t).const_mul 3).exp.const_sub 1)

variable {s B C D Z : ℝ} {U V : ℝ → ℝ}

theorem derivative_bound (q : Store U V D) (d₀ : 0 ≤ D)
    (l : s ≤ t) (b : 0 ≤ s) (h : t ≤ 10) :
    IntervalIntegrable (fun u => -(3 * retained t u)*U u + released t u * V u)
      volume s t := by
  have j : ContinuousOn (fun u => -(3 * retained t u)*U u) (Icc s t) :=
    (by unfold retained; fun_prop : Continuous (fun u => -(3 * retained t u))).continuousOn.mul
      (q.cont.mono (Icc_subset_Icc b h))
  have k : IntervalIntegrable V volume s t := by
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le l]
    have g : IntegrableOn (fun _ => 31*D) (Ioo s t) volume :=
      integrableOn_const measure_Ioo_lt_top.ne
    apply g.mono' ((q.slope.mono (Ioo_subset_Ioo b h)).aestronglyMeasurable measurableSet_Ioo)
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with u p
    have e := Ioo_subset_Ioo b h p
    have a := (q.cap (Ioo_subset_Icc_self e)).trans (mul_le_mul_of_nonneg_left e.2.le d₀)
    rw [Real.norm_eq_abs]
    exact abs_le.mpr ⟨by linarith only [q.lower _ e,a,d₀],by linarith only [q.upper _ e,d₀]⟩
  exact (j.intervalIntegrable_of_Icc l).add (k.continuousOn_mul (released_cont t).continuousOn)

theorem weighted_derivative {y U₀ V₀ power₀ birth₀ : ℝ}
    (p : y ≤ t) (q : 0 ≤ C) (e : 0 ≤ Z)
    (z : V₀ ≤ birth₀ - power₀ + C) (m : power₀ ≤ 3*U₀ + Z) :
    -(3 * retained t y) * U₀ + released t y * V₀ ≤
      released t y * birth₀ - power₀ + (C+Z) := by
  have a := (released_bounds p).1
  have b := mul_le_mul_of_nonneg_left z a.1
  have c := mul_le_mul_of_nonneg_left m (Real.exp_pos (3*(y-t))).le
  have d := mul_le_mul_of_nonneg_right a.2 q
  have g := mul_le_mul_of_nonneg_right a.1 e
  unfold released retained at *
  linarith only [b,c,d,g]

end Fast.Charged
end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
